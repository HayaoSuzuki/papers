module
public import ChapterOne.Smooth.Tree
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace MasterThesis.SmoothProof
open Finset

def Avoid (B : Set ℕ) :=
  ∀ x y z : ℕ, 0 < x → x < y → y < z → x*z = y*y → x ∈ B → y ∈ B → z ∉ B

def box (D t : ℕ) := (Ioc 0 t).filter (· ∣ D)

noncomputable def holes (B : Set ℕ) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter (· ∉ B)

def Bound (D t m : ℕ) := ∀ B, Avoid B → m ≤ #(holes B (box D t))

structure Edge where
  x : ℕ
  y : ℕ
  z : ℕ
  mask : ℕ

def incident (v : Vertex) (e : Edge) : Bool :=
  v.x == e.x || v.x == e.y || v.x == e.z

def atVertex (v : Vertex) (es : List Edge) :=
  v.no :: (es.filter (incident v)).map Edge.mask

def demands (vs : List Vertex) (es : List Edge) :=
  (vs.map Vertex.no) ++ (es.map Edge.mask)

def edgeOK (vs : List Vertex) (e : Edge) :=
  decide (0 < e.x) && decide (e.x < e.y) && decide (e.y < e.z) &&
  (e.x*e.z == e.y*e.y) && vs.any (·.x == e.x) && vs.any (·.x == e.y) &&
  vs.any (·.x == e.z)

def check (D t m n : ℕ) (ds : List Jump) (vs : List Vertex) (es : List Edge) :=
  treeOK n ds vs &&
  decide (vs.map Vertex.x).Nodup &&
  vs.all (fun v => decide (0 < v.x) && decide (v.x ≤ t) && (D % v.x == 0)) &&
  es.all (edgeOK vs) &&
  vs.all (fun v => inside (uniqueMask (atVertex v es)) v.yes) &&
  inside (removeBits (rows n) (jumps ds)) (equalMask (rows n) m (counters (demands vs es)))

variable {B : Set ℕ} {i : ℕ} {vs : List Vertex} {es : List Edge}

noncomputable def missing (B : Set ℕ) (x w : ℕ) : ℕ := by
  classical
  exact if x ∈ B then 0 else w

lemma sum_mem {α : Type} {x : α} {l : List α} (h : x ∈ l) (f : α → ℕ) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

lemma pay_edge (i : ℕ) (hB : Avoid B) {e : Edge} (he : edgeOK vs e = true) :
    bit i e.mask ≤ (vs.map fun v =>
      missing B v.x (if incident v e then bit i e.mask else 0)).sum := by
  classical
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at he
  obtain ⟨⟨⟨⟨⟨⟨hx,hxy⟩,hyz⟩,heq⟩,ux⟩,uy⟩,uz⟩ := he
  have miss : ∃ v ∈ vs, v.x ∉ B ∧ incident v e = true := by
    by_cases mx : e.x ∈ B
    · by_cases my : e.y ∈ B
      · obtain ⟨v,hv,h⟩ := uz
        exact ⟨v,hv,by rw [h]; exact hB _ _ _ hx hxy hyz heq mx my,by simp [incident,h]⟩
      · obtain ⟨v,hv,h⟩ := uy
        exact ⟨v,hv,by rwa [h],by simp [incident,h]⟩
    · obtain ⟨v,hv,h⟩ := ux
      exact ⟨v,hv,by rwa [h],by simp [incident,h]⟩
  obtain ⟨v,hv,h,hit⟩ := miss
  exact le_trans (by simp [missing,h,hit]) (sum_mem hv _)

lemma charged (hB : Avoid B) (ha : Agrees B vs i)
    (ok : ∀ e ∈ es, edgeOK vs e = true) :
    votes i (demands vs es) ≤ (vs.map fun v => missing B v.x (votes i (atVertex v es))).sum := by
  classical
  induction es with
  | nil =>
    have eq (v : Vertex) (hv : v ∈ vs) : missing B v.x (bit i v.no) = bit i v.no := by
      unfold missing
      split
      · rename_i h
        exact (bit_zero.mpr (fun p => (ha v hv).2 p h)).symm
      · rfl
    simp only [demands, List.map_nil, List.append_nil, atVertex, List.filter_nil, votes_cons,
      votes_nil, Nat.add_zero]
    unfold votes
    rw [List.map_map]
    exact le_of_eq (congrArg List.sum (List.map_congr_left fun v hv => (eq v hv).symm))
  | cons e es ih =>
    have h := Nat.add_le_add (pay_edge i hB (ok e (by simp)))
      (ih (fun e' he => ok e' (by simp [he])))
    have eq (v : Vertex) :
        missing B v.x (votes i (atVertex v (e::es))) =
        missing B v.x (if incident v e then bit i e.mask else 0) +
        missing B v.x (votes i (atVertex v es)) := by
      by_cases hi : incident v e = true <;> by_cases hx : v.x ∈ B <;>
        simp [atVertex,hi,missing,hx]; omega
    simp_rw [eq]
    rw [List.sum_map_add]
    refine le_trans ?_ h
    simp [votes,demands]
    omega

lemma vertex_bound (ha : Agrees B vs i)
    (un : ∀ v ∈ vs, inside (uniqueMask (atVertex v es)) v.yes = true)
    (nd : (vs.map Vertex.x).Nodup) :
    (vs.map fun v => missing B v.x (votes i (atVertex v es))).sum ≤
      #(holes B (vs.map Vertex.x).toFinset) := by
  classical
  induction vs with
  | nil => simp [holes]
  | cons v vs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    have tail := ih (fun w hw => ha w (by simp [hw])) (fun w hw => un w (by simp [hw])) nd.2
    have fresh : v.x ∉ holes B (vs.map Vertex.x).toFinset :=
      fun h => nd.1 (List.mem_toFinset.mp (mem_filter.mp h).1)
    rw [List.map_cons,List.sum_cons,List.map_cons,List.toFinset_cons]
    by_cases hx : v.x ∈ B
    · simpa [holes,filter_insert,hx,missing] using tail
    · have small : votes i (atVertex v es) ≤ 1 := unique_sound (fun hc =>
        hx ((ha v (by simp)).1 (inside.elim (un v (by simp)) hc)))
      have hh : holes B (insert v.x (vs.map Vertex.x).toFinset) =
          insert v.x (holes B (vs.map Vertex.x).toFinset) := by simp [holes,filter_insert,hx]
      rw [hh, card_insert_of_notMem fresh, missing, ite_eq_right hx]
      omega

theorem checked {D t m n : ℕ} {ds : List Jump}
    (h : check D t m n ds vs es = true) : Bound D t m := by
  classical
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨tr,nd⟩,vertices⟩,edges⟩,un⟩,tot⟩ := h
  intro B hB
  obtain ⟨i,hi,leaf,ha⟩ := reach tr B
  have eq := equalMask_sound (inside.elim tot
    ((on_remove _ _ _).mpr ⟨(on_rows _ _).mpr hi,leaf⟩))
  rw [count_eq] at eq
  rw [← eq]
  refine (charged hB ha edges).trans ((vertex_bound ha un nd).trans (card_le_card ?_))
  intro x hx
  obtain ⟨hv,miss⟩ := mem_filter.mp hx
  obtain ⟨v,hvnew,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (vertices v hvnew).1,
    Nat.dvd_iff_mod_eq_zero.mpr (vertices v hvnew).2⟩,miss⟩

end MasterThesis.SmoothProof
