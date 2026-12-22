module
public import ChapterOne.Smooth.Combined
public import ChapterOne.Simplex.Numeric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend a certified prefix by disjoint progressions wholly above its cutoff.
The same packing applies to the triple certificates and general k-term tables. -/
@[expose] public section
namespace MasterThesis.Simplex.Tail
open Finset SmoothProof

structure Line where
  a : ℕ
  q : ℕ
  r : ℕ

def point (d : ℕ) (l : Line) (i : ℕ) := l.q^(d-i)*l.r^i*l.a
def last (d : ℕ) (l : Line) := l.r^d*l.a

abbrev Good (d D C : ℕ) (l : Line) :=
  0 < l.a ∧ 0 < l.q ∧ l.q < l.r ∧ C < l.q^d*l.a ∧
  ∀ i : Fin (d+1), point d l i ∣ D

abbrev Separate (d : ℕ) (l u : Line) :=
  ∀ i j : Fin (d+1), point d l i ≠ point d u j

abbrev Packing (d D C : ℕ) (L : List Line) :=
  (∀ l ∈ L, Good d D C l) ∧ L.Pairwise (Separate d)

def Hits (d : ℕ) (B : Set ℕ) := ∀ l : Line, 0 < l.a → 0 < l.q → l.q < l.r →
  ∃ i ≤ d, point d l i ∉ B

variable {d D C t : ℕ} {L : List Line} {ts : List ℕ} {B : Set ℕ}

lemma extra (hp : Packing d D C L) (hf : Hits d B) (t : ℕ) :
    #(holes B (box D (min t C))) + cost (L.map (last d)) t ≤ #(holes B (box D t)) := by
  classical
  suffices ∀ s : Finset ℕ, s ⊆ holes B (box D t) →
      (∀ x ∈ s, ∀ l ∈ L, ∀ i ≤ d, x ≠ point d l i) →
      #s + cost (L.map (last d)) t ≤ #(holes B (box D t)) by
    apply this
    · intro x hx
      obtain ⟨hx,hb⟩ := mem_filter.mp hx
      obtain ⟨⟨lo,hi⟩,dv⟩ := mem_box.mp hx
      exact mem_filter.mpr ⟨mem_box.mpr ⟨⟨lo,(le_min_iff.mp hi).1⟩,dv⟩,hb⟩
    · intro x hx l hl i hi
      have le := (le_min_iff.mp (mem_box.mp (mem_filter.mp hx).1).1.2).2
      obtain ⟨_,_,lt,h,_⟩ := hp.1 l hl
      exact (le.trans_lt (h.trans_le (Density.termBounds lt.le hi l.a).1)).ne
  induction L with
  | nil =>
    intro s hs _
    simpa [cost] using card_le_card hs
  | cons l L ih =>
    intro s hs dis
    obtain ⟨pair,rest⟩ := List.pairwise_cons.mp hp.2
    have step := ih ⟨fun u hu => hp.1 u (List.mem_cons_of_mem _ hu),rest⟩
    have tail := fun x hx u hu => dis x hx u (List.mem_cons_of_mem l hu)
    rw [List.map_cons,cost_cons]
    by_cases h : last d l ≤ t
    · obtain ⟨ha,hq,lt,lo,dv⟩ := hp.1 l (by simp)
      obtain ⟨i,hi,miss⟩ := hf l ha hq lt
      obtain ⟨lower,upper⟩ := Density.termBounds lt.le hi l.a
      have mem : point d l i ∈ holes B (box D t) := mem_filter.mpr
        ⟨mem_box.mpr ⟨⟨(Nat.zero_le C).trans_lt (lo.trans_le lower),upper.trans h⟩,
          dv ⟨i,by omega⟩⟩,miss⟩
      have ne : point d l i ∉ s := fun hx => dis _ hx l (by simp) i hi rfl
      have add := step (insert (point d l i) s) (insert_subset_iff.mpr ⟨mem,hs⟩) (by
        intro x hx u hu j hj
        rcases mem_insert.mp hx with rfl|hx
        · exact pair u hu ⟨i,by omega⟩ ⟨j,by omega⟩
        · exact tail x hx u hu j hj)
      rw [card_insert_of_notMem ne] at add
      rw [ite_eq_left h,← add_assoc]
      exact add
    · rw [ite_eq_right h,zero_add]
      exact step s hs tail

lemma triple_hits (hf : Avoid B) : Hits 2 B := by
  intro l ha hq lt
  have hr := hq.trans lt
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  norm_num [point] at h0 h1 h2
  apply hf _ _ _ (by positivity) _ _ _ h0 h1 h2
  · rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left lt hq) ha
  · rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right lt hr) ha
  · ring

lemma cap (hc : ∀ x ∈ ts, x ≤ C) (t : ℕ) : cost ts (min t C) = cost ts t := by
  unfold cost
  congr 1
  apply List.filter_congr
  intro x hx
  simp [hc x hx]

theorem triples (h : Valid D ts) (hc : ∀ x ∈ ts, x ≤ C) (hp : Packing 2 D C L) :
    Valid D (ts ++ L.map (last 2)) := by
  intro t B hf
  rw [cost_append,← cap hc t]
  exact (Nat.add_le_add_right (h _ B hf) _).trans (extra hp (triple_hits hf) t)

lemma missed_eq (B : Set ℕ) (t : ℕ) : Numeric.missed B t 0 = holes B (box (6^12) t) := by
  classical
  ext x
  simp [Numeric.missed,holes,box,and_assoc]

lemma of_cost {j : ℕ} (pos : ∀ x ∈ ts, 0 < x) (sorted : ts.Pairwise (· ≤ ·))
    (h : ∀ t, 0 < cost ts t → Numeric.Bound (d+1) t (j + cost ts t)) :
    Numeric.Table (d+1) j ts := by
  induction ts generalizing j with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨le,ord⟩ := List.pairwise_cons.mp sorted
    rw [Numeric.Table]
    refine ⟨pos _ (by simp),?_,ih (fun y hy => pos _ (List.mem_cons_of_mem _ hy)) ord ?_⟩
    · intro B hf
      exact le_trans (Nat.add_le_add_left (by simp) j) (h x (by simp) B hf)
    · intro t ht
      have xt : x ≤ t := by
        obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos ht
        exact (le _ (List.mem_filter.mp hy).1).trans (of_decide_eq_true (List.mem_filter.mp hy).2)
      have hh := h t (by simp [xt])
      rwa [cost_cons,ite_eq_left xt,← add_assoc] at hh

theorem longer (h : Numeric.Table (d+1) 0 ts) (hc : ∀ x ∈ ts, x ≤ C)
    (hp : Packing d (6^12) C L)
    (pos : ∀ x ∈ ts ++ L.map (last d), 0 < x)
    (sorted : (ts ++ L.map (last d)).Pairwise (· ≤ ·)) :
    Numeric.Table (d+1) 0 (ts ++ L.map (last d)) := by
  apply of_cost pos sorted
  intro t _ B hf
  rw [zero_add,missed_eq,cost_append,← cap hc t]
  have hits : Hits d B := fun _ ha hq lt => Density.missingRatio hf ha hq lt
  refine le_trans (Nat.add_le_add_right ?_ _) (extra hp hits t)
  have eq (l : List ℕ) : cost l (min t C) = Numeric.count (min t C) l := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [cost_cons,Numeric.count,ih]
  rw [eq,← missed_eq]
  by_cases ht : 0 < Numeric.count (min t C) ts
  · simpa using h.lower hf ht
  · omega

end MasterThesis.Simplex.Tail
