module
public import ChapterTwo.Section2_3.«2_8»
public import ChapterTwo.Section2_3.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound
open SimpleGraph Finset Real
open scoped Classical

namespace Chain
variable {V : Type} [DecidableEq V] [Nonempty V] {E : Finset (Sym2 V)} {d z : ℕ}

abbrev Space (E : Finset (Sym2 V)) (d z : ℕ) := V ⊕ (E × Fin d) ⊕ Fin z

def node (d z : ℕ) (e : E) (i : ℕ) : Space E d z :=
  if h₀ : i = 0 then .inl e.val.out.1 else
  if h : i ≤ d then .inr (.inl (e,⟨i-1,by omega⟩)) else .inl e.val.out.2

def link (d z : ℕ) (e : E) (i : ℕ) := s(node d z e i, node d z e (i+1))

def net (E : Finset (Sym2 V)) (d z : ℕ) : SimpleGraph (Space E d z) :=
  fromEdgeSet {a | ∃ e : E, ∃ i ≤ d, a = link d z e i}

/-- Contract every chain except at its chosen step. -/
def project (g : E → ℕ) : Space E d z → V
  | .inl a => a
  | .inr (.inl (e,i)) => if i.val < g e then e.val.out.1 else e.val.out.2
  | .inr (.inr _) => Classical.arbitrary V

lemma proj_node (g : E → ℕ) (hg : ∀ e, g e ≤ d) (e : E) (i : ℕ) :
    project g (node d z e i) = if i ≤ g e then e.val.out.1 else e.val.out.2 := by
  unfold node
  split
  · subst i; simp [project]
  split
  · simp only [project]; split <;> split <;> first | rfl | omega
  · have := hg e
    rw [ite_eq_right (by omega)]
    rfl

lemma proj_gate (g : E → ℕ) (hg : ∀ e, g e ≤ d) (e : E) :
    Sym2.map (project g) (link d z e (g e)) = e.val := by
  change s(project g (node d z e (g e)), project g (node d z e (g e+1))) = _
  simp [proj_node g hg, Sym2.mk_fst_out_snd_out]

lemma proj_other (g : E → ℕ) (hg : ∀ e, g e ≤ d) (e : E) (i : ℕ) (hi : i ≠ g e) :
    (Sym2.map (project g) (link d z e i)).IsDiag := by
  change project g (node d z e i) = project g (node d z e (i+1))
  rw [proj_node g hg,proj_node g hg]
  split <;> split <;> first | rfl | omega

def Proper (E : Finset (Sym2 V)) := ∀ e : E, ¬ e.val.IsDiag

lemma distinct (h : Proper E) (e : E) (i : ℕ) (hi : i ≤ d) :
    node d z e i ≠ node d z e (i+1) := by
  intro he
  apply h e
  rw [← proj_gate (z:=z) (fun _ => i) (fun _ => hi) e]
  change project (fun _ : E => i) (node d z e i) = project _ (node d z e (i+1))
  rw [he]

lemma unique_link (h : Proper E) {e f : E} {i j : ℕ} (hi : i ≤ d)
    (eq : link d z e i = link d z f j) : e = f ∧ i = j := by
  let g : E → ℕ := fun _ => i
  have hg : ∀ a, g a ≤ d := fun _ => hi
  have he := proj_gate (z:=z) g hg e
  change Sym2.map _ (link d z e i) = e.val at he
  rw [eq] at he
  by_cases hj : j = i
  · subst j
    exact ⟨Subtype.ext (he.symm.trans (proj_gate g hg f)),rfl⟩
  · exact (h e (he ▸ proj_other (z:=z) g hg f j hj)).elim

omit [DecidableEq V] [Nonempty V] in
/-- Removing a cycle edge still leaves a route along the other cycle edges. -/
lemma around {W : Type} [DecidableEq W] {G : SimpleGraph W} {v : W}
    {p : G.Walk v v} (hp : p.IsCycle) {a b : W} (he : s(a,b) ∈ p.edges)
    (π : W → V) (H : SimpleGraph V)
    (hm : ∀ u w, s(u,w) ∈ p.edges → s(u,w) ≠ s(a,b) → H.Reachable (π u) (π w)) :
    H.Reachable (π a) (π b) := by
  let J := fromEdgeSet (↑p.edges.toFinset : Set (Sym2 W))
  have hj : ∀ e ∈ p.edges, e ∈ J.edgeSet := by
    intro e h
    unfold J
    rw [edgeSet_fromEdgeSet]
    exact ⟨List.mem_toFinset.mpr h, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet h)⟩
  have hn : ¬ J.IsBridge s(a,b) := by
    intro h
    exact (isBridge_iff_forall_cycle_notMem (hj _ he)).mp h _ (hp.transfer hj)
      (by rw [Walk.edges_transfer]; exact he)
  obtain ⟨q⟩ := not_not.mp (isBridge_iff.not.mp hn)
  suffices ∀ x y, (J.deleteEdges {s(a,b)}).Walk x y → H.Reachable (π x) (π y) from this a b q
  intro x y w
  induction w with
  | nil => exact .rfl
  | @cons x y t e q ih =>
    obtain ⟨h₁,h₂⟩ := deleteEdges_adj.mp e
    exact (hm x y (List.mem_toFinset.mp ((fromEdgeSet_adj _).mp h₁).1) h₂).trans ih

variable {v : Space E d z} {p : (net E d z).Walk v v}

def full (p : (net E d z).Walk v v) : Finset E :=
  univ.filter fun e => ∀ i ≤ d, link d z e i ∈ p.edges

def core (p : (net E d z).Walk v v) := (full p).image Subtype.val

omit [DecidableEq V] [Nonempty V] in
lemma active (p : (net E d z).Walk v v) {a : Sym2 (Space E d z)} (ha : a ∈ p.edges) :
    ∃ e : E, ∃ i ≤ d, a = link d z e i := by
  have h := p.edges_subset_edgeSet ha
  unfold net at h
  rw [edgeSet_fromEdgeSet] at h
  exact h.1

/-- Project a detour around one active step. Every other chain with
a missing step contracts entirely along this detour. -/
lemma detour (hp : p.IsCycle) (e : E) (i : ℕ) (hi : i ≤ d)
    (hl : link d z e i ∈ p.edges) :
    (fromEdgeSet (↑(core p) : Set (Sym2 V)) |>.deleteEdges {e.val}).Reachable
      e.val.out.1 e.val.out.2 := by
  have ex (f : E) : ∃ j ≤ d, (f = e → j = i) ∧
      (f ≠ e → link d z f j ∈ p.edges → f ∈ full p) := by
    by_cases hf : f ∈ full p
    · exact ⟨i,hi,fun _ => rfl,fun _ _ => hf⟩
    by_cases he : f = e
    · -- The selected chain is handled separately below.
      subst f
      exact ⟨i,hi,fun _ => rfl,by simp⟩
    simp [full] at hf
    obtain ⟨j,hj,h⟩ := hf
    exact ⟨j,hj,fun h' => (he h').elim,fun _ h' => (h h').elim⟩
  choose g hg hg' hg'' using ex
  let H := (fromEdgeSet (↑(core p) : Set (Sym2 V))).deleteEdges {e.val}
  have h := around hp hl (project g) H
  rw [proj_node g hg,proj_node g hg,hg' e rfl,ite_eq_left le_rfl,ite_eq_right (by omega)] at h
  apply h
  intro a b hab hne
  obtain ⟨f,j,hj,eq⟩ := active p hab
  by_cases hj' : j = g f
  · subst j
    have hfe : f ≠ e := by
      intro hf
      subst f
      rw [hg' e rfl] at eq
      exact hne eq
    have hf : f ∈ full p := hg'' f hfe (eq ▸ hab)
    have he : s(project g a, project g b) = f.val :=
      (congrArg (Sym2.map (project g)) eq).trans (proj_gate g hg f)
    by_cases h : project g a = project g b
    · rw [h]
    apply Adj.reachable
    rw [deleteEdges_adj, fromEdgeSet_adj, he]
    exact ⟨⟨mem_image_of_mem _ hf,h⟩,fun hh => hfe (Subtype.ext hh)⟩
  · have h : (Sym2.map (project g) s(a,b)).IsDiag := by
      rw [eq]
      exact proj_other g hg f j hj'
    change project g a = project g b at h
    rw [h]

lemma core_cycle (h : Proper E) (hp : p.IsCycle) :
    ¬ (fromEdgeSet (↑(core p) : Set (Sym2 V))).IsAcyclic := by
  have hn : (core p).Nonempty := by
    have hlen : 0 < p.edges.length := by rw [Walk.length_edges]; have := hp.three_le_length; omega
    obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos hlen
    obtain ⟨e,i,hi,rfl⟩ := active p ha
    have hr := detour hp e i hi ha
    by_contra! hem
    rw [hem] at hr
    have hh : e.val.out.1 = e.val.out.2 := by
      have hr' : (⊥ : SimpleGraph V).Reachable e.val.out.1 e.val.out.2 :=
        hr.mono (le_trans (deleteEdges_le _) (by simp))
      simpa using hr'
    apply h e
    conv => arg 1; rw [← Sym2.mk_fst_out_snd_out e.val]
    exact hh
  obtain ⟨_,hf⟩ := hn
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  intro hac
  have hb := isAcyclic_iff_forall_isBridge.mp hac
    (show e.val ∈ (fromEdgeSet (↑(core p) : Set (Sym2 V))).edgeSet by
      rw [edgeSet_fromEdgeSet]; exact ⟨mem_image_of_mem _ he,h e⟩)
  rw [← Sym2.mk_fst_out_snd_out e.val,isBridge_iff] at hb
  have hd := detour hp e 0 (Nat.zero_le _) ((mem_filter.mp he).2 0 (Nat.zero_le _))
  rw [Sym2.mk_fst_out_snd_out] at hb
  exact hb hd

lemma long [Fintype V] (h : Proper E) {k : ℕ} (hs : Sparse E k) (d z : ℕ) :
    LongCycles (net E d z) ((k:ℝ)*(d+1)) := by
  intro v p hp
  obtain ⟨w,q,hq⟩ := not_isAcyclic_iff_exists_isCycle.mp (core_cycle h hp)
  have hqsub : q.edges.toFinset ⊆ core p := by
    intro a ha
    have ht := q.edges_subset_edgeSet (List.mem_toFinset.mp ha)
    rw [edgeSet_fromEdgeSet] at ht
    exact ht.1
  have hk : k ≤ q.length := by
    by_contra! hh
    refine hs _ hh _ (cycle_code hq) (hqsub.trans ?_)
    intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    exact e.property
  have ht : k ≤ #(full p) := by
    have ht := card_le_card hqsub
    rw [List.toFinset_card_of_nodup hq.edges_nodup,Walk.length_edges] at ht
    exact hk.trans (ht.trans card_image_le)
  let L := full p ×ˢ range (d+1)
  have hc : #L ≤ #p.edges.toFinset := by
    apply card_le_card_of_injOn (fun x => link d z x.1 x.2)
    · intro x hx
      obtain ⟨he,hi⟩ := mem_product.mp hx
      exact List.mem_toFinset.mpr ((mem_filter.mp he).2 _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    · intro x hx y _ eq
      have hu := unique_link h (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hx).2)) eq
      exact Prod.ext hu.1 hu.2
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at hc
  unfold L at hc
  rw [card_product,card_range] at hc
  exact_mod_cast (Nat.mul_le_mul_right (d+1) ht).trans hc

lemma chain_walk (h : Proper E) (e : E) (d z : ℕ) :
    ∃ p : (net E d z).Walk (.inl e.val.out.1) (.inl e.val.out.2),
      p.length = d+1 ∧ ∀ x ∈ p.support, project (fun _ => 0) x ∈ e.val := by
  have all (i : ℕ) (hi : i ≤ d+1) :
      ∃ p : (net E d z).Walk (node d z e i) (node d z e (d+1)),
        p.length + i = d+1 ∧ ∀ x ∈ p.support, project (fun _ => 0) x ∈ e.val := by
    have mem (j : ℕ) : project (fun _ => 0) (node d z e j) ∈ e.val := by
      rw [proj_node _ (fun _ => Nat.zero_le d)]
      split
      · exact Sym2.out_fst_mem _
      · exact Sym2.out_snd_mem _
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨.nil,by simp,by simpa using mem (d+1)⟩
    | of_succ i hi ih =>
      obtain ⟨q,hq,hmem⟩ := ih
      have ha : (net E d z).Adj (node d z e i) (node d z e (i+1)) :=
        (fromEdgeSet_adj _).mpr ⟨⟨e,i,by omega,rfl⟩,distinct h e i (by omega)⟩
      refine ⟨.cons ha q,by rw [Walk.length_cons]; omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mem _
      · exact hmem x hx
  have hz : node d z e 0 = .inl e.val.out.1 := rfl
  have hd : node d z e (d+1) = .inl e.val.out.2 := by
    unfold node
    split <;> [omega; split <;> [omega; rfl]]
  have ht := all 0 (Nat.zero_le _)
  rw [hz, hd] at ht
  exact ht

lemma hard (h : Proper E) {r : ℝ} (hh : Hard (fromEdgeSet (E : Set (Sym2 V))) r)
    (hd : Odd (d+1)) (z : ℕ) : Hard (net E d z) r := by
  intro S c hc
  have paths (a b : V) (hab : (fromEdgeSet (E : Set (Sym2 V))).Adj a b) :
      ∃ p : (net E d z).Walk (.inl a) (.inl b),
        Odd p.length ∧ ∀ x ∈ p.support, project (fun _ => 0) x = a ∨
          project (fun _ => 0) x = b := by
    let e : E := ⟨s(a,b),((fromEdgeSet_adj _).mp hab).1⟩
    have eq : s(e.val.out.1,e.val.out.2) = s(a,b) := Sym2.mk_fst_out_snd_out _
    have he := chain_walk h e d z
    rcases Sym2.eq_iff.mp eq with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb] at he
      obtain ⟨p,hp,hm⟩ := he
      exact ⟨p,hp.symm ▸ hd,fun x hx => Sym2.mem_iff'.mp (hm x hx)⟩
    · rw [ha,hb] at he
      obtain ⟨p,hp,hm⟩ := he
      exact ⟨p.reverse,by rw [Walk.length_reverse,hp]; exact hd,
        fun x hx => Sym2.mem_iff'.mp (hm x (by simpa using hx))⟩
  obtain ⟨T,ht,htc⟩ := odd_subdivision _ Sum.inl (project (fun _ => 0)) paths S c hc
  exact (hh T _ htc).trans (Nat.cast_le.mpr ht)

end Chain
end MasterThesis.LowerBound
