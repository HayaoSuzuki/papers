module
public import ChapterTwo.Section2_3.«2_5»
public import ChapterTwo.Section2_2.«2_7»
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Cubic
open SimpleGraph Finset Real Filter
open scoped Classical

open MasterThesis.Layers

variable {V : Type} [Fintype V]

def Subcubic (G : SimpleGraph V) := ∀ v, G.degree v ≤ 3

/-- Every subgraph on fewer than k edges is a forest. -/
def Thin (G : SimpleGraph V) (k : ℕ) :=
  ∀ (H : SimpleGraph V) [Fintype H.edgeSet], H ≤ G → #H.edgeFinset < k → H.IsAcyclic

variable {G : SimpleGraph V}

lemma parent {v x : V} {i : ℕ} (h : x ∈ layer G v (i+1)) :
    ∃ y ∈ layer G v i, G.Adj y x := by
  obtain ⟨_,hr,hd⟩ := mem_filter.mp h
  have hn : x ≠ v := by rintro rfl; simp at hd
  obtain ⟨p,hp⟩ := hr.symm.exists_walk_length_eq_dist
  obtain ⟨y,hy,q,rfl⟩ := p.exists_eq_cons_of_ne hn
  rw [Walk.length_cons,dist_comm,hd] at hp
  have hu := dist_le q.reverse
  rw [Walk.length_reverse] at hu
  have hl := hy.symm.reachable.dist_triangle_right v
  rw [dist_eq_one_iff_adj.mpr hy.symm,hd] at hl
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,q.reverse.reachable,by omega⟩,hy.symm⟩

lemma layer_bound (h : Subcubic G) (v : V) (i : ℕ) :
    #(layer G v i) ≤ 3*2^i := by
  have zero : layer G v 0 = {v} := by
    ext x
    simp only [layer,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨hr,hd⟩
      exact ((dist_eq_zero_iff_eq_or_not_reachable.mp hd).resolve_right (not_not.mpr hr)).symm
    · rintro rfl
      exact ⟨.rfl,by simp⟩
  induction i with
  | zero => simp [zero]
  | succ i ih =>
    let children (x : V) := (G.neighborFinset x).filter fun y => y ∈ layer G v (i+1)
    have sub : layer G v (i+1) ⊆ (layer G v i).biUnion children := by
      intro y hy
      obtain ⟨x,hx,ha⟩ := parent hy
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,hy⟩⟩
    have lim (x : V) (hx : x ∈ layer G v i) : #(children x) ≤ if i = 0 then 3 else 2 := by
      have hd : #(G.neighborFinset x) ≤ 3 := by rw [card_neighborFinset_eq_degree]; exact h x
      split
      · exact (card_filter_le _ _).trans hd
      · cases i with
        | zero => contradiction
        | succ j =>
          obtain ⟨y,hy,ha⟩ := parent hx
          have hne : y ∉ children x := by
            intro hm
            have := (mem_filter.mp hy).2.2
            have := (mem_filter.mp (mem_filter.mp hm).2).2.2
            omega
          have hsub : insert y (children x) ⊆ G.neighborFinset x :=
            insert_subset ((G.mem_neighborFinset _ _).mpr ha.symm) (filter_subset _ _)
          have hh := card_le_card hsub
          rw [card_insert_of_notMem hne] at hh
          omega
    refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum lim).trans ?_))
    rw [sum_const,smul_eq_mul,pow_succ]
    by_cases he : i = 0
    · simp [he,zero]
    · rw [ite_eq_right he]; omega

lemma ball_bound (h : Subcubic G) (v : V) (k : ℕ) :
    #(innerSet G v k) ≤ 3*2^k := by
  induction k with
  | zero => simp [innerSet]
  | succ k ih =>
    have he : innerSet G v (k+1) ⊆ innerSet G v k ∪ layer G v k := by
      intro x hx
      simp only [innerSet,layer,mem_filter,mem_univ,true_and,mem_union] at *
      grind
    have := (card_le_card he).trans (card_union_le _ _)
    rw [pow_succ]
    have := layer_bound h v k
    omega

lemma Thin.add {k : ℕ} (hg : Thin G k) {x y : V} (far : y ∉ innerSet G x k) :
    Thin (G ⊔ edge x y) k := by
  intro H inst hH hsize
  let J := H ⊓ G
  have jl : J ≤ H := inf_le_left
  have small := (card_le_card (edgeFinset_mono jl)).trans_lt hsize
  have nr : ¬ J.Reachable x y := by
    intro hr
    obtain ⟨p,hp⟩ := hr.exists_isPath
    have len := (dist_le p).trans hp.isTrail.length_le_card_edgeFinset
    have le : J ≤ G := inf_le_right
    exact far (mem_filter.mpr ⟨mem_univ _,hr.mono le,
      (Hom.dist_le (Hom.ofLE le) hr).trans_lt (len.trans_lt small)⟩)
  apply (IsAcyclic.sup_edge_of_not_reachable nr (hg J inf_le_right small)).anti
  intro a b hab
  rcases (show G.Adj a b ∨ (edge x y).Adj a b from hH hab) with h|h
  · exact Or.inl ⟨hab,h⟩
  · exact Or.inr h

lemma subcubic_add (h : Subcubic G) {x y : V} (hx : G.degree x < 3) (hy : G.degree y < 3) :
    Subcubic (G ⊔ edge x y) := by
  generalize hj : G ⊔ edge x y = J
  intro a
  have bound (b : V) (ha : G.degree a < 3)
      (eq : ∀ u, (edge x y).Adj a u → u = b) : J.degree a ≤ 3 := by
    have sub : J.neighborFinset a ⊆ insert b (G.neighborFinset a) := by
      intro u hu
      simp only [mem_neighborFinset,← hj,sup_adj,mem_insert] at hu ⊢
      exact hu.elim Or.inr (fun he => Or.inl (eq u he))
    have := (card_le_card sub).trans (card_insert_le _ _)
    simp only [card_neighborFinset_eq_degree] at this
    omega
  by_cases ax : a = x
  · subst a; exact bound y hx (by simp only [edge_adj]; grind)
  by_cases ay : a = y
  · subst a; exact bound x hy (by simp only [edge_adj]; grind)
  have eq : J.neighborFinset a = G.neighborFinset a := by
    ext; simp only [mem_neighborFinset,← hj,sup_adj,edge_adj]; grind
  rw [← card_neighborFinset_eq_degree,eq,card_neighborFinset_eq_degree]
  exact h a

theorem base (V : Type) [Fintype V] (k : ℕ) (hk : 2 ≤ k) :
    ∃ G : SimpleGraph V, Subcubic G ∧ Thin G k ∧
      3*Fintype.card V ≤ 2 * #G.edgeFinset + 9*2^k ∧ 2 * #G.edgeFinset ≤ 3*Fintype.card V := by
  let F := (univ : Finset (SimpleGraph V)).filter fun G => Subcubic G ∧ Thin G k
  have hn : F.Nonempty := by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · intro a; simp
    · intro H inst hH _
      rw [le_bot_iff.mp hH]; exact isAcyclic_bot
  obtain ⟨G,hg,hmax⟩ := exists_max_image F (fun H => #H.edgeFinset) hn
  obtain ⟨h,hgirth⟩ := (mem_filter.mp hg).2
  let D := univ.filter fun x => G.degree x < 3
  have hd : #D ≤ 3*2^k := by
    by_cases he : D.Nonempty
    · obtain ⟨x,hx⟩ := he
      refine (card_le_card ?_).trans (ball_bound h x k)
      intro y hy
      by_contra far
      have ne : x ≠ y := by
        rintro rfl
        exact far (mem_filter.mpr ⟨mem_univ _,.rfl,by simp; omega⟩)
      have ha : ¬ G.Adj x y := fun hadj => far
        (mem_filter.mpr ⟨mem_univ _,hadj.reachable,by rw [dist_eq_one_iff_adj.mpr hadj]; omega⟩)
      obtain ⟨J,rflJ⟩ : ∃ J, J = G ⊔ edge x y := ⟨_,rfl⟩
      have H := hmax J (by rw [rflJ]; exact mem_filter.mpr ⟨mem_univ _,
        subcubic_add h (mem_filter.mp hx).2 (mem_filter.mp hy).2, hgirth.add far⟩)
      have hle : G ≤ J := by rw [rflJ]; exact le_sup_left
      have eq := eq_of_subset_of_card_le (edgeFinset_mono hle) H
      have hxy : s(x,y) ∈ J.edgeFinset := by
        rw [mem_edgeFinset,rflJ]; simp [ne]
      rw [← eq] at hxy
      exact ha (mem_edgeFinset.mp hxy)
    · simp [not_nonempty_iff_eq_empty.mp he]
  refine ⟨G,h,hgirth,?_,?_⟩
  · have hh : ∑ _ : V, (3:ℕ) ≤ ∑ v, (G.degree v + if G.degree v < 3 then 3 else 0) := by
      refine sum_le_sum fun v _ => ?_
      split <;> omega
    rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,sum_ite, sum_const, smul_eq_mul,
      G.sum_degrees_eq_twice_card_edges] at hh
    simp only [sum_const_zero,add_zero] at hh
    change Fintype.card V * 3 ≤ 2 * #G.edgeFinset + #D * 3 at hh
    omega
  · have hh := sum_le_sum (s:=univ) (fun v _ => h v)
    rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,smul_eq_mul] at hh
    omega

end MasterThesis.LowerBound.Cubic
