module
public import ChapterTwo.PositionPacking
public import ChapterTwo.PackedFringe
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G J : SimpleGraph V} {v : V}
  {k n s j p d w : ℕ} {I : Finset ℕ} {U : Finset V}

def inside (G : SimpleGraph V) (v : V) (U : Finset V) (w i : ℕ) :=
  #(layer G v i \ U) ≤ w ∧ #(layer G v (i+1) \ U) ≤ w

lemma inside_copy (hd : 0 < d) {i : ℕ} (near : inside G v U w i)
    (st : StablePair J d w (layer G v i) (layer G v (i+1))) :
    ∃ S ⊆ U, S ⊆ layer G v i ∪ layer G v (i+1) ∧ CompleteTwo J (d+1) S := by
  obtain ⟨a,ha,b,hb,left,_⟩ := st _ _ near.1 near.2
  have sa : a ⊆ layer G v i := ha.trans sdiff_subset
  have sb : b ⊆ layer G v (i+1) := hb.trans sdiff_subset
  have ua : a ⊆ U := by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp (ha hx)).2 (mem_sdiff.mpr ⟨sa hx,no⟩)
  have ub : b ⊆ U := by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp (hb hx)).2 (mem_sdiff.mpr ⟨sb hx,no⟩)
  obtain ⟨x,hx⟩ := left.1
  obtain ⟨y,hy,_,T,sub,_,copy⟩ :=
    left.copy hd ((layer_disjoint G v i).mono sa sb) hx
  refine ⟨_,?_,?_,copy⟩
  · exact insert_subset (ua hx) (insert_subset (ua hy) (sub.trans ub))
  · exact insert_subset (mem_union_left _ (sa hx))
      (insert_subset (mem_union_left _ (sa hy)) ((sub.trans sb).trans subset_union_right))

lemma copies_in_set (hd : 0 < d) (sep : Spaced I)
    (ok : ∀ i ∈ I, inside G v U w i ∧ StablePair J d w (layer G v i) (layer G v (i+1))) :
    TwoPacking J (d+1) #I U := by
  have each := fun i hi => inside_copy hd (ok i hi).1 (ok i hi).2
  clear ok
  induction I using Finset.induction_on generalizing U with
  | empty => simp [TwoPacking]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    obtain ⟨S,sub,side,copy⟩ := each i (mem_insert_self _ _)
    have incl : I ⊆ insert i I := subset_insert _ _
    refine ⟨S,sub,copy,ih (fun a ha b => sep a (incl ha) (incl b)) ?_⟩
    intro a ha
    obtain ⟨T,le,part,c⟩ := each a (incl ha)
    have ne : a ≠ i := by rintro rfl; contradiction
    have dis := layer_separation G v sep (incl ha) (mem_insert_self _ _) ne
    exact ⟨T,fun x hx => mem_sdiff.mpr ⟨le hx,fun h =>
      Finset.disjoint_left.mp dis (part hx) (side h)⟩,part,c⟩

theorem Scale.inside_packing (sc : Scale (2*k+1) n j s (4*d+w)) (hn : Fintype.card V ≤ n)
    (hb : Fast G v k n) (hj : 2*j ≤ k) (hd : 0 < d) (sep : Spaced I)
    (ok : ∀ i ∈ I, 2*j ≤ i ∧ i < k ∧ inside G v U w i) :
    ∃ a, #I+2 ≤ a+s ∧ TwoPacking G (d+1) a U := by
  obtain ⟨T,sub,le,st⟩ := sc.locate (J:=G) hn hb hj sep
    (fun i hi => ⟨(ok i hi).1,(ok i hi).2.1⟩) (fun _ _ _ hp => (mem_filter.mp hp).2)
  exact ⟨#T,le,copies_in_set hd (fun i hi x => sep i (sub hi) (sub x))
    (fun i hi => ⟨(ok i (sub hi)).2.2,st i hi⟩)⟩

lemma missed_positions (G : SimpleGraph V) (v : V) (U : Finset V) (w : ℕ) (sep : Spaced I) :
    #I ≤ #(I.filter (inside G v U w)) + #Uᶜ/(w+1) := by
  let F := I \ I.filter (inside G v U w)
  let P (i : ℕ) := (layer G v i ∪ layer G v (i+1)) \ U
  have size : #F*(w+1) ≤ #Uᶜ := by
    have ds : (F : Set ℕ).PairwiseDisjoint P := by
      intro i hi j hj ne
      exact (layer_separation G v sep (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ne).mono
        sdiff_subset sdiff_subset
    have sub : F.biUnion P ⊆ Uᶜ := by
      intro x hx
      obtain ⟨i,_,mem⟩ := mem_biUnion.mp hx
      exact mem_compl.mpr (mem_sdiff.mp mem).2
    have le := card_le_card sub
    rw [card_biUnion ds] at le
    have bnd (i : ℕ) (hi : i ∈ F) : w+1 ≤ #(P i) := by
      obtain ⟨mem,no⟩ := mem_sdiff.mp hi
      by_contra! small
      apply no
      refine mem_filter.mpr ⟨mem,?_,?_⟩
      · exact (card_le_card (sdiff_subset_sdiff subset_union_left Subset.rfl)).trans
          (show #(P i) ≤ w by omega)
      · exact (card_le_card (sdiff_subset_sdiff subset_union_right Subset.rfl)).trans
          (show #(P i) ≤ w by omega)
    simpa only [sum_const,smul_eq_mul] using (sum_le_sum bnd).trans le
  have hi := (Nat.le_div_iff_mul_le (by omega : 0 < w+1)).mpr size
  unfold F at hi
  rw [card_sdiff_of_subset (filter_subset _ _)] at hi
  omega

theorem placed_in_set (hk : 128 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    (hb : Fast G v k n) (cover : Bicliques G J p) (hd : 0 < d)
    (lim : 864*(2*k+1)*(4*d+w) ≤ n) (U : Finset V) :
    ∃ a, (k-1)/2+1 ≤ a + (2*k+1+7)/8 + p + #Uᶜ/(w+1) ∧ TwoPacking J (d+1) a U := by
  obtain ⟨T,sep,le,good⟩ := placed_pairs hk hn hb cover hd lim
  have bound := missed_positions G v U w sep
  let I := T.filter (inside G v U w)
  have sub : I ⊆ T := filter_subset _ _
  refine ⟨#I,by unfold I; omega,copies_in_set (w:=w) (v:=v) (G:=G) hd
    (fun i hi x => sep i (sub hi) (sub x)) ?_⟩
  intro i hi
  exact ⟨(mem_filter.mp hi).2,(good i (sub hi)).2.2.2⟩

namespace Rim

theorem forced_positions {C : ℤ → V} (h : Circuit G (2*k+1) C)
    (hg : OddGirthAtLeast G (2*k+1)) (hm : 41 ≤ 2*k+1)
    (he : Expands G k n) (hn : Fintype.card V ≤ n)
    (few : 10*(2*k+1)*leftOver G C (2*k+1) 1 ≤ 13*Fintype.card V)
    (sc : Scale (2*k+1) n j s (4*d+w)) (hj : 2*j ≤ k) (hd : 0 < d)
    (sep : Spaced I) (ok : ∀ i ∈ I, 2*j ≤ i ∧ i < k ∧ inside G v U w i) :
    let m := 2*k+1
    let A := band G C m 1
    selected G A m n ⊆ U → U ⊆ fringe G A →
      2*#A*(n-#A) + saved G A U n + 4*m^2*(d+1)*(#I+2-s) <
        score G A m n + extra G A U m n := by
  intro m A start stop
  obtain ⟨a,le,pack⟩ := sc.inside_packing hn (expand_fast he hg v) hj hd sep ok
  by_contra! small
  apply forced_group h hg hm he hn few U start stop
  apply packed_affordable pack
  exact small.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : #I+2-s ≤ a)) _)

end Rim
end MasterThesis.Layers.Bridge
