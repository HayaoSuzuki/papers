module
public import ChapterTwo.Fringe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {k m n t p : ℕ} {C : ℤ → V}

lemma packing_volume {U : Finset V} (pack : TwoPacking G t p U) :
    4*t*p ≤ volume G U := by
  induction p generalizing U with
  | zero => simp
  | succ p ih =>
    obtain ⟨S,sub,copy,rest⟩ := pack
    have small : 4*t*p ≤ ∑ z ∈ U \ S, #(row G U z) := by
      apply (ih rest).trans
      apply sum_le_sum
      intro z _
      exact card_le_card fun y hy => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    have part : 4*t ≤ ∑ z ∈ S, #(row G U z) := by
      obtain ⟨x,y,T,ne,hx,hy,size,edges,rfl⟩ := copy
      have mx : x ∈ U := sub (mem_insert_self _ _)
      have my : y ∈ U := sub (by simp)
      have incl : T ⊆ U := fun z hz => sub (by simp [hz])
      have dx : t ≤ #(row G U x) := size ▸ card_le_card
        (show T ⊆ row G U x from fun z hz => mem_filter.mpr ⟨incl hz,(edges _ hz).1⟩)
      have dy : t ≤ #(row G U y) := size ▸ card_le_card
        (show T ⊆ row G U y from fun z hz => mem_filter.mpr ⟨incl hz,(edges _ hz).2⟩)
      have leaves : ∑ _ ∈ T, 2 ≤ ∑ z ∈ T, #(row G U z) := by
        apply sum_le_sum
        intro z hz
        have sub' : ({x,y} : Finset V) ⊆ row G U z := by
          simp only [insert_subset_iff,singleton_subset_iff]
          exact ⟨mem_filter.mpr ⟨mx,(edges _ hz).1.symm⟩,mem_filter.mpr ⟨my,(edges _ hz).2.symm⟩⟩
        simpa [ne] using card_le_card sub'
      rw [sum_const,smul_eq_mul,size] at leaves
      rw [sum_insert (by simp [ne,hx]),sum_insert hy]
      omega
    unfold volume
    rw [← sum_sdiff sub]
    linarith only [small,part]

variable [Fintype V]

lemma packed_affordable {A U : Finset V} (pack : TwoPacking G t p U)
    (le : score G A m n + extra G A U m n ≤
      2*#A*(n-#A) + saved G A U n + 4*m^2*t*p) : Affordable G A U m n := by
  unfold Affordable
  linarith only [le,Nat.mul_le_mul_left (m^2) (packing_volume pack)]

theorem forced_group (h : Circuit G (2*k+1) C) (hg : OddGirthAtLeast G (2*k+1))
    (hm : 41 ≤ 2*k+1) (he : Expands G k n) (hn : Fintype.card V ≤ n)
    (few : 10*(2*k+1)*leftOver G C (2*k+1) 1 ≤ 13*Fintype.card V) :
    let A := band G C (2*k+1) 1
    ∀ U, selected G A (2*k+1) n ⊆ U → U ⊆ fringe G A → ¬Affordable G A U (2*k+1) n := by
  intro A U start stop le
  obtain ⟨r,cut,lim⟩ := affordable_cut G A U _ n hn start stop le
  have side : Side G (2*k+1) C (↑(A ∪ U) : Set V) := by
    refine ⟨fun x hx => mem_union_left _ hx,?_⟩
    intro x hx out
    exact (mem_filter.mp (stop ((mem_union.mp hx).resolve_left out))).2
  apply (forced_cut h hg hm he few side cut).not_ge
  convert lim using 1
  congr 5 <;> apply Subsingleton.elim

theorem grouped_split (hm : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : DenseInput k)
    (test : ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W), (H ↪g G) →
      (∃ v, (6*k-1)*H.degree v ≤ 4*Fintype.card W) →
      (∃ v, ¬Fast H v k (Fintype.card V)) ∨
      ∃ D : ℤ → W, Circuit H (2*k+1) D ∧
        10*(2*k+1)*leftOver H D (2*k+1) 1 ≤ 13*Fintype.card W ∧
        let A := band H D (2*k+1) 1
        ∃ U, selected H A (2*k+1) (Fintype.card V) ⊆ U ∧ U ⊆ fringe H A ∧
          Affordable H A U (2*k+1) (Fintype.card V)) : Sharp G k := by
  by_contra bad
  unfold Sharp budget at bad
  rw [div_pow,sq (Fintype.card V:ℝ)] at bad
  obtain ⟨W,i,H,ne,⟨e⟩,hh,fail,he⟩ := linear_witness hg le_rfl bad
  by_cases small : ∃ v, (6*k-1)*H.degree v ≤ 4*Fintype.card W
  · rcases test H e small with ⟨v,no⟩|⟨D,h,few,U,start,stop,le⟩
    · exact no (expand_fast he hh v)
    exact forced_group h hh hm he (Fintype.card_le_of_injective e e.injective) few U start stop le
  push Not at small
  obtain ⟨f,valid⟩ := hd H hh small
  exact fail (mapped (by omega) valid)

end MasterThesis.Layers.Bridge.Rim
