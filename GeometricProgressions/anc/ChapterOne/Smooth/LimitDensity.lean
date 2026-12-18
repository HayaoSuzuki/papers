module
public import ChapterOne.Smooth.Limit
public import ChapterOne.Simplex.DensityGlue
public import ChapterOne.Simplex.PackingRatio

/-! Identification of the full-support limit with the supremum of upper densities. -/
@[expose] public section
namespace MasterThesis.PrimeSupport.Limit
open Finset Filter Topology Density Simplex

theorem opt_all {d : ℕ} (hd : 1 < d) (n : ℕ) : opt Set.univ d n = finiteMax (d+1) n := by
  classical
  apply le_antisymm
  · obtain ⟨B, hb, hf, he⟩ := attained Set.univ d n
    have ha : GPFree (B : Set ℕ) (d+1) := by
      refine free_of_ratio hd ?_
      intro a u v ha hu hv
      obtain ⟨i, hi, h⟩ := hf a u v ha hu hv (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      exact ⟨i, hi, by rw [mul_comm]; exact h⟩
    rw [he]
    refine le_trans ?_ (le_finiteMax ha n)
    have count (A : Set ℕ) (hsub : ∀ a ∈ B, a ∈ A) : #B ≤ countA A n := by
      unfold countA
      exact card_le_card fun a h => mem_filter.mpr ⟨hb h, hsub a h⟩
    exact count _ fun _ h => h
  · obtain ⟨A, ha, he⟩ := finiteMax_attained (Nat.succ_pos d) n
    rw [← he, countA]
    refine le_opt (filter_subset _ _) ?_
    intro a u v h₁ h₂ h₃ _ _
    obtain ⟨i, hi, hout⟩ := restrict 0 ha a u v h₁ h₂ h₃
      (fun _ _ _ => dvd_zero _) (fun _ _ _ => dvd_zero _)
    exact ⟨i, hi, fun h => hout (mem_filter.mp h).2⟩

theorem beta_all {d : ℕ} (hd : 1 < d) : beta Set.univ d = alpha (d+1) := by
  rw [alpha_eq_limsup (by omega : 3 ≤ d+1)]
  simp only [beta, opt_all hd]

theorem all_primes {d : ℕ} (hd : 1 < d) :
    Tendsto (fun y => beta {p : ℕ | p.Prime ∧ p ≤ y} d) atTop (𝓝 (alpha (d+1))) := by
  rw [← beta_all hd]
  refine exhaustion hd _ (fun _ => Set.subset_univ _) ?_
  intro p _ hp
  filter_upwards [eventually_ge_atTop p] with y hy using ⟨hp, hy⟩

end MasterThesis.PrimeSupport.Limit
