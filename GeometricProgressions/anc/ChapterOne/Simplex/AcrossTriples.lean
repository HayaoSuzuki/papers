module
public import ChapterOne.Smooth.Density
public import ChapterOne.Simplex.DensityGlue
import Mathlib.Tactic.NormNum

/-! All admissible prime-pair and multiplier combinations enter one finite count. -/
@[expose] public section
namespace MasterThesis.Simplex

theorem alpha_three : alpha 3 < 0.769882651 := by
  apply (alpha_le_of_forall (by decide) SmoothProof.certified_bound).trans_lt
  norm_num

theorem Across.bound_three {A : Set ℕ} (hf : GPFree A 3) :
    Density.upperDensity A < 0.769882651 :=
  (upperDensity_le_alpha hf).trans_lt alpha_three

end MasterThesis.Simplex
