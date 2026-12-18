module

public import ChapterOne.Simplex.AcrossExtension
public import ChapterOne.Simplex.AcrossNumeric
public import ChapterOne.Simplex.AcrossTriples
public import ChapterOne.Simplex.Asymptotic
public import ChapterOne.Simplex.Chains.Bounds
public import ChapterOne.Simplex.Chains.LiftBounds
public import ChapterOne.Simplex.Chains.MinMax
public import ChapterOne.Simplex.Chains.Optimal
public import ChapterOne.Simplex.DensityGeneralFormula
public import ChapterOne.Simplex.Matching
public import ChapterOne.Simplex.Numeric
public import ChapterOne.Simplex.OnePrime
public import ChapterOne.Simplex.TwoPrimes
import Mathlib.Tactic.Positivity

/-!
# Mixed thresholds on prime exponent simplices

See MixedVanDerWaerdenNumbers/MULTIDIMENSIONAL.md. The variables d and i denote
the length minus one and the omission number minus one, respectively.
-/
public section
noncomputable section
namespace MasterThesis.Simplex
open Filter Asymptotics

/-- The two-prime density series directly in lattice coordinates. -/
theorem two_prime_formula {d : ℕ} (hd : 2 ≤ d) :
    1 - alphaFor (PrimeSet.Allowed 6) (d+1) =
      (1/3 : ℝ) * ∑' i, 1 / (W (gridTau d) i : ℝ) := by
  rw [PrimeSet.density_formula (by decide : 0 < 6) (by omega : 3 ≤ d+1),
    show PrimeSet.tau 6 (d+1) = gridTau d from funext (tau_six (by omega))]
  rw [← weight_product (by decide : 0 < 6)]
  norm_num [Density.weight, show Nat.totient 6 = 2 by decide]

/-- The expansion for all increasing rational ratios. -/
theorem rational_asymptotic :
    (fun d : ℕ => 1 - alpha (d+1) - (1/2^(d+1) + coefficient d / 3^d))
      =O[atTop] (fun d : ℕ => (1 : ℝ)/4^d) := by
  apply Asymptotics.IsBigO.of_bound (1+tailC)
  filter_upwards [expansion (fun d => alpha (d+1)) (fun _ => Or.inl rfl)] with d hd
  rw [Real.norm_of_nonneg hd.1, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/4^d),
    mul_one_div]
  exact hd.2

theorem integer_asymptotic :
    (fun d : ℕ => 1 - integerAlpha d - (1/2^(d+1) + coefficient d / 3^d))
      =O[atTop] (fun d : ℕ => (1 : ℝ)/4^d) := by
  apply Asymptotics.IsBigO.of_bound (1+tailC)
  filter_upwards [expansion integerAlpha (fun _ => Or.inr rfl)] with d hd
  rw [Real.norm_of_nonneg hd.1, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/4^d),
    mul_one_div]
  exact hd.2

theorem rational_cluster (x : ℝ) :
    MapClusterPt x atTop (fun d : ℕ => 3^d * (1 - alpha (d+1) - 1/2^(d+1))) ↔
      x ∈ Set.Icc (1/6 : ℝ) (1/3) :=
  cluster_set _ (fun _ => Or.inl rfl) x

theorem integer_cluster (x : ℝ) :
    MapClusterPt x atTop (fun d : ℕ => 3^d * (1 - integerAlpha d - 1/2^(d+1))) ↔
      x ∈ Set.Icc (1/6 : ℝ) (1/3) :=
  cluster_set _ (fun _ => Or.inr rfl) x

end MasterThesis.Simplex
