module
public import ChapterOne.Simplex.DensityGlue
public import ChapterOne.Simplex.DensityTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Filter Topology Density

/-- Pass the finite covering estimate to the infinite problem. -/
theorem reverse_limit {d B : ℕ} (hd : 2 ≤ d)
    (h : ∀ N : ℕ, ∃ A : Set ℕ, GPFree A (d+1) ∧
      N ≤ countA A N + (∑ u ∈ seeds 6 0 N, F d B (N/u)) + N/4^d +
        ∑ r ∈ Icc 4 N, N/r^d) :
    1 - defect d B - (1+tailC)/4^d ≤ alpha (d+1) := by
  have lim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (packingLimit d B)).sub_const
    ((1+tailC)/4^d)
  apply glue (by omega) _ lim
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨A, hA, hcard⟩ := h N
  refine ⟨A, hA, ?_⟩
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : (N : ℝ) ≤ countA A N + (↑(∑ u ∈ seeds 6 0 N, F d B (N/u)) : ℝ) +
      (↑(N/4^d) : ℝ) + ∑ r ∈ Icc 4 N, (↑(N/r^d) : ℝ) := by exact_mod_cast hcard
  have hq : (↑(N/4^d) : ℝ) ≤ N / (4 : ℝ)^d := by
    simpa using (Nat.cast_div_le (m := N) (n := 4^d) (α := ℝ))
  rw [le_div_iff₀ hp, sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne']
  rw [one_mul, show (1+tailC)/4^d * N = (N : ℝ)/4^d + N*(tailC/4^d) by ring]
  linarith only [hc, hq, tail_sum d N hd]

/-- At scale `3^d` the covering error vanishes. -/
theorem scaled_limit (a : ℕ → ℝ) (B : ℕ → ℕ)
    (h : ∀ᶠ d in atTop, 0 ≤ 1 - a d - defect d (B d) ∧
      1 - a d - defect d (B d) ≤ (1+tailC)/4^d) :
    Tendsto (fun d => 3^d * (1 - a d - 1/2^(d+1)) -
      min (rho d (B d)) (4 - rho d (B d)) / 6) atTop (𝓝 0) := by
  have lim : Tendsto (fun d : ℕ => (1+tailC) * ((3:ℝ)/4)^d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 < 1)).const_mul (1+tailC)
  have eq (d : ℕ) : 3^d * (1 - a d - 1/2^(d+1)) -
      min (rho d (B d)) (4 - rho d (B d)) / 6 =
      3^d * (1 - a d - defect d (B d)) := by
    unfold defect
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [h] with d hd
    rw [eq]
    exact mul_nonneg (by positivity) hd.1
  · filter_upwards [h] with d hd
    rw [eq, div_pow]
    refine (mul_le_mul_of_nonneg_left hd.2 (by positivity : 0 ≤ (3:ℝ)^d)).trans_eq ?_
    ring

end MasterThesis.Simplex
