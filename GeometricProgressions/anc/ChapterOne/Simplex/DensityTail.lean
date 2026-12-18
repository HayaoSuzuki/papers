module
public import ChapterOne.Simplex.Density
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Filter Topology

/-- Uniform constant for deleting all endpoints divisible by a higher power. -/
def tailC : ℝ := 16 * ∑' r : ℕ, 1 / (r : ℝ)^2

theorem tailC_nonneg : 0 ≤ tailC := by
  unfold tailC
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

/-- The union bound over numerators at least four costs at most a constant times
`N / 4^d`, uniformly for `d ≥ 2`. -/
theorem tail_sum (d N : ℕ) (hd : 2 ≤ d) :
    (∑ r ∈ Icc 4 N, ((N / r^d : ℕ) : ℝ)) ≤ (N : ℝ) * (tailC / 4^d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hs : Summable (fun r : ℕ => 1 / (r : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  calc
    _ ≤ ∑ r ∈ Icc 4 N, (N : ℝ) / 4^m * (1 / (r : ℝ)^2) := by
      apply sum_le_sum
      intro r hr
      have h₁ : (4 : ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp hr).1
      have h₂ : 0 < (r : ℝ) := by linarith
      refine le_trans Nat.cast_div_le ?_
      rw [Nat.cast_pow, pow_add, div_mul_div_comm, mul_one, mul_comm ((4 : ℝ)^m)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₁ _) (by positivity))
    _ ≤ (N : ℝ) / 4^m * ∑' r : ℕ, 1 / (r : ℝ)^2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity))
        (by positivity)
    _ = _ := by
      rw [tailC, pow_add]
      ring

/-- The block count is eventually dominated even by the smaller exponential scale. -/
theorem eventually_sq : ∀ᶠ d : ℕ in atTop, (2*d)*(2*d) ≤ 2^(d/1000) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 16000000)))
  filter_upwards [eventually_ge_atTop (1000*(M+1))] with d hd
  let m := d / 1000
  have hm : M+1 ≤ m := by unfold m; omega
  have hd' : 2*d ≤ 4000*m := by unfold m at *; omega
  have hl : (m : ℝ)^2 / 2^m < 1 / 16000000 := hM m (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul] at hl
  refine (Nat.mul_self_le_mul_self hd').trans ?_
  change 4000*m*(4000*m) ≤ 2^m
  suffices (4000:ℝ)*m*(4000*m) ≤ 2^m by exact_mod_cast this
  linarith

end MasterThesis.Simplex
