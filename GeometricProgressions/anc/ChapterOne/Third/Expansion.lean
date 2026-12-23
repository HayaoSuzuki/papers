module
public import ChapterOne.Third.Sieve
public import ChapterOne.Third.Mean
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Explicit error estimate for the third term, common to integer
and rational ratios. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

open Density Propagation Filter Topology

def tailFive : ℝ := 25 * ∑' r : ℕ, 1 / (r : ℝ)^2
theorem tail_sum (d N : ℕ) (hd : 2 ≤ d) :
    (∑ r ∈ Icc 5 N, ((N / r^d : ℕ) : ℝ)) ≤ (N : ℝ) * (tailFive / 5^d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hs : Summable (fun r : ℕ => 1 / (r : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  calc
    _ ≤ ∑ r ∈ Icc 5 N, (N : ℝ) / 5^m * (1 / (r : ℝ)^2) := by
      apply sum_le_sum
      intro r hr
      have h₁ : (5 : ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp hr).1
      have h₂ : 0 < (r : ℝ) := by linarith
      refine le_trans Nat.cast_div_le ?_
      rw [Nat.cast_pow, pow_add, div_mul_div_comm, mul_one, mul_comm ((5 : ℝ)^m)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₁ _) (by positivity))
    _ ≤ (N : ℝ) / 5^m * ∑' r : ℕ, 1 / (r : ℝ)^2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity))
        (by positivity)
    _ = _ := by
      rw [tailFive, pow_add]
      ring


def err (d : ℕ) : ℝ :=
  6*(d:ℝ)^2 / 2^(d/1000) + tailFive * ((4:ℝ)/5)^d

theorem err_zero : Tendsto err atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => d/1000) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k*1000)] with d hd
    omega
  have f := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).comp h
  have g : Tendsto (fun d : ℕ => 6*(d:ℝ)^2 / 2^(d/1000)) atTop (𝓝 0) := by
    have u := f.const_mul 24000000
    rw [mul_zero] at u
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ u
    filter_upwards [eventually_ge_atTop 1000] with d hd
    have e : (d:ℝ) ≤ 2000 * ((d/1000 : ℕ) : ℝ) := by
      exact_mod_cast (show d ≤ 2000*(d/1000) by omega)
    simp only [Function.comp_apply,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [pow_le_pow_left₀ (by positivity) e 2]
  have k := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).const_mul tailFive
  unfold err
  simpa only [mul_zero,add_zero] using g.add k

lemma error_eq (d : ℕ) : err d / 4^d =
    (3*(d:ℝ)*(2*d)) / cutoff d + tailFive / 5^d := by
  have e : cutoff d = 4^d * 2^(d/1000) := by
    unfold cutoff
    rw [pow_add,pow_mul]
    rfl
  rw [e,err,div_pow]
  push_cast
  field_simp
  ring

theorem rational (hd : 1000000 ≤ d) :
    1 - (defect d (index d) + correction d) - err d / 4^d ≤ alpha (d+1) := by
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub (mean (by omega : 10 ≤ d))).sub_const
    (err d / 4^d)
  apply glue (by omega) _ lim
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨A, hA, hcard⟩ := finite hd N
  refine ⟨A,hA,?_⟩
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hc : (N:ℝ) ≤ countA A N + (total 6 (G d) N : ℝ) +
      (↑(N/cutoff d) : ℝ) * (3*(d:ℝ)*(2*d)) +
      ∑ r ∈ Icc 5 N, (↑(N/r^d) : ℝ) := by exact_mod_cast hcard
  have hq := mul_le_mul_of_nonneg_right (Nat.cast_div_le (m := N) (n := cutoff d) (α := ℝ))
    (by positivity : 0 ≤ 3*(d:ℝ)*(2*d))
  rw [le_div_iff₀ hp,sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul,error_eq]
  rw [add_mul,div_mul_eq_mul_div,mul_comm _ (N:ℝ),← div_mul_eq_mul_div]
  linarith only [hc,hq,tail_sum d N (by omega)]

def residual (a : ℕ → ℝ) (d : ℕ) :=
  4^d * (1-a d-(1/2^(d+1) + coefficient d / 3^d))

def third (d : ℕ) : ℝ := 4^d * correction d

variable (A : ℕ → ℝ) (ha : ∀ d, A d = alpha (d+1) ∨ A d = integerAlpha d)
include ha

theorem bounds (hd : 1000000 ≤ d) :
    third d ≤ residual A d ∧ residual A d ≤ third d + err d := by
  have le := (int_bound (by omega : 2 ≤ d) (index_spec d).1 (index_spec d).2).1
  have s : alpha (d+1) ≤ A d ∧ A d ≤ integerAlpha d := by
    rcases ha d with h|h <;> rw [h]
    · exact ⟨le_rfl,le⟩
    exact ⟨le,le_rfl⟩
  unfold third residual
  rw [← defect_formula]
  have hp : (0:ℝ) < 4^d := by positivity
  constructor
  · apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [s.2,integer (by omega : 10 ≤ d)]
  rw [← sub_le_iff_le_add',← mul_sub, mul_comm, ← le_div_iff₀ hp]
  linarith only [s.1,rational hd]

theorem expansion : Tendsto (fun d => residual A d - third d) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ err_zero
  · filter_upwards [eventually_ge_atTop 1000000] with d hd
    exact sub_nonneg.mpr (bounds A ha hd).1
  filter_upwards [eventually_ge_atTop 1000000] with d hd
  exact sub_le_iff_le_add'.mpr (bounds A ha hd).2

end MasterThesis.Simplex.Third
