module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.NearRegular
open Finset

variable {ι : Type*}

/-- Given one vertex of degree d, draw two independent neighbors or
nonneighbors. The probes measure the product of its two degree slacks. -/
theorem degree_moment (I : Finset ι) (x a : ι → ℝ) {l h : ℝ}
    (one : ∑ j ∈ I, x j = 1)
    (lo : l ≤ ∑ j ∈ I, x j * a j) (hi : ∑ j ∈ I, x j * a j ≤ h) :
    0 ≤ ∑ j ∈ I, ∑ k ∈ I, x j * (a j - l) * (x k * (h - a k)) := by
  simp only [← mul_sum, ← sum_mul]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]
  rw [← mul_sub]
  exact mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)

/-- A signed row on a rooted type uses the endpoint selected by its sign. -/
theorem degree_row {l h d w : ℝ} (lo : l ≤ d) (hi : d ≤ h) :
    0 ≤ w * (d - if 0 < w then l else h) := by
  by_cases hw : 0 < w
  · rw [ite_eq_left hw]
    exact mul_nonneg hw.le (sub_nonneg.mpr lo)
  · rw [ite_eq_right hw]
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hw) (sub_nonpos.mpr hi)

/-- The step from a common-neighbor score to the positive deficit. -/
theorem common_bound {c z t : ℝ} (hz : 0 ≤ z) (hc : z ≤ c) :
    z * (t - c) ≤ c * max (t - c) 0 :=
  (mul_le_mul_of_nonneg_left (le_max_left _ _) hz).trans
    (mul_le_mul_of_nonneg_right hc (le_max_right _ _))

/-- Below the change of slope use the bound obtained by dilution.
m is the mean degree of the two endpoints, u the degree in the middle. -/
theorem low_threshold {m u D B : ℝ}
    (hD : 0 ≤ D) (hB : 1243/5000 * B ≤ D / 25)
    (high : D ≤ 3197/10000) (hm : m ≤ 3207/10000) (hu : u ≤ 3207/10000)
    (spread : D ≤ m + 1/1000) (spread' : D ≤ u + 1/1000) :
    498/1000 * m - 4/100 + 1/10000 ≤ m/2 - 2*B*(1-u-m) := by
  have h : D * (1 - u - m) ≤ (m + 1/1000) * (1 - 2*m) := by
    linarith only [mul_nonneg (sub_nonneg.mpr spread)
      (show 0 ≤ 1 - D - 2*m by linarith only [high, hm]),
      mul_le_mul_of_nonneg_left spread' hD]
  have mul := mul_le_mul_of_nonneg_right hB
    (show 0 ≤ 1 - u - m by linarith only [hu, hm])
  linarith only [mul, h, sq_nonneg (m - 198357/800000)]

/-- The global bound on B gives a steeper line. -/
theorem high_threshold {m u B : ℝ} (hB : B ≤ 2/47) (h : 0 ≤ m)
    (hm : m ≤ 3207/10000) (hu : u ≤ 3207/10000) (spread : m ≤ u + 1/1000) :
    67/100 * m - 855/10000 + 3/10000 ≤ m/2 - 2*B*(1-u-m) := by
  linarith only [h, spread, mul_le_mul_of_nonneg_right hB
    (show 0 ≤ 1 - u - m by linarith only [hm, hu])]

/-- Reverse a walk of length two and average its two return gains. -/
theorem reversed_gain (i u v c B : ℝ) :
    ((i/2 - c - 2*B*(1-u-v)) + (v/2 - c - 2*B*(1-u-i))) / 2 =
      (i+v)/4 - 2*B*(1-u-(i+v)/2) - c := by ring

theorem wedge_return {a b t ε : ℝ} (he : 0 ≤ ε) (gain : t + ε ≤ (a + b) / 2) :
    8 * ε * max t 0 ≤ max a 0 ^ 2 + max b 0 ^ 2 := by
  by_cases h : 0 ≤ t
  · rw [max_eq_left h]
    have hp : 2 * (t + ε) ≤ max a 0 + max b 0 := by
      linarith only [gain, le_max_left a 0, le_max_left b 0]
    have hsq := mul_self_le_mul_self (show 0 ≤ 2 * (t + ε) by positivity) hp
    linarith only [hsq, sq_nonneg (t - ε), sq_nonneg (max a 0 - max b 0)]
  · rw [max_eq_right (le_of_not_ge h), mul_zero]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Sum over ordered walks, using a weight-preserving reversal. -/
theorem total_return (I : Finset ι) (w a b t : ι → ℝ) {ε γ : ℝ}
    (he : 0 < ε) (hw : ∀ i ∈ I, 0 ≤ w i)
    (gain : ∀ i ∈ I, t i + ε ≤ (a i + b i) / 2)
    (flip : (∑ i ∈ I, w i * max (a i) 0 ^ 2) = ∑ i ∈ I, w i * max (b i) 0 ^ 2)
    (many : γ < ∑ i ∈ I, w i * max (t i) 0) :
    8 * ε * γ < 2 * ∑ i ∈ I, w i * max (a i) 0 ^ 2 := by
  have h : (∑ i ∈ I, 8 * ε * (w i * max (t i) 0)) ≤
      ∑ i ∈ I, (w i * max (a i) 0 ^ 2 + w i * max (b i) 0 ^ 2) := by
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (wedge_return he.le (gain i hi)) (hw i hi)
  rw [← mul_sum, sum_add_distrib, ← flip] at h
  linarith only [h, mul_lt_mul_of_pos_left many (by positivity : 0 < 8 * ε)]

/-- A common choice of the step size works for every edge in the range. -/
theorem return_coefficient {i s B c : ℝ} (hi : i ≤ 3207/10000)
    (hs : s ≤ 6414/10000) (hc : 0 ≤ c) (lo : 1/25 ≤ B) (hiB : B ≤ 2/47) :
    max (i/2-c-2*B*(1-s)) 0 ≤ 132/1000 ∧
      6 ≤ (132/1000-B*s)/(132/1000)^2 := by
  have hB : 0 ≤ B := by linarith
  constructor
  · apply max_le
    · linarith only [hi, hc, lo, mul_le_mul_of_nonneg_left hs hB]
    · norm_num
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < (132/1000)^2)).mpr
    linarith only [hiB, mul_le_mul_of_nonneg_left hs hB]

end MasterThesis.NearRegular
