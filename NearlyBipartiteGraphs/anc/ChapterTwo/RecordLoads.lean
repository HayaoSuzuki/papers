module

public import ChapterTwo.TrimPacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace MasterThesis.RecordLoads
open Finset

/-- The tested affine expression is tangent to the quadratic upper bound. -/
theorem tangent {D P W : ℝ} (hd : 0 < D)
    (cert : W < 4/5*P-2/125*D) : D * W < 10*P^2 := by
  linarith only [mul_lt_mul_of_pos_left cert hd, sq_nonneg (P-D/25)]

/-- A reciprocal estimate for each path in the random ordering argument. -/
theorem competitor {r a : ℝ} (hr : 0 < r) : 2*a-a^2*r ≤ 1/r := by
  apply (le_div_iff₀ hr).mpr
  linarith only [sq_nonneg (1-a*r)]

/-- Use the same tangent for every path, optimizing at a = N/T. -/
theorem random_order {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) {T : ℝ} (pos : 0 < T) (agg : ∑ i ∈ I, r i ≤ T) :
    (#I : ℝ)^2 / T ≤ ∑ i ∈ I, 1 / r i := by
  let a : ℝ := #I / T
  have h := sum_le_sum fun i hi => competitor (a := a) (hr i hi)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  apply le_trans _ h
  have eq : (#I : ℝ)^2 / T = #I * (2*a) - a^2*T := by
    dsimp [a]
    field_simp
    ring
  linarith only [eq, mul_le_mul_of_nonneg_left agg (sq_nonneg a)]

theorem retained {D P W n : ℝ} (hd : 0 < D) (hn : 0 < n) (hw : 0 < W)
    (cert : W < 4/5*P-2/125*D) :
    D*n^2/20 < (P*n^4/2)^2 / (n^6*W/2) := by
  apply (lt_div_iff₀ (by positivity : 0 < n^6*W/2)).mpr
  linarith only [mul_lt_mul_of_pos_right (tangent hd cert) (by positivity : 0 < n^8)]

theorem overload {z c : ℝ} (hc : c ≤ 5/2) :
    4 * max (z-7/2) 0 ≤ (z-c)^2 := by
  rcases le_total 0 (z-7/2) with h | h
  · rw [max_eq_left h]
    linarith only [hc, sq_nonneg (z-c-2)]
  · rw [max_eq_right h, mul_zero]
    exact sq_nonneg _

theorem centered {ι : Type*} (I : Finset ι) (p z : ι → ℝ) (c : ℝ)
    (hc : c ≤ 5/2) (hp : ∀ i ∈ I, 0 ≤ p i) :
    4 * (∑ i ∈ I, p i * max (z i-7/2) 0) ≤ (∑ i ∈ I, p i * z i^2) -
      2*c*(∑ i ∈ I, p i * z i) + c^2*(∑ i ∈ I, p i) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (overload (z := z i) hc) (hp i hi)]

theorem trimmed_mass {D E N u v paid : ℝ} (hd : 2486/10000 ≤ D)
    (moment : E+N < 10)
    (eg : 4*u ≤ E - 2*(5/2)*3 + (5/2)^2*1)
    (ng : 4*v ≤ N - 2*(1/3)*1 + (1/3)^2*((1-D)/D))
    (lost : D/7-paid ≤ D/7*(u+v)) : 11*D/100 < paid := by
  have d : 0 < D := by linarith
  have q : (1-D)/D < 303/100 := (div_lt_iff₀ d).mpr (by linarith)
  have t : u+v < 23/100 := by linarith
  linarith only [mul_lt_mul_of_pos_left t d, lost]

theorem path_cap {D P n : ℝ} (hd : 0 < D) (hn : 0 < n)
    (hp : 9/200*(747/1000*D) < P) : 2*D/(7*P*n^2) < 9/n^2 := by
  have p : 0 < P := by linarith
  field_simp
  linarith

end MasterThesis.RecordLoads
