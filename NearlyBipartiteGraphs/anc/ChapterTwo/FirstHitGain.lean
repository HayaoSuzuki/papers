module

public import ChapterTwo.FirstHit
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace MasterThesis.FirstHitGain
open Finset
variable {ι : Type*}

/-- The relative orientation of the first two layers can be chosen by sign. -/
theorem cheaper (a b : ℝ) : min a b = (a+b)/2 - |a-b|/2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Contract first over the two neighborhoods, then over the exterior. -/
theorem square_identity (I J : Finset ι) (x a s F : ι → ℝ) (e : ι → ι → ℝ)
    (ha : ∀ i ∈ I, a i = ∑ w ∈ J, x w * s w * e i w)
    (hF : ∀ w ∈ J, F w = ∑ i ∈ I, x i * a i * e i w) :
    ∑ i ∈ I, x i * a i ^ 2 = ∑ w ∈ J, x w * s w * F w := by
  calc
    _ = ∑ i ∈ I, ∑ w ∈ J, x w * s w * (x i * a i * e i w) := by
      refine sum_congr rfl fun i hi => ?_
      rw [pow_two, ← mul_assoc, show x i * a i * a i =
        x i * a i * (∑ w ∈ J, x w * s w * e i w) by rw [← ha i hi], mul_sum]
      exact sum_congr rfl fun w _ => by ring
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun w hw => by rw [hF w hw, mul_sum]

theorem detect (I J : Finset ι) (x a s F : ι → ℝ) (e : ι → ι → ℝ)
    (hx : ∀ i ∈ I, 0 < x i)
    (ha : ∀ i ∈ I, a i = ∑ w ∈ J, x w * s w * e i w)
    (hF : ∀ w ∈ J, F w = ∑ i ∈ I, x i * a i * e i w)
    (zero : ∀ w ∈ J, F w = 0) : ∀ i ∈ I, a i = 0 := by
  intro i hi
  by_contra bad
  have q := square_identity I J x a s F e ha hF
  have h : 0 < ∑ j ∈ I, x j * a j ^ 2 :=
    sum_pos' (fun j hj => mul_nonneg (hx j hj).le (sq_nonneg _))
      ⟨i, hi, mul_pos (hx i hi) (sq_pos_of_ne_zero bad)⟩
  rw [q] at h
  exact h.ne' (sum_eq_zero fun w hw => by rw [zero w hw, mul_zero])

theorem tangent {t : ℝ} (ht : 0 < t) :
    16-64*t ≤ 1/t := by
  apply (le_div_iff₀ ht).mpr
  linarith only [sq_nonneg (1-8*t)]

/-- Gain on an individual edge, with the total ordered edge mass cleared. -/
theorem compare {p t D : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (h : 2*t ≤ D) :
    p*(D-2*t)*(8-32*t) ≤ D/2*(p/t)-p := by
  have a := mul_le_mul_of_nonneg_left (tangent ht)
    (mul_nonneg hp (sub_nonneg.mpr h))
  calc
    _ ≤ p*(D-2*t)*(1/t)/2 := by linarith only [a]
    _ = _ := by field_simp

theorem compare_sum (I : Finset ι) (x b t : ι → ℝ) (D : ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hb : ∀ i ∈ I, 0 ≤ b i)
    (ht : ∀ i ∈ I, 0 < t i) (h : ∀ i ∈ I, 2*t i ≤ D) :
    ∑ i ∈ I, x i * (b i*(D-2*t i)*(8-32*t i)) ≤
      D/2 * (∑ i ∈ I, x i * (b i / t i)) - ∑ i ∈ I, x i * b i := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm (D/2), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (compare (hb i hi) (ht i hi) (h i hi)) (hx i hi)

/-- Convert the integer score to the saving over the first edge alone.
A is the integral of the absolute boundary difference, H the signed test. -/
theorem saving {D C J A H G : ℝ} (hd : 0 < D) (upper : D ≤ 8/25)
    (nonneg : 0 ≤ A) (signed : H ≤ A)
    (rep : G ≤ D/2*J-C) (verified : D/200 < G + 25/8*H) :
    D/4-J/4-A/(2*D^2) < D/4-C/(2*D)-1/400 := by
  have h : 25/8*H ≤ A/D := by
    apply le_trans (mul_le_mul_of_nonneg_left signed (by norm_num : (0:ℝ) ≤ 25/8))
    apply (le_div_iff₀ hd).mpr
    linarith only [mul_le_mul_of_nonneg_left upper nonneg]
  have q : 0 < D/2*J-C + A/D-D/200 := by linarith only [h, rep, verified]
  apply sub_pos.mp
  have eq : D/4-C/(2*D)-1/400-(D/4-J/4-A/(2*D^2)) =
      (D/2*J-C + A/D-D/200)/(2*D) := by field_simp; ring
  rw [eq]
  exact div_pos q (by positivity)

end MasterThesis.FirstHitGain
