module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.FractionalCuts
open Finset

variable {ι κ : Type*}

/-- The score at the distinguished draw has already been averaged over the
other five draws. Average the signed term over the independent sets. -/
theorem marked_average (I : Finset ι) (J : Finset κ) (x z : ι → ℝ)
    (w : κ → ℝ) (a : κ → ι → ℝ) (p : ℝ) (mass : ∑ j ∈ J, w j = 1) :
    (∑ j ∈ J, w j * ∑ i ∈ I, x i * z i * (a j i - p)) =
    ∑ i ∈ I, x i * z i * ((∑ j ∈ J, w j * a j i) - p) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h : (∑ j ∈ J, w j * (x i * z i * (a j i - p))) =
      x i * z i * (∑ j ∈ J, w j * (a j i - p)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mass, one_mul]

/-- Remove vertices of negative score from an independent set before
applying the signed estimate. The total positive weight can only grow. -/
theorem truncate {p selected total positive margin : ℝ} (hp : 0 ≤ p)
    (ht : total ≤ positive) (hs : selected - p*total < -margin) :
    selected < p*positive - margin := by
  linarith only [hs, mul_le_mul_of_nonneg_left ht hp]

/-- Apply the signed estimate to the positive part of the selected set.
The hypothesis is needed only for this subset, which is again independent. -/
theorem positive_part (I S : Finset ι) (x z : ι → ℝ) {p margin : ℝ}
    (hp : 0 ≤ p) (hx : ∀ i ∈ I, 0 ≤ x i)
    (signed : (∑ i ∈ S with 0 < z i, x i * z i) -
        p * (∑ i ∈ I, x i * z i) < -margin) :
    (∑ i ∈ S, x i * max 0 (z i)) <
      p * (∑ i ∈ I, x i * max 0 (z i)) - margin := by
  have eq : (∑ i ∈ S with 0 < z i, x i * z i) = ∑ i ∈ S, x i * max 0 (z i) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : 0 < z i
    · rw [ite_eq_left h, max_eq_right h.le]
    · rw [ite_eq_right h, max_eq_left (le_of_not_gt h), mul_zero]
  rw [eq] at signed
  exact truncate hp (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) (hx i hi)) signed

theorem deficit (I : Finset ι) (x y a : ι → ℝ) (p : ℝ)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ x i) :
    p * (∑ i ∈ I, y i) - (∑ i ∈ I, y i * a i) ≤
      ∑ i ∈ I, x i * max 0 (p - a i) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm p, ← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hy i hi).1).trans
    (mul_le_mul_of_nonneg_right (hy i hi).2 (le_max_left _ _))

theorem low_density {D y : ℝ} (density : D ≤ 308/1000)
    (cut : 3999/100000 ≤ D/2-y) :
    y < 10/27*D - 46/10000000 := by linarith

theorem missing_mass {s : ℝ} (hs : s ≤ 1/100000) :
    10/27*s < 46/10000000 := by linarith

/-- At an edge the neighboring independent sets can be given opposite
colors. The first hypothesis bounds the cost of coloring the rest. -/
theorem edge_deficit {B u v : ℝ}
    (cut : 2*B ≤ 463/1000*(1-u-v)) (bad : 39999/1000000 ≤ B) :
    197/2000 ≤ (463/1000-u)+(463/1000-v) := by linarith

/-- The square centered at the two fractional cover values 0 and 1.
The graph argument supplies the degree moment and the incidence bound. -/
theorem cover_square (I : Finset ι) (x r f : ι → ℝ) {s m T : ℝ}
    (hx : ∀ i ∈ I, 0 ≤ x i) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1)
    (mass : ∑ i ∈ I, x i = s) (weight : ∑ i ∈ I, x i*f i = m)
    (degree : ∑ i ∈ I, x i*r i = 2*T)
    (second : ∑ i ∈ I, x i*(r i)^2 ≤ s*T)
    (incidence : T ≤ ∑ i ∈ I, x i*f i*r i)
    (small : 2*m ≤ s) (pos : 0 < s) :
    T ≤ m*(s-m) := by
  have point (i) (hi : i ∈ I) :
      0 ≤ x i * r i ^ 2 - 2*(s-2*m)*(x i*f i*r i) - 2*m*(x i*r i) +
        ((s-2*m)^2+2*m*(s-2*m))*(x i*f i) + m^2*x i := by
    have h := mul_nonneg (hx i hi) (sq_nonneg (r i - (s-2*m)*f i - m))
    have e := mul_nonneg (mul_nonneg (hx i hi) (sq_nonneg (s-2*m)))
      (mul_nonneg (hf i hi).1 (sub_nonneg.mpr (hf i hi).2))
    linarith only [h, e]
  have h := sum_nonneg point
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, degree, mass, weight] at h
  apply le_of_mul_le_mul_left _ pos
  have k := mul_le_mul_of_nonneg_left incidence (sub_nonneg.mpr small)
  linarith only [h, k, second]

/-- With a large fractional cover, center the degrees at s/2 instead. -/
theorem cover_large (I : Finset ι) (x r : ι → ℝ) {s T : ℝ}
    (hx : ∀ i ∈ I, 0 ≤ x i) (mass : ∑ i ∈ I, x i = s)
    (degree : ∑ i ∈ I, x i*r i = 2*T)
    (second : ∑ i ∈ I, x i*(r i)^2 ≤ s*T)
    (pos : 0 < s) : T ≤ s/2*(s-s/2) := by
  have point (i) (hi : i ∈ I) :
      0 ≤ x i * r i ^ 2 - s*(x i*r i) + (s^2/4)*x i := by
    linarith only [mul_nonneg (hx i hi) (sq_nonneg (r i - s/2))]
  have h := sum_nonneg point
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, degree, mass] at h
  apply le_of_mul_le_mul_left _ pos
  linarith only [second, h]

/-- The exceptional set can be colored as one class. -/
theorem pentagon {s m T J M B : ℝ}
    (hm : 0 ≤ m) (size : s ≤ 853/10000)
    (loss : J ≤ 463/1000*s - 197/2000*m)
    (internal : T ≤ m*(s-m)) (density : M ≤ 3197/20000)
    (cut : 5*B ≤ M+J+2*T) : B < 39999/1000000 := by
  linarith only [loss, internal, density, cut, size,
    mul_le_mul_of_nonneg_left size hm, sq_nonneg (m-721/40000)]

theorem bipartite_deletion {s J B : ℝ} (bad : 1/25 < B)
    (cut : 2*B ≤ J) (capacity : J ≤ 463/1000*s) :
    80/463 < s := by linarith

end MasterThesis.FractionalCuts
