module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.ThreeColors
open Finset

/-- Gain from optimizing the root class. Common mass c lies between
zero and the degree d. The convention for division handles isolates. -/
theorem gain {d c : ℝ} (hc : 0 ≤ c) (hd : c ≤ d) :
    d - 3*c + 2*c^2/d ≤ max 0 (d-2*c) := by
  rcases eq_or_lt_of_le (hc.trans hd) with h|h
  · subst d
    have : c = 0 := le_antisymm hd hc
    simp [this]
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ h]
  rcases le_total d (2*c) with hs|hs
  · rw [max_eq_left (by linarith : d-2*c ≤ 0)]
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hs)]
  · rw [max_eq_right (sub_nonneg.mpr hs)]
    nlinarith only [mul_le_mul_of_nonneg_left hs hc]

/-- Two contributions to a common neighborhood and both orders of
the roots. This is the comparison with the weighted four-cycle count. -/
theorem moment {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) :
    4*a*b/(p*q) ≤ ((a+b)^2/p^2 + (a+b)^2/q^2)/2 := by
  field_simp
  nlinarith only [sq_nonneg ((p-q)*(a+b)), mul_nonneg (mul_pos hp hq).le (sq_nonneg (a-b))]

/-- Sum the pointwise comparison over each ordered pair in a color class.
The parameters a,b represent common mass in the other two classes and
p is the square root of the degree. -/
theorem block {ι : Type*} (I : Finset ι) (x p : ι → ℝ) (a b : ι → ι → ℝ)
    (weights : ∀ i ∈ I, 0 ≤ x i) (pos : ∀ i ∈ I, 0 < p i)
    (ha : ∀ i j, a i j = a j i) (hb : ∀ i j, b i j = b j i) :
    (∑ i ∈ I, ∑ j ∈ I, x i*x j*(4*a i j*b i j/(p i*p j))) ≤
    ∑ i ∈ I, ∑ j ∈ I, x i*x j*((a i j+b i j)^2/p j^2) := by
  let f (i j : ι) := x i*x j*((a i j+b i j)^2/p j^2)
  have swap : (∑ i ∈ I, ∑ j ∈ I, f j i) = ∑ i ∈ I, ∑ j ∈ I, f i j := sum_comm
  have h : (∑ i ∈ I, ∑ j ∈ I, x i*x j*(4*a i j*b i j/(p i*p j))) ≤
      ∑ i ∈ I, ∑ j ∈ I, (f j i + f i j)*(1/2) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    apply (mul_le_mul_of_nonneg_left (moment (a := a i j) (b := b i j)
      (pos i hi) (pos j hj)) (mul_nonneg (weights i hi) (weights j hj))).trans
    dsimp [f]
    rw [ha j i, hb j i]
    exact le_of_eq (by ring)
  simp only [← sum_mul, sum_add_distrib, swap] at h
  change _ ≤ ∑ i ∈ I, ∑ j ∈ I, f i j
  linarith only [h]

/-- The lower bound on one squared entry, with an adjustment at each endpoint. -/
theorem entry (f l u v : ℝ) :
    4*l*f + 8*(u+v)*f - l^2/2 - (2*l*u+4*u^2) - (2*l*v+4*v^2)
      ≤ 8*f^2 := by
  linarith only [sq_nonneg (4*f-l-2*u-2*v), sq_nonneg (u-v)]

/-- Correction when the degree of a neighbor is too small. -/
theorem correction {x u c y : ℝ} (pos : 0 ≤ x) (bound : x ≤ u) :
    c*x - u*max 0 (c-y) ≤ y*x := by
  have h := mul_le_mul (le_max_right 0 (c-y)) bound pos (le_max_left _ _)
  linarith

/-- Sum of the three squared pair-mass differences. -/
theorem variance (p q r : ℝ) :
    3*((q+r-2*(p+q+r)/3)^2 + (p+r-2*(p+q+r)/3)^2 +
       (p+q-2*(p+q+r)/3)^2) = (p-q)^2+(q-r)^2+(r-p)^2 := by
  ring

/-- Cauchy and completing the square, with l = 18/25. Here E measures
the color mass deviations and w is the mean absolute imbalance. -/
theorem classes {E w z : ℝ} (nonneg : 0 ≤ E) (bound : 6*z^2 ≤ E*w^2) :
    z - 81*E/625 ≤ 625*w^2/1944 := by
  by_contra! h
  have ht : 0 ≤ 81*E/625 + 625*w^2/1944 := by nlinarith [sq_nonneg w]
  have hh := pow_lt_pow_left₀ (show 81*E/625 + 625*w^2/1944 < z by linarith)
    ht (show (2:ℕ) ≠ 0 by decide)
  linarith only [hh, bound, sq_nonneg (81*E/625 - 625*w^2/1944)]

/-- Charge only the excess above the local tolerance. -/
theorem excess {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (upper : w ≤ 1/2)
    (error : w ≤ 1/10 + t) :
    625*w^2/1944 ≤ w/30 + 625*t/3888 := by
  linarith only [mul_le_mul_of_nonneg_left error hw, mul_le_mul_of_nonneg_right upper ht, hw]

/-- Scalar comparison after averaging the two coloring procedures.
The polynomial certificate is an independent exact calculation. -/
theorem combine {B D w F t : ℝ} (pos : 0 ≤ t) (first : 6*B ≤ D-w)
    (second : B ≤ D/6 + F + 625*t/3888)
    (poly : D/6 + 2/5*F - w/10 ≤ 199/5000 + 17/25*t) :
    B ≤ 199/5000 + 3/4*t := by
  linarith

/-- Allow edges inside the initial three classes. -/
theorem transfer {B b j t : ℝ} (lift : B ≤ b+j)
    (proper : b ≤ 199/5000 + 3/4*t)
    (budget : j + 3/4*t ≤ 1/5000) : B ≤ 1/25 := by
  linarith

end MasterThesis.ThreeColors
