module

public import Cubelike.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Cubelike
open Finset
open scoped Classical

/-! A supporting line for the convex function in the proof of Theorem 1.
We work with unnormalized coefficients. Write a, b for the numbers of
steps on the two sides, L = b - a and q = 1 - 2b/N. The tangent is
taken where t/(L-t) = q. Clearing the denominator before summing
also covers y = 0 and the endpoint x = -L. -/

private def tangent (a L q x y : ℝ) : ℝ :=
  L * (a * x^2 - x * x^2) - L * q^2 * (a * y^2 - x * y^2) +
    2*q*((1+q)*a + q*L) * ((1+q)*(x*y^2) + q*L*y^2)

private theorem tangent_nonneg {a L q x y : ℝ} (hl : 0 ≤ L) (hq : 0 ≤ q)
    (hx : x ≤ a) (hm : -(L + x) ≤ y) (hp : y ≤ L + x) :
    0 ≤ tangent a L q x y := by
  let D := (1+q)*x + q*L
  let c := 2*q*(1+q)*D - L*q^2
  have base : 0 ≤ L*x^2 + c*y^2 := by
    rcases le_total 0 c with hc | hc
    · exact add_nonneg (mul_nonneg hl (sq_nonneg _)) (mul_nonneg hc (sq_nonneg _))
    have hd : 0 ≤ L + x := by linarith only [hm, hp]
    calc
      0 ≤ D^2 * (L + 2*q*(L+x)) := by positivity
      _ = L*x^2 + c*(L+x)^2 := by unfold c D; ring
      _ ≤ L*x^2 + c*y^2 := by
        exact add_le_add_right (mul_le_mul_of_nonpos_left (sq_le_sq' hm hp) hc) _
  calc
    0 ≤ (a-x) * (L*x^2 + c*y^2) + 2*q*D^2*y^2 :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hx) base) (by positivity)
    _ = tangent a L q x y := by unfold tangent c D; ring

private theorem tangent_sum {I : Type*} [Fintype I] (x y : I → ℝ) {a b N : ℝ}
    (xx : ∑ j, (x j)^2 = N*a) (yy : ∑ j, (y j)^2 = N*b)
    (xxx : ∑ j, x j * (x j)^2 = 0) (xyy : ∑ j, x j * (y j)^2 = 0)
    (L q : ℝ) :
    ∑ j, tangent a L q (x j) (y j) =
      N * (L*a^2 - L*q^2*a*b + 2*q*((1+q)*a + q*L)*q*L*b) := by
  simp only [tangent, sum_add_distrib, sum_sub_distrib, ← mul_sum, xx, yy, xxx, xyy]
  ring

/-- The two copies of the trivial character on the kernel give a lower
bound for the sum of the nonnegative tangent remainders. -/
theorem halves_of_moments {I : Type*} [Fintype I] {a b N : ℝ}
    (hn : 0 < N) (ha : 0 < a) (hab : a ≤ b) (hb : 4*b ≤ N)
    (x y : I → ℝ) (z i : I) (hi : z ≠ i)
    (xz : x z = a) (yz : y z = b) (xi : x i = a) (yi : y i = -b)
    (hx : ∀ j, x j ≤ a)
    (hm : ∀ j, -(b-a + x j) ≤ y j) (hp : ∀ j, y j ≤ b-a + x j)
    (xx : ∑ j, (x j)^2 = N*a) (yy : ∑ j, (y j)^2 = N*b)
    (xxx : ∑ j, x j * (x j)^2 = 0) (xyy : ∑ j, x j * (y j)^2 = 0) :
    a ≤ b * (1 - 2*b/N)^2 := by
  let q := 1 - 2*b/N
  have hq : 1/2 ≤ q := by
    have : 2*b/N ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
    unfold q
    linarith
  have hq0 : 0 < q := by linarith
  have hbn : 0 < b := ha.trans_le hab
  have rel : 2*b = (1-q)*N := by
    unfold q
    rw [sub_sub_cancel, div_mul_cancel₀ _ hn.ne']
  let L := b-a
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have h : (∑ j ∈ ({z,i} : Finset I), tangent a L q (x j) (y j)) ≤
      ∑ j, tangent a L q (x j) (y j) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      tangent_nonneg hL hq0.le (hx j) (hm j) (hp j)
  rw [sum_pair hi, xz, yz, xi, yi, tangent_sum x y xx yy xxx xyy] at h
  let factor := a^2 + (2*q-1)*a*b + 2*q^2*b^2
  have hfactor : 0 < factor := by
    have : 0 ≤ 2*q-1 := by linarith
    unfold factor
    positivity
  apply le_of_mul_le_mul_left _ (mul_pos hn hfactor)
  change N * factor * a ≤ N * factor * (b * q^2)
  have reduce : N * factor * (a - b*q^2) =
      tangent a L q a b + tangent a L q a (-b) -
      N * (L*a^2 - L*q^2*a*b + 2*q*((1+q)*a + q*L)*q*L*b) -
      2*q*((1+q)*a + q*L)^2*b*(2*b - (1-q)*N) := by
    unfold factor L tangent
    ring
  rw [← sub_nonpos, ← mul_sub, reduce, ← rel, sub_self, mul_zero, sub_zero]
  exact sub_nonpos.mpr h

end Cubelike
