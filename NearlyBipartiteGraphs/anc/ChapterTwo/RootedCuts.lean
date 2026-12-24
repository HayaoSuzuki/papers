module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.RootedCuts
open Finset

/-- At a fixed root, average the monochromatic indicators of the masks
(including their reflections) before charging the edges. -/
theorem average {ι κ : Type*} (I : Finset ι) (E : Finset κ)
    (w : ι → ℝ) (hit : ι → κ → ℝ) (c p : κ → ℝ) {B : ℝ}
    (pos : ∀ i ∈ I, 0 ≤ w i) (mass : ∑ i ∈ I, w i = 1)
    (prob : ∀ e ∈ E, ∑ i ∈ I, w i * hit i e = p e)
    (cut : ∀ i ∈ I, B ≤ ∑ e ∈ E, hit i e * c e) :
    B ≤ ∑ e ∈ E, p e * c e := by
  calc
    B = ∑ i ∈ I, w i * B := by rw [← sum_mul, mass, one_mul]
    _ ≤ ∑ i ∈ I, w i * ∑ e ∈ E, hit i e * c e :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (cut i hi) (pos i hi)
    _ = _ := by
      simp only [mul_sum, ← mul_assoc]
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [← sum_mul, prob e he]

/-- The actual edge cost c is at most the completed product y. -/
theorem discount {c y p : ℝ} (a g : ℝ) (hc : 0 ≤ c) (cap : c ≤ y) :
    p*c ≤ a*y - g*(y-c) + (max p g - a)*y := by
  have h := mul_le_mul_of_nonneg_right (le_max_left p g) hc
  have k := mul_le_mul_of_nonneg_right (le_max_right p g) (sub_nonneg.mpr cap)
  linarith

/-- Sum the discounted costs over roots. The residual polynomial is
nonnegative on the simplex by its coefficients. The value q r of each
quadratic form is nonnegative by positive semidefiniteness. L is the
extra term in the parity argument, or zero in the unconditional case. -/
theorem rooted {ι κ : Type*} (R : Finset ι) (E : Finset κ)
    (x q : ι → ℝ) (c y : ι → κ → ℝ) (p : κ → ℝ)
    {B M F a b g L : ℝ}
    (pos : ∀ r ∈ R, 0 ≤ x r) (mass : ∑ r ∈ R, x r = 1)
    (cost : ∀ r ∈ R, ∑ e ∈ E, c r e = M)
    (full : ∀ r ∈ R, ∑ e ∈ E, y r e = F)
    (cap : ∀ r ∈ R, ∀ e ∈ E, 0 ≤ c r e ∧ c r e ≤ y r e)
    (cut : ∀ r ∈ R, B ≤ ∑ e ∈ E, p e * c r e)
    (psd : ∀ r ∈ R, 0 ≤ q r)
    (extra : 0 ≤ L)
    (cubic : (∑ r ∈ R, x r * (q r + ∑ e ∈ E, (max (p e) g - a)*y r e)) + L ≤ b) :
    B ≤ a*F + b - g*(F-M) := by
  have point (r) (hr : r ∈ R) :
      B - (a*F - g*(F-M)) ≤ q r + ∑ e ∈ E, (max (p e) g - a)*y r e := by
    have h := sum_le_sum (s := E) fun e he =>
      discount (p := p e) a g (cap r hr e he).1 (cap r hr e he).2
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, cost r hr, full r hr] at h
    linarith only [cut r hr, h, psd r hr]
  have h := (sum_le_sum fun r hr =>
    mul_le_mul_of_nonneg_left (point r hr) (pos r hr)).trans
    (show _ ≤ b from le_trans (le_add_of_nonneg_right extra) cubic)
  rw [← sum_mul, mass, one_mul] at h
  linarith only [h]

/-- Undo normalization by the total component mass in a block. -/
theorem block {s t loss K U a b g : ℝ} (hs : 0 < s)
    (bound : (t+loss)/s^2 ≤ a*(U/s^2) + b - g*(U/s^2 - K/s^2)) :
    t + loss ≤ a*U + b*s^2 - g*(U-K) := by
  field_simp at bound
  linarith only [bound]

/-- For the actual mass row the completion term cancels. -/
theorem improvement {s t loss K U a b ρ : ℝ}
    (bound : t + loss ≤ a*U + b*s^2 - a*(U-K))
    (gain : b*s^2 < (ρ-a)*K) : t + loss < ρ*K := by
  linarith

/-- Let u and v be the two opposite residue-class differences modulo four,
and d the mass on even vertices minus that on odd vertices. One of these
two cubic corrections is nonnegative on the probability simplex. -/
theorem parity (u v d : ℝ) :
    0 ≤ 0.000564 * (0.41*(u^2+v^2) - d*(u^2-v^2)) ∨
    0 ≤ 0.0002715 * (d^2-0.41^2) := by
  by_cases h : d^2 < 0.41^2
  · left
    have lo : 0 ≤ 0.41+d := by nlinarith [sq_nonneg (d+0.41)]
    have hi : 0 ≤ 0.41-d := by nlinarith [sq_nonneg (d-0.41)]
    linarith only [mul_nonneg lo (sq_nonneg v), mul_nonneg hi (sq_nonneg u)]
  · right
    linarith

/-- Sufficient conditions on twice the actual or completed edge mass. -/
theorem limits40 {B M F : ℝ} (cap : M ≤ F)
    (sub : B ≤ 0.254682*F + 0.0039403 - 0.254682*(F-M))
    (branch : B ≤ 0.23346*F + 0.0065133 - 0.1*(F-M) ∨
              B ≤ 0.23385*F + 0.0064571 - 0.1*(F-M))
    (small : 2*M ≤ 0.283174 ∨ 2*F ≤ 0.286873) : B ≤ 1/25 := by
  rcases small with h | h
  · linarith
  · rcases branch with lo | hi <;> linarith

theorem limits55 {B M F : ℝ} (cap : M ≤ F)
    (sub : B ≤ 0.260704*F + 0.00323225 - 0.260704*(F-M))
    (full : B ≤ 0.2534831*F + 0.003978395 - 0.153*(F-M))
    (small : 2*M ≤ 0.282065 ∨ 2*F ≤ 0.284213) : B ≤ 1/25 := by
  rcases small with h | h <;> linarith

end MasterThesis.RootedCuts
