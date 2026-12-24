module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.PartitionCuts
open Finset

/-- The effective mass of a nonempty part is positive by weighted Mantel. -/
theorem effective {z u : ℝ} (pos : 0 < z) (mantel : 4*u ≤ z^2) :
    0 < Real.sqrt (z^2-2*u) ∧ Real.sqrt (z^2-2*u)^2 = z^2-2*u := by
  have h : 0 < z^2-2*u := by nlinarith
  exact ⟨Real.sqrt_pos.mpr h, Real.sq_sqrt h.le⟩

/-- Apply weighted Mantel to two parts after dividing their vertex weights
by t and r respectively. The square of the imbalance is additional slack. -/
theorem capacity {x y t r u v c : ℝ} (ht : 0 < t) (hr : 0 < r)
    (left : t^2 = x^2-2*u) (right : r^2 = y^2-2*v)
    (mantel : 4*(u/t^2 + v/r^2 + c/(t*r)) ≤ (x/t+y/r)^2) :
    c/(t*r) ≤ 1 - (x/t-y/r)^2/4 ∧ c ≤ t*r := by
  have h (a b w : ℝ) (hb : 0 < b) (eq : b^2 = a^2-2*w) :
      2*(w/b^2) = (a/b)^2-1 := by
    field_simp
    linarith
  have bound : c/(t*r) ≤ 1 - (x/t-y/r)^2/4 := by
    linarith only [mantel, h x t u ht left, h y r v hr right]
  refine ⟨bound, ?_⟩
  have one : c/(t*r) ≤ 1 := by linarith only [bound, sq_nonneg (x/t-y/r)]
  simpa using (div_le_iff₀ (mul_pos ht hr)).mp one

/-- k is g squared. Only parts containing an edge need the size bound. -/
theorem mass {ι : Type*} (I : Finset ι) (z t u : ι → ℝ) {k T : ℝ}
    (pos : ∀ i ∈ I, 0 < z i) (nonneg : ∀ i ∈ I, 0 ≤ u i)
    (small : ∀ i ∈ I, u i = 0 ∨ k*z i ≤ 2)
    (eq : ∀ i ∈ I, t i ^ 2 = z i ^ 2 - 2*u i)
    (total : ∑ i ∈ I, z i = 1) (reduced : ∑ i ∈ I, t i = T) :
    T^2 + k * ∑ i ∈ I, u i ≤ 1 := by
  have point (i) (hi : i ∈ I) :
      t i * (2*T) - z i * T^2 + k * u i ≤ z i := by
    have h : k*z i*u i ≤ 2*u i := by
      rcases small i hi with hu | hs
      · simp [hu]
      · exact mul_le_mul_of_nonneg_right hs (nonneg i hi)
    apply le_of_mul_le_mul_left _ (pos i hi)
    linarith only [eq i hi, sq_nonneg (t i - z i*T), h]
  have h := sum_le_sum point
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← mul_sum,
    total, reduced] at h
  linarith

/-- Lifting a coloring of the quotient pays all internal edges. -/
theorem transfer {B u t k : ℝ} (pos : 0 < k)
    (budget : t^2 + k*u ≤ 1) (color : B ≤ u + t^2/k) : B ≤ 1/k := by
  apply (le_div_iff₀ pos).mpr
  have h := mul_le_mul_of_nonneg_right color pos.le
  rw [add_mul, div_mul_cancel₀ _ pos.ne'] at h
  linarith

/-- Cost of identifying two vertices once short paths have been hit. -/
theorem identify {B b p q k : ℕ} (bad : p < B) (smaller : b ≤ q)
    (lift : B ≤ b + k) : p + 1 ≤ q + k := by
  omega

/-- In a minimum-support weighted counterexample, C is the weight of
common neighbors, e is the adjacency indicator and τ is the cost of
meeting all length-three paths. The merged vertex has weight b. -/
theorem short_cost {B a b C e τ : ℝ} (bad : 1/25 < B)
    (lift : B ≤ (1-a)^2/25 + a*(C + e*b) + τ) :
    a*(2-a) < 25*(a*(C + e*b) + τ) := by
  linarith only [bad, lift]

/-- An edge in no four-cycle must have a heavy endpoint. -/
theorem no_square {B a b : ℝ} (pos : 0 < a) (order : a ≤ b)
    (bad : 1/25 < B) (lift : B ≤ (1-a)^2/25 + a*b) :
    2 < a + 25*b ∧ 1/13 < b := by
  have h : 2 < a + 25*b := by
    by_contra! H
    linarith only [bad, lift, mul_le_mul_of_nonneg_left H pos.le]
  exact ⟨h, by linarith only [h, order]⟩

/-- For a single frequency, a = |Z_k|² and b = |Z_2k|. The real part
of the cubic product is bounded by the product of the moduli. -/
theorem harmonic {s a b c t : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (product : c ≤ a*b) :
    0 ≤ s*b^2 - t^2*s^3 ∨ 0 ≤ t*s*a - c := by
  rcases le_total b (t*s) with h | h
  · right
    linarith only [product, mul_le_mul_of_nonneg_left h ha]
  · left
    have hsq := pow_le_pow_left₀ (mul_nonneg ht hs) h 2
    linarith only [mul_le_mul_of_nonneg_left hsq hs]

/-- P e is the unnormalized total weight of cuts missing edge e.
A pair of roots may be chosen with any nonnegative weight. -/
theorem pair_bound {ι : Type*} (E : Finset ι) (c y P : ι → ℝ)
    {M F d θ W B : ℝ}
    (actual : ∑ e ∈ E, c e = M) (full : ∑ e ∈ E, y e = F)
    (cap : ∀ e ∈ E, c e ≤ y e) (saving : ∀ e ∈ E, θ ≤ P e)
    (cost : W*B ≤ ∑ e ∈ E, P e * c e)
    (quartic : (∑ e ∈ E, P e * y e) - W/25 ≤ F - d/2) :
    W*(B-1/25) ≤ F - θ*(F-M) - d/2 := by
  have point (e) (he : e ∈ E) :
      θ*(y e-c e) ≤ P e * y e - P e * c e := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (saving e he) (sub_nonneg.mpr (cap e he))
  have h := sum_le_sum point
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, full, actual] at h
  linarith only [cost, quartic, h]

/-- In a block, b includes the base cost of its projected cycles.
Use this implication when the available degree budget is p. -/
theorem local_budget {b p W l h S A : ℝ}
    (pos : 0 < W) (lo : l ≤ W) (hi : W ≤ h)
    (cost : W*(b-S/25) ≤ A)
    (budget : A ≤ min (l*(p-S/25)) (h*(p-S/25))) : b ≤ p := by
  have h' : W*(b-S/25) ≤ W*(p-S/25) := by
    apply (cost.trans budget).trans
    rcases le_total 0 (p-S/25) with hp | hp
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right lo hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hi hp)
  linarith only [le_of_mul_le_mul_left h' pos]

end MasterThesis.PartitionCuts
