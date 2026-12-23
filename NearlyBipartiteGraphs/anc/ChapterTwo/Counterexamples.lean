module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.Counterexamples

private theorem pair_sum {x y m : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : m^2 < x*y) : 2*m + 1 ≤ x+y := by
  by_contra h'
  have upper : x+y ≤ 2*m := by omega
  have h₁ : 0 ≤ 2*m - (x+y) := by omega
  have h₂ : 0 ≤ 2*m + (x+y) := by omega
  nlinarith only [h, sq_nonneg (x-y), mul_nonneg h₁ h₂]

/-- Some link of any five cyclic parts of total size 5m+2 has at most m² edges. -/
theorem five_parts {a b c d e m : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (total : a+b+c+d+e = 5*m+2) :
    a*b ≤ m^2 ∨ b*c ≤ m^2 ∨ c*d ≤ m^2 ∨ d*e ≤ m^2 ∨ e*a ≤ m^2 := by
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  linarith only [total, pair_sum ha hb h₁, pair_sum hb hc h₂,
    pair_sum hc hd h₃, pair_sum hd he h₄, pair_sum he ha h₅]

/-- In the three families of pentagons the coefficients are 1, a-1 and
(a-1)(a-2). The equalities check the link loads and the value of the cut. -/
theorem certificate {a : ℤ} (ha : 1 ≤ a) :
    0 ≤ a-1 ∧ 0 ≤ (a-1)*(a-2) ∧
    1 + (a-1) = a ∧ 1 + 3*(a-1) + (a-1)*(a-2) = a^2 ∧
    5 + 5*(a-1) + (a-1)*(a-2) = a^2+2*a+2 ∧
    a^2+2*a+2 = (a+1)^2+1 ∧
    25*((a+1)^2+1) < (5*(a+1)+2)^2 := by
  have h : 0 ≤ (a-1)*(a-2) := by
    by_cases small : a = 1
    · simp [small]
    · exact mul_nonneg (by omega) (by omega)
  refine ⟨by omega, h, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The two explicit colorings rule out a violation for any weights constant
on each of the three classes. The inequality also allows arbitrary real b. -/
theorem symmetric_bound {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    25 * min (a^2+2*a*b+b*c) (5*a^2) < (5*a+5*b+c)^2 := by
  by_cases h : b < 2*a
  · have pos := mul_pos hc (sub_pos.mpr h)
    nlinarith only [min_le_left (a^2+2*a*b+b*c) (5*a^2), sq_nonneg (5*b-c), pos]
  · have h₁ : 0 < (5*a+5*b+c) - 15*a := by linarith
    have h₂ : 0 < (5*a+5*b+c) + 15*a := by linarith
    nlinarith only [min_le_right (a^2+2*a*b+b*c) (5*a^2),
      mul_pos h₁ h₂, sq_nonneg a]

/-- At order 5m+2 the same cuts give the exact worst-case bound for the
symmetric family, even when the weights of the three classes vary. -/
theorem fixed_order {a b c m : ℤ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (total : 5*a+5*b+c = 5*m+2) :
    min (a^2+2*a*b+b*c) (5*a^2) ≤ m^2+1 := by
  let t := m-a-b
  have ht : 0 ≤ t := by unfold t; omega
  have eq : c = 5*t+2 := by unfold t; omega
  by_cases h : b ≤ 2*a-2
  · refine le_trans (min_le_left _ _) ?_
    rw [eq]
    have id : m^2+1-(a^2+2*a*b+b*(5*t+2)) = (b-1-t)^2+t*(2*a-b-2) := by
      unfold t
      ring
    linarith only [id, sq_nonneg (b-1-t), mul_nonneg ht (show 0 ≤ 2*a-b-2 by omega)]
  · refine le_trans (min_le_right _ _) ?_
    have h₁ : 0 ≤ m-(3*a-1) := by omega
    have h₂ : 0 ≤ m+(3*a-1) := by omega
    nlinarith only [mul_nonneg h₁ h₂,
      mul_nonneg (show 0 ≤ 2*a-1 by omega) (show 0 ≤ a-1 by omega)]

/-- Capacities on even-even, odd-odd and mixed edges are a nonnegative
combination of the three pentagon packings when a ≥ b ≥ 0. -/
theorem alternating_capacity {a b : ℝ} (h : b ≤ a) (hb : 0 ≤ b) :
    0 ≤ b*(a-b) ∧ b^2 + (a-b)^2 + 2*(b*(a-b)) = a^2 ∧
    b^2 + b*(a-b) = a*b := by
  exact ⟨mul_nonneg hb (sub_nonneg.mpr h), by ring, by ring⟩

/-- The two explicit cut costs for part sizes 1+t and 1-t. -/
theorem alternating_costs (t : ℝ) :
    22*((1+t)^2+(1-t)^2) + 8*(1+t)*(1-t) = 52+36*t^2 ∧
    12*((1+t)^2+(1-t)^2) + 30*(1+t)*(1-t) = 54-6*t^2 ∧
    60*((1+t)^2+(1-t)^2) + 80*(1+t)*(1-t) = 5*(40+8*t^2) := by
  constructor
  · ring
  constructor <;> ring

/-- The two bounds hold for the minimum cost. Equality is attainable at
21*t² = 1, with the lower bound checked separately by finite search. -/
theorem alternating_envelope {s B : ℝ} (first : B ≤ 52+36*s)
    (second : B ≤ 54-6*s) :
    56*B ≤ 47*64 ∧ 106*B ≤ 141*(40+8*s) ∧
    (56*B = 47*64 → 21*s = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · intro eq
    linarith

open Finset

/-- Translation cancels the two linear terms of each edge correlation. -/
theorem centered_step {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hz : ∑ i, z i = 0) (σ : Equiv.Perm ι) :
    ∑ i, (1+z i)*(1+z (σ i)) =
      (Fintype.card ι : ℝ) + ∑ i, z i*z (σ i) := by
  have hs : ∑ i, z (σ i) = 0 := (Equiv.sum_comp σ z).trans hz
  simp only [add_mul, mul_add, one_mul, mul_one, sum_add_distrib, hz, hs]
  simp

/-- The finite matrix check supplies the bound on the centered quadratic
form. Here 1+z has mean one, h is five times the vector of expected counts,
and B is the cut cost in these units. -/
theorem variance_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : ι → ℝ) (hz : ∑ i, z i = 0) (σ : κ → Equiv.Perm ι) (h : κ → ℝ)
    {B L R : ℝ} (hL : 0 ≤ L)
    (average : 5*(Fintype.card ι : ℝ)*B ≤
      ∑ d, h d * ∑ i, (1+z i)*(1+z (σ d i)))
    (matrix : ∑ d, h d * ∑ i, z i*z (σ d i) ≤ L * ∑ i, (z i)^2)
    (variance : ∑ i, (z i)^2 ≤ (Fintype.card ι : ℝ)*R)
    (limit : (∑ d, h d) + L*R ≤ (Fintype.card ι : ℝ)^2/5)
    (pos : 0 < (Fintype.card ι : ℝ)) :
    25*B ≤ (Fintype.card ι : ℝ)^2 := by
  simp only [centered_step z hz] at average
  simp only [mul_add, sum_add_distrib, ← sum_mul] at average
  apply le_of_mul_le_mul_left _ pos
  linarith only [average, matrix, mul_le_mul_of_nonneg_left variance hL,
    mul_le_mul_of_nonneg_left limit pos.le]

/-- All exceptional edges are cut. The square comparison controls arbitrary
increases of total mass s above a common baseline a. -/
theorem exceptional_bipartite {a s k D d θ B : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (cost : B ≤ D*a^2+d*a*s) (linear : 25*d-2*k ≤ θ)
    (slack : θ^2 ≤ 4*(k^2-25*D)) :
    25*B ≤ (k*a+s)^2 := by
  linarith only [cost, mul_le_mul_of_nonneg_right linear (mul_nonneg ha hs),
    mul_le_mul_of_nonneg_right slack (sq_nonneg a), sq_nonneg (2*s-θ*a)]

/-- A cheapest adjacent sum on the exceptional pentagon controls the product
of the two increases on the distinguished edge. -/
theorem exceptional_pair {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (small : 5*(x+y) ≤ 2*s) : 25*x*y ≤ s^2 := by
  have nonneg : 0 ≤ 2*s+5*(x+y) := by linarith
  nlinarith only [sq_nonneg (x-y), mul_nonneg (sub_nonneg.mpr small) nonneg]

/-- Combine the uniform, linear and quadratic bounds for a pentagon. -/
theorem exceptional_pentagon {a s k D L P B : ℝ} (ha : 0 ≤ a)
    (cost : B ≤ D*a^2+L*a+P) (base : 25*D ≤ k^2)
    (linear : 25*L ≤ 2*k*s) (pair : 25*P ≤ s^2) :
    25*B ≤ (k*a+s)^2 := by
  linarith only [cost, mul_le_mul_of_nonneg_right base (sq_nonneg a),
    mul_le_mul_of_nonneg_right linear ha, pair]

end MasterThesis.Counterexamples
