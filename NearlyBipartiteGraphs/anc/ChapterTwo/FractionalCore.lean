module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace MasterThesis.FractionalCore
open Finset

/-- If an independent set of mass a is scaled by b/a and its complement by
a/b, the mass is preserved, the crossing capacities stay fixed and every
capacity inside the complement increases. -/
theorem swap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (order : b ≤ a) :
    a*(b/a)+b*(a/b) = a+b ∧ b/a*(a/b) = 1 ∧ 1 ≤ (a/b)^2 := by
  have h : 1 ≤ a/b := (le_div_iff₀ hb).mpr (by simpa)
  have ab := ha.ne'
  have bb := hb.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ ab, mul_div_cancel₀ _ bb, add_comm]
  · rw [div_mul_div_comm, mul_comm b a, div_self (mul_ne_zero ab bb)]
  · nlinarith

/-- The density bound after swapping, multiplied by b², forces a loss
in the original density. H is the edge mass in the complement. -/
theorem density_loss {a b M H : ℝ} (total : a+b = 1) (hb : 0 < b)
    (large : 1/2 ≤ a) (residual : 1/25 ≤ H)
    (swapped : b^2*M + (a^2-b^2)*H ≤ b^2*(3197/20000)) :
    M + 8/25*(a-1/2) ≤ 3197/20000 := by
  have excess : 0 ≤ a-1/2 := by linarith
  have bs : b^2 ≤ 1/4 := by nlinarith
  have id : a^2-b^2 = 2*(a-1/2) := by rw [show b = 1-a by linarith]; ring
  rw [id] at swapped
  apply le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
  linarith only [swapped, mul_le_mul_of_nonneg_left residual excess,
    mul_le_mul_of_nonneg_right bs excess]

/-- The union of the neighborhoods of two adjacent vertices is bipartite.
The first hypothesis on B comes from independently coloring the rest. -/
theorem edge_gap {D i j B : ℝ} (hd : 1/2 ≤ D) (bad : 1/25 < B)
    (cut : 2*B ≤ D*(1-i-j)) : 4/25 ≤ (D-i)+(D-j) := by
  have h : 0 ≤ (D-1/2)*(2*D-4/25) := mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < D by linarith)
  linarith only [h, cut, bad]

/-- Sum over ordered pairs in Z. For an edge w i j = x i * x j,
and for a nonedge w i j = 0. T counts each edge once. -/
theorem deficit_sum {ι : Type*} (Z : Finset ι) (x l : ι → ℝ)
    (w : ι → ι → ℝ) {s L T : ℝ}
    (mass : ∑ i ∈ Z, x i = s) (cost : ∑ i ∈ Z, x i*l i = L)
    (edges : ∑ i ∈ Z, ∑ j ∈ Z, w i j = 2*T)
    (gap : ∀ i ∈ Z, ∀ j ∈ Z, 4/25*w i j ≤ x i*x j*(l i+l j)) :
    4*T ≤ 25*s*L := by
  have point (i) (hi : i ∈ Z) (j) (hj : j ∈ Z) :
      4/25*w i j ≤ x i*l i*x j + x i*(x j*l j) := by
    linarith only [gap i hi j hj]
  have h := sum_le_sum (fun i hi => sum_le_sum (point i hi))
  simp only [sum_add_distrib, ← mul_sum, mass, cost, edges, ← sum_mul] at h
  linarith only [h]

/-- q-fold cost comparison for a random independent set of marginal 1/q
in the core. E is the crossing edge mass and T is internal to Z. -/
theorem coloring {q A E T B : ℝ} (hq : 0 < q)
    (cut : B ≤ (1-2/q)*A + (1/q)*E + T) :
    q*B ≤ (q-2)*(A+E+T) + (3-q)*E + 2*T := by
  have h := mul_le_mul_of_nonneg_left cut hq.le
  rw [mul_add, mul_add, ← mul_assoc q _ A, ← mul_assoc q _ E, mul_sub,
    mul_div_cancel₀ _ hq.ne', mul_div_cancel₀ _ hq.ne'] at h
  linarith only [h]

/-- The tradeoff is 25 (3-q) s ≤ 16-6q. The two slack terms absorb
the edges inside Z and the excess of the maximum degree over 1/2. -/
theorem tradeoff {q s D M E T L B : ℝ}
    (lower : 16/7 ≤ q) (upper : q ≤ 8/3)
    (hd : 1/2 ≤ D) (hl : 0 ≤ L)
    (size : 25*(3-q)*s ≤ 16-6*q)
    (density : M+8/25*(D-1/2) ≤ 3197/20000)
    (deficit : E+2*T = s*D-L) (internal : 4*T ≤ 25*s*L)
    (cut : q*B ≤ (q-2)*M + (3-q)*E + 2*T) :
    B ≤ 1/25 := by
  have hq : 0 < 3-q := by linarith
  have hp : 0 < q-2 := by linarith
  have gain : 25*(q-2)*s ≤ 2*(3-q) := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [mul_le_mul_of_nonneg_right size hp.le, sq_nonneg (2*q-5)]
  have absorb : 2*(q-2)*T ≤ (3-q)*L := by
    linarith only [mul_le_mul_of_nonneg_left internal hp.le,
      mul_le_mul_of_nonneg_right gain hl]
  have excess : 25*(3-q)*s ≤ 8*(q-2) := by linarith only [size, lower]
  apply le_of_mul_le_mul_left _ (show 0 < q by linarith)
  linarith only [cut, mul_le_mul_of_nonneg_left density hp.le,
    congrArg (fun y : ℝ => (3-q)*y) deficit, absorb, size, hp,
    mul_le_mul_of_nonneg_right excess (sub_nonneg.mpr hd)]

/-- A comparison of two vertex weights gives a valid correction on
the edges joining them to any common neighbor of weight k. -/
theorem comparison {a b i j k : ℝ} (h : a*i ≤ b*j) (hk : 0 ≤ k) :
    0 ≤ b*(j*k) - a*(i*k) := by
  rw [← mul_assoc, ← mul_assoc]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h hk)

/-- Each row bounds the uncut load plus a correction z. The correction
need only have nonnegative total cost for the given capacities p. -/
theorem scaled_cover {ι κ : Type*} (E : Finset ι) (C : Finset κ)
    (p : ι → ℝ) (y : κ → ℝ) (u : κ → ι → ℝ) (z : ι → ℝ) {B r s : ℝ}
    (hr : 0 ≤ r)
    (hp : ∀ e ∈ E, 0 ≤ p e) (hy : ∀ c ∈ C, 0 ≤ y c)
    (pos : 0 < ∑ c ∈ C, y c)
    (base : ∀ c ∈ C, B ≤ ∑ e ∈ E, p e * u c e)
    (aux : 0 ≤ ∑ e ∈ E, p e * z e)
    (load : ∀ e ∈ E, r * ((∑ c ∈ C, y c * u c e) + z e) ≤ s * ∑ c ∈ C, y c) :
    r * B ≤ s * ∑ e ∈ E, p e := by
  apply le_of_mul_le_mul_left _ pos
  have bound := sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (base c hc) (hy c hc))
  rw [← sum_mul] at bound
  simp only [mul_sum] at bound
  rw [sum_comm] at bound
  have row (e) (he : e ∈ E) :
      r * ((∑ c ∈ C, y c * (p e * u c e)) + p e * z e) ≤ (s * ∑ c ∈ C, y c) * p e := by
    rw [show (∑ c ∈ C, y c * (p e * u c e)) = p e * ∑ c ∈ C, y c * u c e by
          rw [mul_sum]; exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _),
        ← mul_add, mul_left_comm, mul_comm _ (p e)]
    exact mul_le_mul_of_nonneg_left (load e he) (hp e he)
  have h := sum_le_sum row
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at h
  linarith only [mul_le_mul_of_nonneg_left bound hr, h, mul_nonneg hr aux]

/-- The one-quarter certificate for the smaller targets. -/
theorem cover_cost {ι κ : Type*} (E : Finset ι) (C : Finset κ)
    (p : ι → ℝ) (y : κ → ℝ) (u : κ → ι → ℝ) (z : ι → ℝ) {B : ℝ}
    (hp : ∀ e ∈ E, 0 ≤ p e) (hy : ∀ c ∈ C, 0 ≤ y c)
    (pos : 0 < ∑ c ∈ C, y c)
    (base : ∀ c ∈ C, B ≤ ∑ e ∈ E, p e * u c e)
    (aux : 0 ≤ ∑ e ∈ E, p e * z e)
    (load : ∀ e ∈ E, 4 * ((∑ c ∈ C, y c * u c e) + z e) ≤ ∑ c ∈ C, y c) :
    4 * B ≤ ∑ e ∈ E, p e := by
  simpa using scaled_cover E C p y u z (r := 4) (s := 1) (by positivity)
    hp hy pos base aux (by simpa using load)

/-- The integer load bound at a leaf of a comparison tree. -/
theorem target_cost {M B : ℝ} (density : M ≤ 3197/20000)
    (load : 3197 * B ≤ 800 * M) : B ≤ 1/25 := by
  linarith

section Cubic
variable {ι : Type*}

def cubic (S : Finset ι) (x : ι → ℝ) (T : ι → ι → ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, x i * x j * x k * T i j k

theorem cyclic (S : Finset ι) (x : ι → ℝ) (T : ι → ι → ι → ℝ) :
    cubic S x (fun i j k => T j k i) = cubic S x T := by
  unfold cubic
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- For a symmetric matrix in each slice, the integer checker verifies
these cyclic sums, including the cases with two or three equal indices. -/
theorem cubic_negative (S : Finset ι) (x : ι → ℝ) (T : ι → ι → ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i) (mass : ∑ i ∈ S, x i = 1)
    (bound : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, T i j k + T j k i + T k i j ≤ -1) :
    cubic S x T < 0 := by
  have h := sum_le_sum (s := S) fun i hi =>
    sum_le_sum (s := S) fun j hj =>
    sum_le_sum (s := S) fun k hk =>
    mul_le_mul_of_nonneg_left (bound i hi j hj k hk)
      (mul_nonneg (mul_nonneg (hx i hi) (hx j hj)) (hx k hk))
  have h₁ := cyclic S x T
  have h₂ := cyclic S x (fun i j k => T j k i)
  simp only [mul_add, sum_add_distrib, mul_neg, mul_one, sum_neg_distrib,
    ← mul_sum, mass] at h
  unfold cubic at *
  linarith only [h, h₁, h₂]

end Cubic

end MasterThesis.FractionalCore
