module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.FlowRounding
open Finset Real

/-- Deleting one vertex bounds the mean incident cover length. -/
theorem mean_length {a P R x d L B : ℝ}
    (hx : 0 < x) (hu : x ≤ 1) (hr : 0 ≤ R)
    (bad : a*P+R < B)
    (extend : B ≤ a*(P-x*L)+R*(1-x)^2+x*d/2) :
    2*a*L < d := by
  apply lt_of_mul_lt_mul_left _ hx.le
  have h := mul_nonneg hr (mul_nonneg hx.le (show 0 ≤ 2-x by linarith))
  linarith only [h, bad, extend]

theorem ball_expansion {a P R b B V v : ℝ}
    (bad : a*P+R < B)
    (split : B ≤ v+a*(P-V)+R*(1-b)^2) :
    a*V+R*b*(2-b) < v := by linarith

/-- Transpose the incidence relation between vertices and points of the
cover metric. On each interval of a common subdivision it is constant. -/
theorem swap_mass {ι V : Type*} (O : Finset ι) (U : Finset V)
    (μ : ι → ℝ) (x : V → ℝ) (inside : ι → V → ℝ) :
    ∑ o ∈ O, μ o * (∑ v ∈ U, x v * inside o v) =
      ∑ v ∈ U, x v * (∑ o ∈ O, μ o * inside o v) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun o _ => mul_left_comm _ _ _

/-- Bound the two sums over vertices using the packing through each vertex. -/
theorem loads {ι : Type*} (I : Finset ι) (x d h L : ι → ℝ) {P : ℝ}
    (hd : ∀ i ∈ I, 0 < d i) (hl : ∀ i ∈ I, 0 ≤ L i)
    (cap : ∀ i ∈ I, h i ≤ x i * d i / 2)
    (unit : ∑ i ∈ I, x i = 1) (cost : ∑ i ∈ I, x i * L i = 2*P) :
    (∑ i ∈ I, h i / d i) ≤ 1/2 ∧ (∑ i ∈ I, h i / d i * L i) ≤ P := by
  have bound (i) (hi : i ∈ I) : h i / d i ≤ x i / 2 := by
    rw [div_le_iff₀ (hd i hi)]
    linarith only [cap i hi]
  constructor
  · refine (sum_le_sum bound).trans ?_
    simp only [div_eq_mul_inv, ← sum_mul, unit, le_refl]
  · have step (i) (hi : i ∈ I) : h i / d i * L i ≤ x i * L i / 2 := by
      linarith only [mul_le_mul_of_nonneg_right (bound i hi) (hl i hi)]
    refine (sum_le_sum step).trans ?_
    simp only [div_eq_mul_inv, ← sum_mul, cost]
    linarith

/-- The index set consists of pairs (packed cycle, vertex on the cycle).
Here w = λ / d, Y = y d, and k is the mean available arc length. -/
theorem starting_mass {ι : Type*} (I : Finset ι) (w Y k : ι → ℝ)
    {g a P t f : ℝ} (hg : 0 < g) (hp : 0 < P)
    (ht : 0 ≤ t) (hf : 0 ≤ f)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hk : ∀ i ∈ I, max (t-1/a) 0 ≤ k i ∧ k i ≤ t)
    (cap : ∑ i ∈ I, w i ≤ 1/2)
    (mass : ∑ i ∈ I, w i * Y i = g*P)
    (loss : ∑ i ∈ I, w i * Y i * (t-k i) ≤ 2*P)
    (arcs : ∑ i ∈ I, w i * (Y i)^2 * k i ≤ 2*P*f) :
    g^2*P * max (t-min (1/a) (4/g)) 0 ≤ f := by
  have point (i) (hi : i ∈ I) :
      4*g*P * (w i * Y i) - 4*g^2*P^2 * w i ≤ w i * (Y i)^2 := by
    linarith only [mul_nonneg (hw i hi) (sq_nonneg (Y i-2*g*P))]
  have moment : 2*g^2*P^2 ≤ ∑ i ∈ I, w i * (Y i)^2 := by
    have h := sum_le_sum point
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, mass] at h
    linarith only [h,mul_le_mul_of_nonneg_left cap (show 0 ≤ 4*g^2*P^2 by positivity)]
  have localBound : g^2*P * max (t-1/a) 0 ≤ f := by
    have step (i) (hi : i ∈ I) :=
      mul_le_mul_of_nonneg_left (hk i hi).1 (mul_nonneg (hw i hi) (sq_nonneg (Y i)))
    have h := (sum_le_sum step).trans arcs
    rw [← sum_mul] at h
    apply le_of_mul_le_mul_left _ (show 0 < 2*P by positivity)
    linarith only [h,mul_le_mul_of_nonneg_right moment (le_max_right (t-1/a) 0)]
  have globalBound : g^2*P * (t-4/g) ≤ f := by
    have step (i) (hi : i ∈ I) :
        4*g*P * (w i * Y i * k i) - (4*g^2*P^2*t) * w i ≤
          w i * (Y i)^2 * k i := by
      have pos := (le_max_right (t-1/a) 0).trans (hk i hi).1
      linarith only [mul_le_mul_of_nonneg_right (point i hi) pos,
        mul_le_mul_of_nonneg_left (hk i hi).2
          (show 0 ≤ 4*g^2*P^2*w i from mul_nonneg (by positivity) (hw i hi))]
    have h := (sum_le_sum step).trans arcs
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, mass] at loss
    rw [show g^2*P * (t-4/g) = g^2*P*t-4*g*P by field_simp]
    apply le_of_mul_le_mul_left _ (show 0 < 2*P by positivity)
    linarith only [h, mul_le_mul_of_nonneg_left loss (show 0 ≤ 4*g*P by positivity),
      mul_le_mul_of_nonneg_left cap (show 0 ≤ 4*g^2*P^2*t by positivity)]
  rcases le_total (1/a) (4/g) with h|h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    rcases le_total (t-4/g) 0 with h0|h0
    · rwa [max_eq_right h0, mul_zero]
    · rwa [max_eq_left h0]

/-- At the switching radius T the estimate on f propagates up to radius 1. -/
theorem propagation {p a q fT f₁ : ℝ} (ha : 0 < a) (start : p/a ≤ fT)
    (growth : fT * exp q ≤ f₁) (bound : f₁ ≤ 1) : p ≤ a * exp (-q) := by
  have h := (mul_le_mul_of_nonneg_right start (exp_pos q).le).trans (growth.trans bound)
  rw [exp_neg]
  field_simp at h ⊢
  exact h

private theorem exp_two : 7.38 < exp 2 := by
  rw [show (2:ℝ) = (2:ℕ)*1 by norm_num, exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 2)

private theorem exp_half : 1.648 < exp (1/2) := by
  have h : exp (1/2)^2 = exp 1 := by rw [sq, ← exp_add]; norm_num
  nlinarith [exp_one_gt_d9, exp_pos (1/2)]

private theorem exp_five_halves : 11 < exp (5/2) := by
  rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, exp_add]
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul exp_two.le exp_half.le (by norm_num) (exp_pos _).le)

private theorem exp_three : 20.08 < exp 3 := by
  rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3)

private theorem exp_seven_halves : 33 < exp (7/2) := by
  rw [show (7/2:ℝ) = 3 + 1/2 by norm_num, exp_add]
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul exp_three.le exp_half.le (by norm_num) (exp_pos _).le)

/-- The two choices of δ give the bound on every early ball.
The tangent of the exponential is taken at the left endpoint. -/
theorem early_bound {q δ : ℝ}
    (range : (3 ≤ q ∧ δ = 1/2) ∨ (7/2 ≤ q ∧ δ = 2/3)) :
    q+exp 1-2+δ*(exp 1-1) ≤ (1-δ^2)*(exp (q-1)-1) := by
  rcases range with ⟨lo,rfl⟩|⟨lo,rfl⟩
  · have h := mul_le_mul exp_two.le (add_one_le_exp (q-3))
      (by linarith) (exp_pos _).le
    rw [← exp_add, show 2+(q-3) = q-1 by ring] at h
    linarith only [h,lo,exp_one_lt_d9]
  · have h := mul_le_mul exp_five_halves.le (add_one_le_exp (q-7/2))
      (by linarith) (exp_pos _).le
    rw [← exp_add, show 5/2+(q-7/2) = q-1 by ring] at h
    linarith only [h,lo,exp_one_lt_d9]

theorem early_mass {b q δ : ℝ} (hb : b ≤ 1)
    (range : (3 ≤ q ∧ δ = 1/2) ∨ (7/2 ≤ q ∧ δ = 2/3))
    (growth : b*(2-b)*(exp (q-1)-1) ≤ q+exp 1-2+δ*(exp 1-1)) :
    b ≤ 1-δ := by
  have hq : 3 ≤ q := by rcases range with h|h <;> linarith [h.1]
  have e : 0 < exp (q-1)-1 := by linarith [add_one_le_exp (q-1)]
  have h := le_of_mul_le_mul_right (growth.trans (early_bound range)) e
  by_contra! bad
  nlinarith [mul_pos (show 0 < δ-(1-b) by linarith) (show 0 < δ+(1-b) by linarith)]

/-- Substitute the residual term r in the integrated lower bound. -/
theorem contradiction {a g q δ P p r : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hd : 0 < q+exp 1-2+δ*(exp 1-1)) (norm : p = g^2*P)
    (residual : r = a^2 * exp (-q)/(q+exp 1-2+δ*(exp 1-1)))
    (growth : r/g^2*p*exp q/a^2 * ((1+δ)*(exp 1-2)+q+δ) < P) : False := by
  rw [show (1+δ)*(exp 1-2)+q+δ = q+exp 1-2+δ*(exp 1-1) by ring,
    residual, exp_neg, norm] at growth
  field_simp at growth
  linarith


theorem small_packing {p : ℝ} (size : p ≤ 3/20) :
    11/2*p + (11/2)^2*exp (-(7/2))/(7/2+exp 1-2+2/3*(exp 1-1)) < 1 := by
  have hD : 21/4 < 7/2+exp 1-2+2/3*(exp 1-1) := by linarith [exp_one_gt_d9]
  have he : exp (-(7/2)) < 1/33 := by
    rw [exp_neg, one_div]
    exact (inv_lt_inv₀ (exp_pos _) (by norm_num)).mpr exp_seven_halves
  have h : (11/2)^2*exp (-(7/2))/(7/2+exp 1-2+2/3*(exp 1-1)) < 7/40 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith only [h, size]

theorem large_girth {p a : ℝ} (ha : 0 < a) (size : p ≤ 1/a-a/91) :
    a*p+a^2*exp (-3)/(3+exp 1-2+1/2*(exp 1-1)) < 1 := by
  have hD : 91/20 < 3+exp 1-2+1/2*(exp 1-1) := by linarith [exp_one_gt_d9]
  have he : exp (-3) < 1/20 := by
    rw [exp_neg, one_div]
    exact (inv_lt_inv₀ (exp_pos _) (by norm_num)).mpr (by linarith [exp_three])
  have h : a^2*exp (-3)/(3+exp 1-2+1/2*(exp 1-1)) < a^2/91 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith only [mul_lt_mul_of_pos_left he (show 0 < a^2 by positivity),
      mul_lt_mul_of_pos_left hD (show 0 < a^2 by positivity)]
  have h1 := mul_le_mul_of_nonneg_left size ha.le
  rw [mul_sub, mul_one_div, div_self ha.ne'] at h1
  linarith only [h,h1]

theorem thresholds {g p : ℝ} (caseG : (31 ≤ g ∧ p ≤ 1/6) ∨ (201 ≤ g ∧ p ≤ 1/5)) :
    let a := 4*g/(g-4)
    4+4*a/g = a ∧ p ≤ 1/a-a/91 := by
  have hg : 31 ≤ g := by rcases caseG with h|h <;> linarith [h.1]
  have hg0 : 0 < g := by linarith
  have hg4 : 0 < g-4 := by linarith
  dsimp
  constructor
  · field_simp
    ring
  · rcases caseG with ⟨lo,hp⟩|⟨lo,hp⟩
    · apply hp.trans
      field_simp
      nlinarith [sq_nonneg (g-31)]
    · apply hp.trans
      field_simp
      nlinarith [sq_nonneg (g-201)]

/-- The parameter choice for the logarithmic estimate of Theorem 10. -/
theorem log_residual {a p L : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (hl : L = log (1/p)) (slope : a = 11/2+L+log (1+L/4)) :
    11/2 ≤ a ∧ a^2 * exp (-(a-2)) / (a-2+exp 1-2+2/3*(exp 1-1)) < p*(7/40) := by
  have hn : 0 ≤ L := by rw [hl]; exact log_nonneg (by field_simp; linarith)
  have ht : 0 < 1+L/4 := by positivity
  have ha : 11/2 ≤ a := by linarith [log_nonneg (show 1 ≤ 1+L/4 by linarith)]
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 11/2 * (1+L/4) := by linarith [log_le_sub_one_of_pos ht]
  have hD : 21*a/22 ≤ a-2+exp 1-2+2/3*(exp 1-1) := by linarith [exp_one_gt_d9]
  have ex : exp (-(a-2)) = p / (exp (7/2) * (1+L/4)) := by
    rw [exp_neg, show a-2 = L+(7/2+log (1+L/4)) by linarith, exp_add,
      exp_add, show exp L = 1/p by rw [hl, exp_log (by positivity)], exp_log ht]
    field_simp
  refine ⟨ha, ?_⟩
  rw [ex, div_lt_iff₀ (by linarith)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ p*(7/40)))
  have h := mul_lt_mul_of_pos_right exp_seven_halves ht
  have aux : a*40*22 < 7*21*(exp (7/2)*(1+L/4)) := by linarith
  field_simp
  linarith only [aux]

end MasterThesis.FlowRounding
