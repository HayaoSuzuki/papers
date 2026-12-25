module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.BalancedCuts
open Finset

/-- The two edge probes have the same center. The single-edge and
independent-pair means are represented by p and p^2. -/
theorem variance {ι : Type*} (I : Finset ι) (x d : ι → ℝ)
    (mass : ∑ i ∈ I, x i = 1) {p : ℝ} (mean : ∑ i ∈ I, x i * (3*d i/2) = p) :
    (∑ i ∈ I, x i * (3*d i/2)^2) - p^2 =
      9/4 * ∑ i ∈ I, x i * (d i - 2*p/3)^2 := by
  have h : 9/4 * ∑ i ∈ I, x i * (d i - 2*p/3)^2 =
      (∑ i ∈ I, x i * (3*d i/2)^2) - (∑ i ∈ I, x i * (3*d i/2))* (2*p) +
      (∑ i ∈ I, x i)*p^2 := by
    rw [mul_sum, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [h, mass, mean]
  ring

/-- Each factor u uses one extra leaf. The two signed leaves give (u*e)^2.
The identity works also for a center of degree zero. -/
theorem star {u : ℝ} (hu : 0 ≤ u) (e : ℝ) :
    (8-24*u+32*u^2-16*u^3)*(u*e)^2 ≤ u*e^2 := by
  have h := mul_nonneg (mul_nonneg hu (sq_nonneg e)) (pow_nonneg (sq_nonneg (1-2*u)) 2)
  linarith only [h]

theorem tail_bound {e : ℝ} (he : 0 ≤ e) (top : e ≤ 1) :
    e^2 ≤ 3/5*e + max 0 (e-3/5) := by
  by_cases h : e ≤ 3/5
  · nlinarith only [mul_nonneg he (sub_nonneg.mpr h), le_max_left (0:ℝ) (e-3/5)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr (le_of_not_ge h)),
    le_max_right (0:ℝ) (e-3/5)]

/-- Weighted star estimate, assuming the signed and unsigned leaf means. -/
theorem star_sum {ι : Type*} (I : Finset ι) (x d e : ι → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hd : ∀ i ∈ I, 0 ≤ d i)
    (he : ∀ i ∈ I, 0 ≤ e i ∧ e i ≤ 1) :
    (∑ i ∈ I, x i * ((8-24*(3*d i/2)+32*(3*d i/2)^2-16*(3*d i/2)^3) *
       ((3*d i/2)*e i)^2)) ≤
    3/2 * (3/5*(∑ i ∈ I, x i*d i*e i) +
      ∑ i ∈ I, x i*d i*max 0 (e i-3/5)) := by
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum (fun i hi => ?_)
  have hu : 0 ≤ 3*d i/2 := by linarith only [hd i hi]
  have h := (star hu (e i)).trans
    (mul_le_mul_of_nonneg_left (tail_bound (he i hi).1 (he i hi).2) hu)
  apply (mul_le_mul_of_nonneg_left h (hx i hi)).trans
  exact le_of_eq (by ring)

/-- If the three class extensions all cost at least b, their mean
controls the linear term of the star bound. -/
theorem star_slack {p b D L T delta : ℝ} (density : p = 3*D/2)
    (cuts : b ≤ (D-delta)/6) (tail : T ≤ 1/1000)
    (estimate : L ≤ 3/2 * (3/5*delta + T)) :
    0 ≤ 3/5*(p-9*b)+3/2000-L := by
  linarith only [density, cuts, tail, estimate]

/-- The square (w - 3/10)^2 gives a quadratic lower bound for w when
the contribution to J is positive. All four conclusions use one center. -/
theorem joint_local {u w : ℝ} (hw : 0 ≤ w) (h : 1 < (-7+46*u-49*u^2)*w) :
    2/3 < u+w ∧ u-w < 27/100 ∧ u/2 < w ∧ 1/4 < w := by
  have lower : 3/5 - 9/100*(-7+46*u-49*u^2) < w := by
    by_contra! bad
    linarith only [sq_nonneg (w-3/10), h, mul_le_mul_of_nonneg_left bad hw]
  exact ⟨by linarith only [lower, sq_nonneg (441*u-157)],
         by linarith only [lower, sq_nonneg (441*u-257)],
         by linarith only [lower, sq_nonneg (441*u-232)],
         by linarith only [lower, sq_nonneg (49*u-23)]⟩

/-- The gap is half the difference of two fractions in [0,1]. -/
theorem joint_point (u : ℝ) {w : ℝ} (hw : 0 ≤ w) (top : w ≤ 1/2) :
    (-7+46*u-49*u^2)*w^2 - w ≤
      9/20 * (if 2/3 < u+w ∧ u-w < 27/100 ∧ u/2 < w ∧ 1/4 < w then 1 else 0) := by
  split
  · have hg : -7+46*u-49*u^2 ≤ 19/5 := by linarith only [sq_nonneg (49*u-23)]
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg w),
      mul_le_mul_of_nonneg_right top hw, top]
  next outside =>
    have h := le_of_not_gt (fun bad => outside (joint_local hw bad))
    linarith only [mul_le_mul_of_nonneg_right h hw]

/-- Weighted comparison of J with the mass satisfying the local conditions. -/
theorem joint_sum {ι : Type*} (I : Finset ι) (x u w : ι → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1/2) :
    (∑ i ∈ I, x i * ((-7+46*u i-49*(u i)^2)*(w i)^2)) - (∑ i ∈ I, x i*w i) ≤
    9/20 * ∑ i ∈ I, x i * (if 2/3 < u i+w i ∧ u i-w i < 27/100 ∧
        u i/2 < w i ∧ 1/4 < w i then 1 else 0) := by
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum (fun i hi => ?_)
  rw [← mul_sub, mul_left_comm (9/20 : ℝ)]
  exact mul_le_mul_of_nonneg_left (joint_point (u i) (hw i hi).1 (hw i hi).2) (hx i hi)

/-- The class extensions bound the first moment W. The certificate gives
the strict lower bound on the signed star sum S. -/
theorem joint_obstruction {p S W mass : ℝ}
    (classes : W ≤ p-9*(1/25)) (roots : p-9*(3999/100000)+1/500 < S)
    (estimate : S-W ≤ 9/20*mass) :
    209/100000 < S-W ∧ 209/45000 < mass := by
  constructor <;> linarith only [classes, roots, estimate]

/-- Three unordered class pairs, with conditional draws of mass 3x. -/
theorem edge_scale (a b c : ℝ) :
    (9*a + 9*b + 9*c)/9 = a+b+c := by ring

/-- The extra vertices on the two sides of a square are sampled independently,
even if they are drawn from the same class. -/
theorem extension_square {ι : Type*} (I : Finset ι) (w f : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, w i * w j * (f i * f j)) = (∑ i ∈ I, w i * f i)^2 := by
  rw [sq, sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl (fun j _ => by ring)

/-- Fixing a dummy draw and summing it out does not affect a marginal. -/
theorem marginal {ι : Type*} (I : Finset ι) (w : ι → ℝ) (h : ∑ i ∈ I, w i = 1)
    (f : ℝ) : ∑ i ∈ I, w i * f = f := by
  rw [← sum_mul, h, one_mul]

/-- A bound on the average coefficient suffices for an orbit of equally
likely outcomes. This also covers orbits with zero probability. -/
theorem orbit {ι : Type*} (I : Finset ι) (c : ι → ℝ) {p b : ℝ}
    (hp : 0 ≤ p) (avg : ∑ i ∈ I, c i ≤ I.card * b) :
    ∑ i ∈ I, p * c i ≤ (I.card * p) * b := by
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left avg hp]

/-- The masses sum to one within each shape, separately. -/
theorem negative {ι κ : Type*} (I : Finset ι) (J : ι → Finset κ)
    (score mass : ι → κ → ℝ) (b : ι → ℝ)
    (total : ∀ i ∈ I, ∑ j ∈ J i, mass i j = 1)
    (upper : ∀ i ∈ I, ∀ j ∈ J i, score i j ≤ mass i j * b i)
    (check : ∑ i ∈ I, b i < 0) :
    (∑ i ∈ I, ∑ j ∈ J i, score i j) < 0 := by
  refine lt_of_le_of_lt (sum_le_sum ?_) check
  intro i hi
  exact (sum_le_sum (upper i hi)).trans_eq (marginal _ _ (total i hi) _)

/-- The indices of the cuts include the sampled roots and the class permutation.
The weights include the event indicator and may vanish. The last premise
is the sign of the total score obtained from the orbit calculation. -/
theorem extract {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w cost : ι → ℝ) (q f : κ → ℝ) {a b p l h variance cap target : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hq : ∀ j ∈ J, 0 ≤ q j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (lo : l ≤ p) (hi : p ≤ h)
    (allowed : b = 0 ∨ variance ≤ cap)
    (check : (∑ i ∈ I, w i * (cost i - target)) + (∑ j ∈ J, q j * (f j)^2)
      + a * ((p-l)*(h-p)) + b * (cap-variance) < 0) :
    ∃ i ∈ I, 0 < w i ∧ cost i < target := by
  by_contra hn
  have cuts : 0 ≤ ∑ i ∈ I, w i * (cost i - target) := by
    refine sum_nonneg (fun i hi' => ?_)
    rcases (hw i hi').eq_or_lt with z | pos
    · rw [← z, zero_mul]
    exact mul_nonneg pos.le (sub_nonneg.mpr (le_of_not_gt
      (fun bad => hn ⟨i, hi', pos, bad⟩)))
  have squares := sum_nonneg (fun j hj => mul_nonneg (hq j hj) (sq_nonneg (f j)))
  have interval := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
  have residual : 0 ≤ b * (cap-variance) := by
    rcases allowed with hz | hs
    · rw [hz, zero_mul]
    exact mul_nonneg hb (sub_nonneg.mpr hs)
  exact check.not_ge (add_nonneg (add_nonneg (add_nonneg cuts squares) interval) residual)

end MasterThesis.BalancedCuts
