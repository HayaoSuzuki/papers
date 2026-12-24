module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.TwoSamples
open Finset

/-- The first two inequalities are used on edges with equal labels.
The remaining three compare a vertex with the different-label cost. -/
structure Bounds (a δ s p : ℝ) : Prop where
  low : (1+a)/4 + (2/25)*(s-1/2) ≤ p
  high : 3*s/5-1/10 ≤ p
  left : s ≤ 2/5 → (1+2*a)/6 + (1-a)*s^2/3 + δ ≤ p
  middle : (1+2*a)/6 + (1-a)*s^2/3 ≤ p ∨ 1/2 ≤ s
  right : (1+2*a)/6 + (1-a)*s^2/3 - δ ≤ p

/-- Only t+u-1 of the preferred class can be missed by both endpoints. -/
theorem same {a δ t u p q : ℝ} (ha : a ≤ 3/5)
    (lo : 1 ≤ t+u) (hi : t+u ≤ 2) (hp : Bounds a δ t p) (hq : Bounds a δ u q) :
    1-(1-a)*(t^2+u^2-2*(t+u-1)^2) ≤ p+q := by
  have w : 0 ≤ 1-a := by linarith
  have var := mul_nonneg w (sq_nonneg (t-u))
  have x : 0 ≤ t+u-1 := by linarith
  by_cases h : t+u-1 ≤ 2/3
  · have prod := mul_nonneg w (mul_nonneg x (sub_nonneg.mpr h))
    nlinarith only [var, prod, hp.low, hq.low, x]
  · have prod := mul_nonneg w (mul_nonneg (show 0 ≤ t+u-1-2/3 by linarith)
      (sub_nonneg.mpr hi))
    have extra := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hi)
    nlinarith only [var, prod, extra, hp.high, hq.high]

/-- With labels different the two pairs of samples are independent.
Order the endpoints by their missing proportions. -/
theorem different {a δ t u p q : ℝ} (ha : a ≤ 1) (hd : 0 ≤ δ)
    (small : 48*δ ≤ 1-a) (order : t ≤ u) (hp : Bounds a δ t p) (hq : Bounds a δ u q) :
    a + (1-a)*(1+t^2+u^2-2*t^2*u^2)/3 ≤ p+q := by
  have w := sub_nonneg.mpr ha
  have pos := mul_nonneg w (mul_nonneg (sq_nonneg t) (sq_nonneg u))
  by_cases h : t ≤ 2/5
  · nlinarith only [hp.left h, hq.right, pos]
  rcases hp.middle with pt|pt
  · rcases hq.middle with pu|pu
    · nlinarith only [pt, pu, pos]
    · have tu : 1/5 ≤ t*u := by nlinarith
      have prod := mul_nonneg w (show 0 ≤ (t*u)^2-1/25 by nlinarith)
      nlinarith only [pt, hq.right, prod, small, hd]
  · have tu : 1/4 ≤ t*u := by nlinarith
    have prod := mul_nonneg w (show 0 ≤ (t*u)^2-1/16 by nlinarith)
    nlinarith only [hp.right, hq.right, prod, small]

/-- The savings at an outside vertex after paying for the allowed leakage. -/
theorem saving {a κ t : ℝ} (ha : a ≤ 1) (hk : (1-a)/2 + 6*κ/5 ≤ a)
    (ht : 0 ≤ t) : 0 ≤ t*(a-6*κ/5-2*(1-a)*t*(1-t)) := by
  apply mul_nonneg ht
  nlinarith only [hk, mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (2*t-1))]

/-- d is the degree in the outside graph divided by its mass r.
The square identity defining p uses the upper endpoint R. -/
theorem local_cost {a κ t p r R β d : ℝ} (ha : 0 < a) (hw : a ≤ 1)
    (hk : (1-a)/2 + 6*κ/5 ≤ a) (ht : 0 ≤ t) (hr : 0 < r) (cap : r ≤ R)
    (eq : p^2 = 4*a*(β + t*(a-6*κ/5-2*(1-a)*t*(1-t))/(6*R))) :
    r*(p*d - a*d^2) + (1-a)*(1-t)*t^2/3 - a*t/6 ≤ β*r - κ*t/5 := by
  have hR := hr.trans_le cap
  let g := t*(a-6*κ/5-2*(1-a)*t*(1-t))
  have first : p*d - a*d^2 ≤ β+g/(6*R) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4*a by positivity)
    dsimp [g]
    nlinarith only [eq, sq_nonneg (p-2*a*d)]
  have second : r*(g/(6*R)) ≤ g/6 := by
    field_simp
    rw [mul_comm g R]
    exact mul_le_mul_of_nonneg_right cap (saving hw hk ht)
  have bound := mul_le_mul_of_nonneg_left first hr.le
  rw [mul_add] at bound
  have h := le_trans bound (add_le_add_right second _)
  dsimp [g] at h
  linarith only [h]

/-- Aggregate the local inequalities, with the mass of the core set to one. -/
theorem sum_cost {ι : Type*} (I : Finset ι) (x f t : ι → ℝ) {r κ U β : ℝ}
    (weight : ∀ v ∈ I, 0 ≤ x v) (mass : ∑ v ∈ I, x v = r)
    (missing : ∑ v ∈ I, x v*t v = 3*U)
    (localCost : ∀ v ∈ I, f v ≤ β*r-κ*t v/5) :
    ∑ v ∈ I, x v*f v ≤ β*r^2-3*κ*U/5 := by
  have term (v) (hv : v ∈ I) : x v*f v ≤ (β*r)*x v - (κ/5)*(x v*t v) := by
    linarith only [mul_le_mul_of_nonneg_left (localCost v hv) (weight v hv)]
  have h := sum_le_sum term
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, mass, missing] at h
  linarith only [h]

/-- Costs from other classes drop when both samples miss the vertex. -/
theorem finish {a b r β κ T U Q L B : ℝ}
    (lo : 2/5 ≤ a) (hi : a ≤ 207/500) (other : 0 ≤ Q) (extra : 0 ≤ L)
    (bound : B ≤ b+T+a*r/6+(2/3-a/6)*Q-(1-a)*L/3+β*r^2-3*κ*U/5)
    (margin : b+a*r/6+β*r^2 ≤ (1+r)^2/25-1/50000) :
    B ≤ (1+r)^2/25-1/50000+T+3/5*(Q-8*L/25-κ*U) := by
  linarith only [bound, margin, mul_le_mul_of_nonneg_right lo other,
    mul_le_mul_of_nonneg_right hi extra, extra]

theorem endpoints {r : ℝ} (lo : 1/5 ≤ r) :
    (r ≤ 1/2 → 4046/100000 + (207/500)*r/6 + 6005/100000*r^2 ≤ (1+r)^2/25-1/50000) ∧
    (r ≤ 5/9 → 4057/100000 + (81/200)*r/6 + 6055/100000*r^2 ≤ (1+r)^2/25-1/50000) ∧
    (r ≤ 1/2 → 4158/100000 + (2/5)*r/6 + 6022/100000*r^2 ≤ (1+r)^2/25-1/50000) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hi <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

/-- A fixed choice of recoloring has score h at the present step. Its
scores f i after sampling have mean h. Reoptimizing gives scores g i.
Thus the expected cost net of the gain cannot increase. -/
theorem conditional {ι : Type*} (I : Finset ι) (x c f g : ι → ℝ) {C h : ℝ}
    (weight : ∀ i ∈ I, 0 ≤ x i)
    (cost : ∑ i ∈ I, x i*c i = C) (gain : ∑ i ∈ I, x i*f i = h)
    (improve : ∀ i ∈ I, f i ≤ g i) :
    ∑ i ∈ I, x i*(c i-g i) ≤ C-h := by
  have hfg := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (improve i hi) (weight i hi))
  simp only [mul_sub, sum_sub_distrib, cost, ← gain]
  linarith only [hfg]

end MasterThesis.TwoSamples
