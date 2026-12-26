module

public import ChapterTwo.SideCuts
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.SideGain
open Finset

variable {ι κ : Type*}

/-- Degree polynomial used on the first root. -/
noncomputable def W (d : ℝ) := 170 - 720*d + 800*d^2

theorem weight_nonneg (d : ℝ) : 0 ≤ W d := by
  unfold W
  linarith only [sq_nonneg (20*d-9)]

theorem weight_bound {d : ℝ} (hd : 0 ≤ d) (high : d ≤ 463/1000) :
    W d * d^2 ≤ 5/2 := by
  have a : 0 ≤ 1-2*d := by linarith
  have e : 0 ≤ 1+10*d := by positivity
  unfold W
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (4*d-1)) a) e]

private theorem bound_on_interval {d l h : ℝ}
    (lo : l ≤ d) (hi : d ≤ h) (hl : 1/4 ≤ l) (hh : h ≤ 1/2)
    (gap : 1/6 ≤ (4*l-1)^2 * (1-2*h) * (1+10*l)) :
    W d * d^2 ≤ 25/12 := by
  have a : 0 ≤ 4*l - 1 := by linarith
  have b : 0 ≤ 1 - 2*h := by linarith
  have c : 0 ≤ 1 + 10*l := by linarith
  have u := pow_le_pow_left₀ a (show 4*l-1 ≤ 4*d-1 by linarith) 2
  have v := mul_le_mul u (show 1-2*h ≤ 1-2*d by linarith) b (sq_nonneg _)
  have q := mul_le_mul v (show 1+10*l ≤ 1+10*d by linarith) c
    (mul_nonneg (sq_nonneg _) (show 0 ≤ 1-2*d by linarith))
  unfold W
  linarith only [gap, q]

theorem weight_large {d : ℝ} (low : 37/100 ≤ d) (high : d ≤ 463/1000) :
    W d * d^2 ≤ 25/12 := by
  rcases le_total d (42/100) with a | a
  · exact bound_on_interval low a (by norm_num) (by norm_num) (by norm_num)
  · exact bound_on_interval a high (by norm_num) (by norm_num) (by norm_num)

/-- Both possible signs of the cost at a fractional optimum. -/
theorem slope_bound {d di c b t : ℝ}
    (hd : 0 ≤ d) (high : d ≤ 463/1000) (hi : di ≤ 463/1000)
    (hc : 0 ≤ c) (ci : c ≤ di) (cd : c ≤ d)
    (hb : 1/25 ≤ b) (upper : b ≤ 2/47) (ht : 0 ≤ t) (tot : d+t ≤ 1) :
    W d * d^2 * |di/2-c-2*b*(1-d-t)| ≤ 3/5 := by
  have nonneg := mul_nonneg (weight_nonneg d) (sq_nonneg d)
  have low : 0 ≤ 2*b*(1-d-t) :=
    mul_nonneg (by linarith) (by linarith)
  have up : 2*b*(1-d-t) ≤ (4/47)*(1-d) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  by_cases h : d ≤ 37/100
  · have ha : |di/2-c-2*b*(1-d-t)| ≤ 6/25 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith only [mul_le_mul ha (weight_bound hd high) nonneg (by norm_num)]
  · have ha : |di/2-c-2*b*(1-d-t)| ≤ 5/18 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith only [mul_le_mul ha (weight_large (le_of_not_ge h) high) nonneg (by norm_num)]

/-- The two wrong-side costs pay for a weighted square. -/
theorem pay_square {c d a : ℝ} (hc : 0 ≤ c) (hd : c ≤ d)
    (budget : W d * d^2 * |a| ≤ 3/5) :
    5/3 * d * W d * c * (d-c) * a^2 ≤ c * max a 0 + (d-c) * max (-a) 0 := by
  have pos := weight_nonneg d
  have hh := hc.trans hd
  have sub := sub_nonneg.mpr hd
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
    rw [abs_of_nonneg ha] at budget
    have q := mul_le_mul_of_nonneg_right budget (mul_nonneg hc ha)
    linarith only [q, mul_nonneg (mul_nonneg hh pos) (mul_nonneg (sq_nonneg c) (sq_nonneg a))]
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha)]
    rw [abs_of_nonpos ha] at budget
    have q := mul_le_mul_of_nonneg_right budget (mul_nonneg sub (neg_nonneg.mpr ha))
    linarith only [q, mul_nonneg (mul_nonneg hh pos)
      (mul_nonneg (sq_nonneg (d-c)) (sq_nonneg a))]

theorem three_squares (a y z : ℝ) :
    (a + y + z)^2 ≤ 5/3*a^2 + 5*y^2 + 5*z^2 := by
  linarith only [sq_nonneg (a-3*y), sq_nonneg (a-3*z), sq_nonneg (y-z)]

/-- Use the rational center 33/400 throughout the allowed range for 2b. -/
theorem replace_cost (r d D t : ℝ) {b : ℝ} (hb : 1/25 ≤ b) (upper : b ≤ 2/47) :
    (r - 33/400*(1-d-D))^2 - 6/160000*(1-d-D)^2 ≤
      5/3*(r - 2*b*(1-d-t))^2 + 20*b^2*(D-t)^2 := by
  have e : (2*b-33/400)^2 ≤ 3/400000 := by
    linarith only [mul_nonneg
      (show 0 ≤ 27/10000 - (2*b-33/400) by linarith)
      (show 0 ≤ 27/10000 + (2*b-33/400) by linarith)]
  have q := three_squares (r - 2*b*(1-d-t)) (2*b*(D-t)) ((2*b-33/400)*(1-d-D))
  linarith only [q, mul_le_mul_of_nonneg_right e (sq_nonneg (1-d-D))]

noncomputable def score (d c r D : ℝ) : ℝ :=
  W d * c * (d-c) * ((r - 33/400*(1-d-D))^2 - 6/160000*(1-d-D)^2)

theorem score_bound {d c b : ℝ} (r D t : ℝ)
    (hc : 0 ≤ c) (hd : c ≤ d) (high : d ≤ 463/1000)
    (hb : 1/25 ≤ b) (upper : b ≤ 2/47) :
    score d c r D ≤ 5/3 * W d * c * (d-c) * (r - 2*b*(1-d-t))^2 +
      25/2 * b^2 * (D-t)^2 := by
  have pos := weight_nonneg d
  have q : W d * c * (d-c) ≤ 5/8 := by
    linarith only [weight_bound (hc.trans hd) high,
      mul_nonneg pos (sq_nonneg (d-2*c))]
  unfold score
  have coef := mul_nonneg (mul_nonneg pos hc) (sub_nonneg.mpr hd)
  linarith only [mul_le_mul_of_nonneg_left (replace_cost r d D t hb upper) coef,
    mul_le_mul_of_nonneg_right q (mul_nonneg (sq_nonneg b) (sq_nonneg (D-t)))]

theorem variance_budget {b d : ℝ} (hb : 1/25 ≤ b) (upper : b ≤ 2/47)
    (high : d ≤ 463/1000) : 25/2*b^2 + d/25 ≤ b := by
  have h := mul_le_mul_of_nonneg_right upper (show 0 ≤ b by linarith)
  linarith only [h, hb, high]

/-- Sum over neighbors u of one root, for a single outside vertex. -/
theorem one_outside (U : Finset κ) (p D : κ → ℝ) {d c b : ℝ} (r t : ℝ)
    (hp : ∀ u ∈ U, 0 ≤ p u) (total : ∑ u ∈ U, p u = d)
    (hc : 0 ≤ c) (hd : c ≤ d) (high : d ≤ 463/1000)
    (hb : 1/25 ≤ b) (upper : b ≤ 2/47)
    (budget : W d * d^2 * |r - 2*b*(1-d-t)| ≤ 3/5) :
    ∑ u ∈ U, p u * score d c r (D u) ≤
      c * max (r - 2*b*(1-d-t)) 0 + (d-c) * max (2*b*(1-d-t) - r) 0 +
      25/2 * b^2 * ∑ u ∈ U, p u * (D u - t)^2 := by
  have h := sum_le_sum (s := U) fun u hu =>
    mul_le_mul_of_nonneg_left (score_bound r (D u) t hc hd high hb upper) (hp u hu)
  have e := pay_square hc hd budget
  rw [neg_sub] at e
  simp only [mul_add, sum_add_distrib, ← sum_mul, total] at h
  have q : ∑ u ∈ U, p u * (25/2*b^2*(D u-t)^2) =
      25/2*b^2 * ∑ u ∈ U, p u * (D u-t)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by ring
  linarith only [h, e, q]

/-- The moment with a rational center plus the degree dispersion is
bounded by the exact mean improvement for one fixed neighborhood. -/
theorem averaged_score (I : Finset ι) (U : Finset κ)
    (x c r : ι → ℝ) (p D : κ → ℝ) {d b : ℝ} (t : ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (mass : ∑ i ∈ I, x i ≤ 1)
    (hp : ∀ u ∈ U, 0 ≤ p u) (total : ∑ u ∈ U, p u = d)
    (hc : ∀ i ∈ I, 0 ≤ c i ∧ c i ≤ d) (high : d ≤ 463/1000)
    (hb : 1/25 ≤ b) (upper : b ≤ 2/47)
    (budget : ∀ i ∈ I, W d * d^2 * |r i - 2*b*(1-d-t)| ≤ 3/5) :
    (∑ i ∈ I, x i * ∑ u ∈ U, p u * score d (c i) (r i) (D u)) +
      (∑ u ∈ U, ∑ v ∈ U, p u * p v * (D u - D v)^2) / 50 ≤
    (∑ i ∈ I, x i * (c i * max (r i - 2*b*(1-d-t)) 0 +
                      (d-c i) * max (2*b*(1-d-t) - r i) 0)) +
      b * ∑ u ∈ U, p u * (D u - t)^2 := by
  have w := sum_le_sum (s := I) fun i hi =>
    mul_le_mul_of_nonneg_left
      (one_outside U p D (r i) t hp total (hc i hi).1 (hc i hi).2
        high hb upper (budget i hi)) (hx i hi)
  have nonneg : 0 ≤ ∑ u ∈ U, p u * (D u-t)^2 :=
    sum_nonneg fun u hu => mul_nonneg (hp u hu) (sq_nonneg _)
  have m := mul_le_mul_of_nonneg_right mass
    (mul_nonneg (show 0 ≤ 25/2*b^2 by positivity) nonneg)
  have e := mul_le_mul_of_nonneg_right (variance_budget hb upper high) nonneg
  simp only [mul_add, sum_add_distrib, ← sum_mul] at w ⊢
  linarith only [w, e, m, SideCuts.dispersion U p D d t total]

/-- The finite implication at one root, from degrees and incidences to the
certificate score. The independent set and its complement are U and I.
For each u in U the incidence vector z u is the old opposite side. -/
theorem improve (I : Finset ι) (U : Finset κ)
    (x c D₀ : ι → ℝ) (p D : κ → ℝ) (z : κ → ι → ℝ) {d b : ℝ}
    (hx : ∀ i ∈ I, 0 ≤ x i) (mass : ∑ i ∈ I, x i ≤ 1-d)
    (hp : ∀ u ∈ U, 0 ≤ p u) (total : ∑ u ∈ U, p u = d)
    (hc : ∀ i ∈ I, 0 ≤ c i ∧ c i ≤ d ∧ c i ≤ D₀ i ∧ D₀ i ≤ 463/1000)
    (high : d ≤ 463/1000) (hb : 1/25 ≤ b) (upper : b ≤ 2/47)
    (row : ∀ u ∈ U, ∑ i ∈ I, z u i = D u)
    (col : ∀ i ∈ I, ∑ u ∈ U, p u * z u i = x i * c i) :
    let r := fun i => D₀ i / 2 - c i
    ∃ w, (∀ i ∈ I, 0 ≤ w i ∧ w i ≤ x i) ∧ SideCuts.SingleSplit I x w ∧
      (∑ i ∈ I, x i * ∑ u ∈ U, p u * score d (c i) (r i) (D u)) +
        (∑ u ∈ U, ∑ v ∈ U, p u * p v * (D u - D v)^2) / 50 ≤
        ∑ u ∈ U, p u * (SideCuts.value I r (z u) b (1-d) - SideCuts.value I r w b (1-d)) := by
  intro r
  obtain ⟨w, hw, hs⟩ := SideCuts.threshold_exists I x r (1-d) (by linarith : 0 < b) hx
  let t := ∑ i ∈ I, w i
  have hd : 0 ≤ d := total ▸ sum_nonneg hp
  have ht : 0 ≤ t := sum_nonneg fun i hi => (hw i hi).1
  have le : t ≤ 1-d := (sum_le_sum fun i hi => (hw i hi).2.1).trans mass
  refine ⟨w, fun i hi => ⟨(hw i hi).1, (hw i hi).2.1⟩, hs, ?_⟩
  rw [SideCuts.average_gap I U x r w c p D z b (1-d) d _ rfl hw total row col]
  refine averaged_score I U x c r p D t hx (by linarith) hp total
    (fun i hi => ⟨(hc i hi).1, (hc i hi).2.1⟩) high hb upper ?_
  intro i hi
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc i hi
  exact slope_bound hd high h₄ h₁ h₃ h₂ hb upper ht (by linarith)

end MasterThesis.SideGain
