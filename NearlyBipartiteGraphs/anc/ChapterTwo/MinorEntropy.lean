module
public import ChapterTwo.CycleEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.MinorEntropy
open Finset Real

/-- On a positive incidence, a = y/S is the conditional vertex law.
p is the probability of C, h the total probability of cycles containing
the vertex, m the vertex marginal and Q the weighted degree sum / 2. -/
theorem incidence {m x p h y S d Q P g : ℝ}
    (hm : 0 < m) (hx : 0 < x) (hp : 0 < p) (hh : 0 < h)
    (hy : 0 < y) (hS : 0 < S) (hd : 0 < d) (hQ : 0 < Q)
    (hP : 0 < P) (hg : 0 < g) :
    log (m/x) + log ((p*(y/S)/m)/(p/h)) - log (2*P*h/(x*d)) +
      (2*log (S/g) - log Q + log ((y/S)/(y^2*d/(2*Q)))) =
      -log (g^2*P) := by
  simp (disch := positivity) only [log_div, log_mul, log_pow]
  ring

/-- Gibbs' inequality on the support of the first law. The second
law may have additional mass outside this support. -/
theorem divergence {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    (mass : ∑ i ∈ I, u i = 1) (bound : ∑ i ∈ I, v i ≤ 1)
    (pos : ∀ i ∈ I, 0 < u i ∧ 0 < v i) :
    0 ≤ ∑ i ∈ I, u i * log (u i / v i) := by
  have point (i) (hi : i ∈ I) : u i - v i ≤ u i * log (u i / v i) := by
    obtain ⟨hu,hv⟩ := pos i hi
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hv hu)) hu.le
    rw [log_div hv.ne' hu.ne', mul_sub (u i) (_ / _), mul_div_cancel₀ _ hu.ne',
      mul_one] at h
    rw [log_div hu.ne' hv.ne']
    linarith
  exact le_trans (by rw [sum_sub_distrib, mass]; linarith) (sum_le_sum point)

/-- Average the identity on positive incidences and combine it with
a bound on the relative cost of deleting edges of the signed minor. -/
theorem rounding {ι : Type*} (I : Finset ι) (w t : ι → ℝ)
    {P g B R : ℝ} (hp : 0 < P) (hg : 0 < g) (hr : 0 ≤ R)
    (mass : ∑ i ∈ I, w i = 1)
    (identity : ∀ i ∈ I, t i = -log (g^2*P))
    (cover : B ≤ P*(1+R))
    (budget : log (1+R) ≤ ∑ i ∈ I, w i * t i) :
    B ≤ 1/g^2 := by
  have h : (∑ i ∈ I, w i * t i) = -log (g^2*P) := by
    calc
      _ = ∑ i ∈ I, w i * -log (g^2*P) := sum_congr rfl (fun i hi => by rw [identity i hi])
      _ = _ := by rw [← sum_mul, mass, one_mul]
  rw [h, ← log_inv] at budget
  have r := (log_le_log_iff (by positivity) (by positivity)).mp budget
  rw [← one_div, le_div_iff₀ (by positivity)] at r
  apply cover.trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [r]

/-- A joint law formed by independent sampling conditional on a
separator state of mass t has the prescribed row marginal. Exchanging
the two factors gives the column marginal. -/
theorem conditional {ι : Type*} (I : Finset ι) (q : ι → ℝ)
    {t a : ℝ} (ht : 0 < t) (total : ∑ i ∈ I, q i = t) :
    (∑ i ∈ I, a * q i / t) = a := by
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, total]
  field_simp

/-- Interpolate the two solutions for a nonedge at a two-vertex separator. -/
theorem interpolate {s a b : ℝ} (lo : 1/4 ≤ s) (hi : s ≤ 1/2)
    (ha : 1/4 ≤ a ∧ a ≤ 1/2) (hb : 1/4 ≤ b ∧ b ≤ 1/2) :
    let t := 4*s - 1
    0 ≤ t ∧ t ≤ 1 ∧ (1-t)*(1/4) + t*(1/2) = s ∧
      1/4 ≤ (1-t)*a + t*b ∧ (1-t)*a + t*b ≤ 1/2 := by
  have ht : 0 ≤ 4*s-1 := by linarith
  have hu : 0 ≤ 1-(4*s-1) := by linarith
  refine ⟨ht, by linarith, by ring, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ha.1 hu, mul_le_mul_of_nonneg_left hb.1 ht]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 hu, mul_le_mul_of_nonneg_left hb.2 ht]

/-- Sum the contribution of the surviving edges over tight cycles.
The error on an edge is averaged once for every cycle using it. -/
theorem charge {ι κ : Type*} (C : Finset ι) (E : Finset κ)
    (p : ι → ℝ) (w : κ → ℝ) (u : ι → κ → ℝ) (loss : κ → ℝ) {P : ℝ}
    (sat : ∀ e ∈ E, ∑ c ∈ C, P * p c * u c e = w e) :
    (∑ e ∈ E, w e * loss e) =
      P * ∑ c ∈ C, p c * ∑ e ∈ E, u c e * loss e := by
  calc
    _ = ∑ e ∈ E, (∑ c ∈ C, P * p c * u c e) * loss e :=
      sum_congr rfl (fun e he => by rw [sat e he])
    _ = _ := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]

/-- Let P be the mass of the exceptional blocks, H and K the masses
of projected triangles avoiding respectively one and two marked vertices,
and D the excess over six fifths of the full packing. -/
theorem marked_bounds {P H K D : ℝ}
    (uniform : D ≤ (9/7-6/5)*P)
    (one : D ≤ (17/15-6/5)*(P-H) + (7/5-6/5)*H)
    (two : D ≤ (3/2-6/5)*K) :
    35*D ≤ 3*P ∧ 20*D ≤ 3*H ∧ 10*D ≤ 3*K := by
  constructor
  · linarith only [uniform]
  constructor
  · linarith only [uniform, one]
  · linarith only [two]

/-- A crossing product within a zero-length component consumes at most
one quarter of the square of its mass. -/
theorem collision {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    {M g : ℝ} (load : (g-3)*M ≤ ∑ i ∈ I, a i*b i) :
    4*(g-3)*M ≤ ∑ i ∈ I, (a i+b i)^2 := by
  calc
    _ ≤ 4 * ∑ i ∈ I, a i*b i := by linarith
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun i _ => by nlinarith [sq_nonneg (a i-b i)])

theorem thresholds {B P : ℝ} (bad : 1/25 < B) (density : P ≤ 3197/100000) :
    2863/18750 < 8*35/3*(B-6/5*P) ∧
    818/9375 < 8*20/3*(B-6/5*P) ∧
    409/9375 < 8*10/3*(B-6/5*P) := by
  constructor
  · linarith
  constructor <;> linarith

end MasterThesis.MinorEntropy
