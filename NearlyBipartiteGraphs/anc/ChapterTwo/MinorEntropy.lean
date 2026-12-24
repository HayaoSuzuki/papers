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

/-- A balanced cut after identifying a pair. The minimum excess b over
the packing is at most twice the expected monochromatic triangle mass.
The total triangle mass on the identified pair is a. -/
theorem merged_pair {b t a : ℝ}
    (cut : b ≤ 2*((t-a)/10 + 2*a/5)) :
    5*(b-t/5) ≤ 3*a := by linarith

/-- W is twelve times the total capacity within the indicated label
classes. The bound on each pair and the triangle-free edge bound
hold simultaneously on any k of them. -/
theorem subset_capacity {W k d a s : ℝ}
    (pairs : k*(k-1)/2*(5*d/3) ≤ a)
    (capacity : W/12 + a ≤ s^2/4) :
    W + 10*k*(k-1)*d ≤ 3*s^2 := by
  linarith

/-- Charges forced on all seven, any six and any five label classes. -/
theorem tail_requirements {b t H K W₇ W₆ W₅ : ℝ}
    (one : b ≤ 2*((t-H)/15 + H/5))
    (two : b ≤ 2*((t-K)/10 + K/4))
    (allCap : 2*t ≤ W₇/12) (sixCap : 2*H ≤ W₆/12) (fiveCap : 2*K ≤ W₅/12) :
    24*t ≤ W₇ ∧ 90*(b-t/5) + 6*t ≤ W₆ ∧ 80*(b-t/5) ≤ W₅ := by
  constructor
  · linarith only [allCap]
  constructor
  · linarith only [one, sixCap]
  · linarith only [two, fiveCap]

/-- The two rejection tests for a real tail with mass at most r,
largest entry at most h and charge at least w. -/
theorem tail_tests {w W d D k s r h : ℝ}
    (lower : w ≤ W) (hd : d ≤ D) (hk : 1 ≤ k)
    (hs : 0 ≤ s) (hr : s ≤ r) (hh : 0 ≤ h)
    (cap : W + 10*k*(k-1)*D ≤ 3*s^2) (squares : W ≤ 3*s*h) :
    w + 10*k*(k-1)*d ≤ 3*r^2 ∧ w ≤ 3*r*h := by
  have hk' : 0 ≤ 10*k*(k-1) := by
    have : 0 ≤ k := by linarith
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hk)
  constructor
  · nlinarith only [lower, cap, mul_le_mul_of_nonneg_left hd hk', hs, hr]
  · nlinarith only [lower, squares, mul_le_mul_of_nonneg_right hr hh]

/-- The child corresponding to the interval [v,v+1] still contains the
real tail after dropping an entry of mass x and charge z. -/
theorem tail_step {w r W s x z v : ℝ}
    (mass : x + s ≤ r) (charge : w ≤ z + W)
    (hx : 0 ≤ x) (lo : v ≤ x) (hi : x ≤ v+1) (hz : z ≤ 3*x^2) :
    s ≤ r-v ∧ w - 3*(v+1)^2 ≤ W := by
  constructor
  · linarith only [lo, mass]
  · nlinarith only [charge, hx, hi, hz]

/-- On a nonroot exceptional block, interpolate the bounds with and
without its shared vertex. The largest exceptional block has mass S. -/
theorem shared_vertex {d s u S : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (h : s ≤ S)
    (full : d ≤ 9/4000*s^2) (rest : d ≤ 9/2000*u^2) :
    d ≤ 2/625*S*u := by
  have hS := hs.trans h
  by_cases hd : d ≤ 0
  · exact hd.trans (by positivity)
  have h1 := mul_le_mul full rest (by linarith) (by positivity)
  have h2 : s^2*u^2 ≤ S^2*u^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)
  have h3 : d^2 ≤ (2/625*S*u)^2 := by
    nlinarith only [h1, h2, sq_nonneg (S*u)]
  have h4 : 0 ≤ 2/625*S*u := by positivity
  nlinarith only [h3, h4]

/-- Sum a quadratic bound without counting the parent vertices twice. -/
theorem branch_sum {ι : Type*} (I : Finset ι) (d u : ι → ℝ) {c S : ℝ}
    (hc : 0 ≤ c) (mass : ∑ i ∈ I, u i ≤ 1-S)
    (bounds : ∀ i ∈ I, 0 ≤ u i ∧ d i ≤ c*(u i)^2) :
    ∑ i ∈ I, d i ≤ c*(1-S)^2 := by
  have pos := fun i hi => (bounds i hi).1
  have hs := (sum_nonneg pos).trans mass
  calc
    _ ≤ ∑ i ∈ I, c*(1-S)*u i := by
      apply sum_le_sum
      intro i hi
      apply (bounds i hi).2.trans
      have hi' := (single_le_sum pos hi).trans mass
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hc) (pos i hi)
    _ ≤ _ := by
      rw [← mul_sum, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left mass (by positivity)

/-- The three ranges for the mass of the largest exceptional block.
L bounds the remaining excess in blocks of order at least eight. -/
theorem block_envelope {B P L S : ℝ} (ht : S ≤ 1)
    (small : B ≤ 6/5*P + L + 9/4000*S^2 + 2/625*S*(1-S))
    (middle : B ≤ 6/5*P + L + 9/4000*S^2 + 9/2000*(1-S)^2)
    (large : B ≤ 11/10*P + L + 3/625*S^2 + 3/100*(1-S)^2) :
    B ≤ L + max (6/5*P + 1/625) (11/10*P + 3/625) := by
  rcases le_total S (3/5) with h|h
  · apply le_trans _ (add_le_add_right (le_max_left _ _) L)
    nlinarith only [small, h, sq_nonneg (S-3/5)]
  rcases le_total S (3/4) with h'|h'
  · apply le_trans _ (add_le_add_right (le_max_left _ _) L)
    nlinarith only [middle, h', mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  · apply le_trans _ (add_le_add_right (le_max_right _ _) L)
    nlinarith only [large, ht, mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr ht)]

/-- A triangle-free counterexample requires a positive loss in large blocks. -/
theorem large_block_gap {B P L : ℝ} (bad : 1/25 < B) (density : P ≤ 3197/100000)
    (bound : B ≤ L + max (6/5*P + 1/625) (11/10*P + 3/625)) :
    33/1000000 < L := by
  rcases le_total (6/5*P + 1/625) (11/10*P + 3/625) with h|h
  · rw [max_eq_right h] at bound
    linarith
  · rw [max_eq_left h] at bound
    linarith

end MasterThesis.MinorEntropy
