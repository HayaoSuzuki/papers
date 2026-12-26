module

public import ChapterTwo.FivePath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.InducedMatching
open Finset

/-- Two independent samples of a statistic with mean z.
The statistic can have either sign. -/
theorem quadruples {ι : Type*} (s : Finset ι) (p a : ι → ℝ)
    (one : ∑ i ∈ s, p i = 1) (l h : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * ((l+h)*a i - a i*a j - l*h)) =
      ((∑ i ∈ s, p i * a i) - l) * (h - ∑ i ∈ s, p i * a i) := by
  have aux (i j : ι) : p i * p j * ((l+h)*a i - a i*a j - l*h) =
      ((l+h)*(p i * a i))*p j - (p i * a i)*(p j * a j) - (l*h*p i)*p j := by ring
  simp only [aux, sum_sub_distrib, ← mul_sum, one, mul_one, ← sum_mul]
  ring

/-- Given the five roots, the two multipliers are independent of
the final cut probe. The result only uses the mean cost of the cut. -/
theorem local_cut {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p v : ι → ℝ) (q cost : κ → ℝ)
    (one : ∑ i ∈ t, q i = 1)
    (cut : 3999/100000 ≤ ∑ i ∈ t, q i * cost i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t,
      p i * v i * (p j * v j) * (q k * (cost k - 3999/100000)) := by
  simp only [mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, one]
  have aux := mul_nonneg (sq_nonneg (∑ i ∈ s, p i * v i)) (sub_nonneg.mpr cut)
  linarith only [aux]

def quad (w l h z : ℝ) := w / 10^16 * ((z-l)*(h-z))

theorem quad_nonneg {w l h z : ℝ} (hw : 0 ≤ w) (left : l ≤ z)
    (right : z ≤ h) : 0 ≤ quad w l h z :=
  mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right))

/-- The hypotheses are the four strict mean bounds from the integer check. -/
theorem four_cases {z K : ℝ}
    (a : 33000 - 10^12*K + 650*(19012-z) < 0)
    (b : 33000 - 10^12*K + 650*(z-19420) < 0)
    (c : 33000 - 10^12*K + quad 28170030292593820 19012 19200 z < 0)
    (d : 33000 - 10^12*K + quad 35317528653052664 19200 19420 z < 0) :
    33/10^9 < K := by
  rcases le_total z 19012 with h | h
  · linarith only [a, h]
  rcases le_total 19420 z with l | l
  · linarith only [b, l]
  rcases le_total z 19200 with m | m
  · linarith only [c, quad_nonneg (w := 28170030292593820) (by positivity) h m]
  · linarith only [d, quad_nonneg (w := 35317528653052664) (by positivity) m l]

theorem edge_sample {D K : ℝ} (pos : 0 < D) (cap : D ≤ 3197/10000)
    (estimate : 33/10^9 < K) : 1/10^6 < K/D^3 := by
  have upper := pow_le_pow_left₀ pos.le cap 3
  apply (lt_div_iff₀ (by positivity : 0 < D^3)).mpr
  linarith only [estimate, upper]

theorem six_sets {K n : ℝ} (hn : 0 < n) (estimate : 33/10^9 < K) :
    11*n^6/(16*10^9) < K*n^6/48 := by
  linarith only [mul_lt_mul_of_pos_right estimate (by positivity : 0 < n^6)]

/-- Deleting edges of mass h.  The threshold on B' is used with
the certificate on the remaining graph. -/
theorem delete_edges {B B' h : ℝ} (counter : 1/25 < B)
    (extend : B ≤ B' + h) (small : h ≤ 1/10^5) : 3999/100000 < B' := by
  linarith

/-- Enough dilution to preserve both total mass and the density cap. -/
theorem dilute {D h t q : ℝ} (upper : D ≤ 3197/10000)
    (eq : q = max ((1-t)^2) (1-2*h/(3197/10000))) :
    (1-t)^2 ≤ q ∧ D - 2*h ≤ 3197/10000*q := by
  rw [eq]
  refine ⟨le_max_left _ _, ?_⟩
  linarith only [upper, le_max_right ((1-t)^2) (1-2*h/(3197/10000))]

theorem hitting {B B' h t q : ℝ} (counter : 1/25 < B)
    (cost : B' < 3999/100000*q) (extend : B ≤ B' + h/2)
    (incident : h ≤ 463/1000*t) (pos : 0 ≤ t)
    (eq : q = max ((1-t)^2) (1-2*h/(3197/10000))) :
    1/15200 < t := by
  by_contra! small
  rw [eq] at cost
  rcases le_total (1-2*h/(3197/10000)) ((1-t)^2) with a|a
  · rw [max_eq_left a] at cost
    linarith only [counter, cost, extend, incident, small, mul_le_mul_of_nonneg_left small pos]
  · rw [max_eq_right a] at cost
    linarith only [counter, cost, extend, incident, small]

theorem maximal_family {k n : ℝ} (hn : 0 < n) (cover : 1/15200 < 6*k/n) :
    n/91200 < k := by
  linarith only [(lt_div_iff₀ hn).mp cover]

end MasterThesis.InducedMatching
