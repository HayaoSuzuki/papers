module
public import ChapterOne.Smooth.Support
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A transfer from the 7-smooth extremal problem

Let d = k - 1. For each n, restrict the forbidden ratios to those whose
numerator and denominator have no prime factors outside {2,3,5,7}.
The resulting finite maximum is defined below as `maximum d n`.
For a reduced ratio v/u > 1, the integrality of the last term forces
the first term to be divisible by u^d. Hence all progressions have the
form a u^(d-i) v^i used in `Free`. Allowing unreduced representations
does not change the forbidden family.

An integer x > n/2^d coprime to 210 belongs to no such progression
in [1,n]. Indeed, if x is one of its terms, both smooth powers dividing
x must be 1. Then x = a and the last term is v^d a ≥ 2^d x > n.
Thus all these integers can be added to the original set without
creating any progression of a restricted ratio.

For n/22^d < a ≤ n/13^d with gcd(a,2310) = 1, the progression
a 11^(d-i) 13^i lies entirely among these integers. The exponent of
11 recovers i, and the term then determines a. Each such progression
therefore contributes a distinct missing term that can be added back.
Dividing the finite inequality by n gives a saving of
(16/77)(13^(-d) - 22^(-d)), since φ(2310)/2310 = 16/77.

For d = 2 the two inputs to `triples` are external results from
N. McNew, Mathematics of Computation 84 (2015), Section 4, Theorem 4.2
and the estimate for α₇ immediately before Theorem 4.3.
https://www.nathanmcnew.com/GPFsets.pdf#page=10
This specialization does not use the independent certificates in Smooth.Density.
-/

@[expose] public section
noncomputable section
namespace MasterThesis.Seven
open Finset Filter Topology Density

/-- The prime support of 210 is exactly {2,3,5,7}. -/
abbrev Smooth := PrimeSupport.Smooth 210
abbrev Free := PrimeSupport.Free 210
noncomputable abbrev maximum := PrimeSupport.maximum 210
noncomputable abbrev augment := PrimeSupport.augment 210

def pair : PrimeSupport.Outside 210 :=
  ⟨11, 13, by decide, by decide, by decide, by decide, by decide, by decide⟩

abbrev starts := PrimeSupport.starts pair

variable {d n i a u v : ℕ} {A : Set ℕ}

lemma smooth_unit (hu : Smooth u) (hc : Nat.Coprime 210 u) : u = 1 :=
  PrimeSupport.smooth_unit hu hc

lemma isolated (hu : 0 < u) (huv : u < v) (su : Smooth u) (sv : Smooth v)
    (top : v^d*a ≤ n) (hc : Nat.Coprime 210 (u^(d-i)*v^i*a)) :
    2^d*(u^(d-i)*v^i*a) ≤ n :=
  PrimeSupport.isolated hu huv su sv top hc

lemma free_augment (hf : GPFree A (d+1)) (n : ℕ) : Free d (augment A d n) :=
  PrimeSupport.free_augment hf n

lemma limits (ha : a ∈ starts d n) :
    0 < a ∧ n < 22^d*a ∧ 13^d*a ≤ n ∧ Nat.Coprime 2310 a :=
  PrimeSupport.limits (w := pair) ha

lemma distinct {b j : ℕ} (ha : a ∈ starts d n) (hb : b ∈ starts d n)
    (hi : i ≤ d) (hj : j ≤ d)
    (he : 11^(d-i)*13^i*a = 11^(d-j)*13^j*b) : a = b :=
  PrimeSupport.distinct (w := pair) ha hb hi hj he

theorem finite_transfer (hf : GPFree A (d+1)) (n : ℕ) :
    countA A n + #(starts d n) ≤ maximum d n :=
  PrimeSupport.finite_transfer pair hf n

def bonus (d : ℕ) : ℝ := 16/77 * (1/(13:ℝ)^d - 1/(22:ℝ)^d)

lemma starts_limit (d : ℕ) :
    Tendsto (fun n : ℕ => (#(starts d n) : ℝ) / n) atTop (𝓝 (bonus d)) := by
  have ht : Nat.totient 2310 = 480 := by
    rw [show 2310 = 210*11 by decide, Nat.totient_mul (by decide : Nat.Coprime 210 11),
      Nat.totient_prime (by decide : Nat.Prime 11),
      show 210 = 70*3 by decide, Nat.totient_mul (by decide : Nat.Coprime 70 3)]
    decide
  have he : bonus d = mass 2310 d 13 22 := by norm_num [bonus, mass, weight, ht]
  rw [he]
  exact massLimit 2310 d 13 22 (by decide) (by decide) (by decide)

/-- The smooth finite extremal limit is an explicit input. -/
theorem transfer (hf : GPFree A (d+1)) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (maximum d n : ℝ) / n) atTop (𝓝 L)) :
    upperDensity A ≤ L - bonus d := by
  have h := hL.sub (starts_limit d)
  rw [← h.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) h.isBoundedUnder_le
  filter_upwards with n
  rw [le_sub_iff_add_le, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast finite_transfer hf n

/-- Conditional on McNew's smooth extremal estimate (Section 4, just before
Theorem 4.3), not merely his bound on unrestricted triples. -/
theorem triples (hf : GPFree A 3) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (maximum 2 n : ℝ) / n) atTop (𝓝 L))
    (h7 : L < 0.772059) : upperDensity A < 0.771259 := by
  have h := transfer (d := 2) hf hL
  unfold bonus at h
  linarith only [h,h7]

end MasterThesis.Seven
