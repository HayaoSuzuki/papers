module
public import ChapterOne.Section1_3.«1_4».Counting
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
The Lean proof does not certify McNew's computational tables.
-/

@[expose] public section
noncomputable section
namespace MasterThesis.Seven
open Finset Filter Topology Density

/-- Positive rational ratios are represented by numerator and denominator.
For positive inputs this predicate means all prime factors belong to {2,3,5,7}. -/
def Smooth (u : ℕ) := ∀ p : ℕ, p.Prime → p ∣ u → p ∣ 210

/-- The progression has length d+1 and ratio v/u. -/
def Free (d : ℕ) (B : Finset ℕ) :=
  ∀ a u v : ℕ, 0 < a → 0 < u → u < v → Smooth u → Smooth v →
    ∃ i ≤ d, u^(d-i)*v^i*a ∉ B

/-- Finite maximum for the 7-smooth problem. -/
def maximum (d n : ℕ) : ℕ := by
  classical
  exact (((Ioc 0 n).powerset).filter (Free d)).sup card

variable {d n i a u v : ℕ} {A : Set ℕ}

lemma smooth_unit (hu : Smooth u) (hc : Nat.Coprime 210 u) : u = 1 := by
  by_contra h
  have hp := Nat.minFac_prime h
  have hd := Nat.minFac_dvd u
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (hu _ hp hd) hc)) hd

/-- An integer in the top range coprime to 210 cannot occur in a smooth edge. -/
lemma isolated (hu : 0 < u) (huv : u < v) (su : Smooth u) (sv : Smooth v)
    (top : v^d*a ≤ n) (hc : Nat.Coprime 210 (u^(d-i)*v^i*a)) :
    2^d*(u^(d-i)*v^i*a) ≤ n := by
  obtain ⟨hc,_⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨cu,cv⟩ := Nat.coprime_mul_iff_right.mp hc
  have unit {z e : ℕ} (hs : Smooth z) (h : Nat.Coprime 210 (z^e)) : z^e = 1 := by
    by_cases he : e = 0
    · simp [he]
    have hz := smooth_unit hs (Nat.Coprime.of_dvd_right (dvd_pow_self z he) h)
    simp [hz]
  rw [unit su cu, unit sv cv, one_mul, one_mul]
  exact (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega : 2 ≤ v) d)).trans top

def augment (A : Set ℕ) (d n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 n).filter (fun z => z ∈ A ∨ (Nat.Coprime 210 z ∧ n < 2^d*z))

lemma free_augment (hf : GPFree A (d+1)) (n : ℕ) : Free d (augment A d n) := by
  classical
  intro a u v ha hu hv su sv
  by_contra! hall
  have top : v^d*a ≤ n := by
    have h := (mem_Ioc.mp (mem_filter.mp (hall d le_rfl)).1).2
    simpa using h
  obtain ⟨i,hi,miss⟩ := missingRatio hf ha hu hv
  obtain ⟨hc,high⟩ := (mem_filter.mp (hall i hi)).2.resolve_left miss
  exact high.not_ge (isolated hu hv su sv top hc)

def starts (d n : ℕ) := seeds 2310 (n / 22^d) (n / 13^d)

lemma limits (ha : a ∈ starts d n) :
    0 < a ∧ n < 22^d*a ∧ 13^d*a ≤ n ∧ Nat.Coprime 2310 a := by
  obtain ⟨hr,hc⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hr
  exact ⟨(Nat.zero_le _).trans_lt lo,by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp lo,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp hi,hc⟩

lemma distinct {b j : ℕ} (ha : a ∈ starts d n) (hb : b ∈ starts d n)
    (hi : i ≤ d) (hj : j ≤ d)
    (he : 11^(d-i)*13^i*a = 11^(d-j)*13^j*b) : a = b := by
  have val {z : ℕ} (hz : z ∈ starts d n) (t : ℕ) :
      (11^(d-t)*13^t*z).factorization 11 = d-t := by
    have hz0 := (limits hz).1
    have hp : Nat.Prime 11 := by decide
    have hc := Nat.Coprime.of_dvd_left (by decide : 11 ∣ 2310) (limits hz).2.2.2
    rw [Nat.factorization_mul (by positivity) hz0.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self hp, (show Nat.Prime 13 by decide).factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc)]
    simp
  have h := congrArg (fun x : ℕ => x.factorization 11) he
  change (11^(d-i)*13^i*a).factorization 11 = (11^(d-j)*13^j*b).factorization 11 at h
  rw [val ha, val hb] at h
  have : i = j := by omega
  subst j
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 11^(d-i)*13^i) he

theorem finite_transfer (hf : GPFree A (d+1)) (n : ℕ) :
    countA A n + #(starts d n) ≤ maximum d n := by
  classical
  let B := (Ioc 0 n).filter (fun z => z ∈ A)
  have sub : B ⊆ augment A d n := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, Or.inl (mem_filter.mp hz).2⟩
  have maxB : #(augment A d n) ≤ maximum d n := by
    unfold maximum
    exact le_sup (f := card) (mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), free_augment hf n⟩)
  have pick (a : ↥(starts d n)) : ∃ i ≤ d, 11^(d-i)*13^i*a.val ∉ A :=
    missingRatio hf (limits a.property).1 (by decide) (by decide)
  choose f hf' hmiss using pick
  let value := fun a : ↥(starts d n) => 11^(d-f a)*13^(f a)*a.val
  have mem (a : ↥(starts d n)) : value a ∈ augment A d n \ B := by
    obtain ⟨ha,low,high,hc⟩ := limits a.property
    obtain ⟨lo,up⟩ := termBounds (by decide : 11 ≤ 13) (hf' a) a.val
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,up.trans high⟩,
      Or.inr ⟨?_,?_⟩⟩,fun h => hmiss a (mem_filter.mp h).2⟩
    · unfold value; positivity
    · exact (((show Nat.Coprime 210 11 by decide).pow_right _).mul_right
        ((show Nat.Coprime 210 13 by decide).pow_right _)).mul_right
        (Nat.Coprime.of_dvd_left (by decide : 210 ∣ 2310) hc)
    · rw [show 22 = 2*11 by decide, mul_pow, mul_assoc] at low
      exact low.trans_le (Nat.mul_le_mul_left _ lo)
  let g : ↥(starts d n) → ↥(augment A d n \ B) := fun a => ⟨_,mem a⟩
  have inj : Function.Injective g := fun a b e => Subtype.ext
    (distinct a.property b.property (hf' a) (hf' b) (congrArg Subtype.val e))
  have h : #(starts d n) ≤ #(augment A d n \ B) := by
    simpa using Fintype.card_le_of_injective g inj
  rw [card_sdiff_of_subset sub] at h
  change #B + _ ≤ _
  have := card_le_card sub
  omega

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
