module

public import ChapterOne.Section1_3.«1_4».Mixed
public import ChapterOne.Section1_2.«1_5»
public import ChapterOne.Section1_2.«1_11»
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace MasterThesis
open Finset


/-- A power of two times an odd number determines both factors. -/
theorem oddPartUnique {a b i j : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : 2 ^ i * a = 2 ^ j * b) : i = j ∧ a = b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp_all
    | succ j =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2,
          Nat.mul_assoc] at h
      omega
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc] at h
    cases j with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at h
      omega
    | succ j =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc] at h
      have := ih (j := j) (by omega)
      omega

/-- Theorem 1.4, p. 7. A common term of X_l(a) and X_m(b)
forces both labels and the positions within the blocks to agree. -/
theorem blockTermUnique {k l m a b c d : Nat}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c < k) (hd : d < k)
    (h : 2 ^ ((l - 1) * k + c) * a = 2 ^ ((m - 1) * k + d) * b) :
    l = m ∧ a = b ∧ c = d := by
  obtain ⟨he, hab⟩ := oddPartUnique ha hb h
  have hlm : l = m := by
    rcases Nat.lt_trichotomy l m with hlt | heq | hgt
    · have := Nat.mul_le_mul_right k (show (l - 1) + 1 ≤ m - 1 by omega)
      rw [Nat.succ_mul] at this
      omega
    · exact heq
    · have := Nat.mul_le_mul_right k (show (m - 1) + 1 ≤ l - 1 by omega)
      rw [Nat.succ_mul] at this
      omega
  subst m
  exact ⟨rfl, hab, by omega⟩


/-- No positive integer progression of length k with real ratio greater than one.
Reversing a decreasing progression gives an increasing one. -/
def GPFree (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ (u : ℕ → ℕ) (r : ℝ), 1 < r → 0 < u 0 →
    (∀ i, i + 1 < k → (u (i+1) : ℝ) = r * u i) → ∃ i < k, u i ∉ A

noncomputable section
namespace Density
-- d = k-1. The row indexed by m starts with S₃ when m = 0.
def p (m : ℕ) := Nat.nth Nat.Prime (m+1)
def stop (m : ℕ) := if m = 0 then 6 else if m = 1 then 10 else p (m+2)
def modulus (m : ℕ) := if m = 0 then 10 else primorial (p m)

lemma prime (m : ℕ) : (p m).Prime := Nat.prime_nth_prime _
lemma inc : StrictMono p := fun _ _ h =>
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_lt_succ h)
lemma p0 : p 0 = 3 := Nat.nth_prime_one_eq_three
lemma p1 : p 1 = 5 := Nat.nth_prime_two_eq_five
lemma p2 : p 2 = 7 := Nat.nth_prime_three_eq_seven
lemma p3 : p 3 = 11 := Nat.nth_prime_four_eq_eleven
lemma pmin (m : ℕ) : 3 ≤ p m := p0 ▸ inc.monotone (Nat.zero_le m)
lemma stops (m : ℕ) : p (m+1) < stop m ∧ stop m ≤ 2*p m ∧ stop m ≤ p (m+2) := by
  match m with
  | 0 => change p 1 < 6 ∧ 6 ≤ 2*p 0 ∧ 6 ≤ p 2; rw [p0,p1,p2]; decide
  | 1 => change p 2 < 10 ∧ 10 ≤ 2*p 1 ∧ 10 ≤ p 3; rw [p1,p2,p3]; decide
  | m+2 =>
    have h := lemma_1_5 (m+4) (by omega)
    exact ⟨inc (by omega), h.le, le_rfl⟩

def seeds (r l u : ℕ) := (Ioc l u).filter (Nat.Coprime r)
def X (n d l : ℕ) := seeds 2 0 (n / 2^(Exponents.mixed (d+1) l))
-- The lower part of the interval is empty for S₃ and S₄. Otherwise
-- discard only seeds coprime to the shared prime as well.
def excluded (n d m : ℕ) := seeds (modulus m * p (m+1)) (n / (2*p m)^d) (n / stop m ^ d)
def S (n d m : ℕ) :=
  seeds (modulus m) (n / (2*p m)^d) (n / p (m+1)^d) \ excluded n d m
def y (d m a i : ℕ) := p m^(d-i)*p (m+1)^i*a

variable {n d m l a b i j : ℕ}

lemma smem (ha : a ∈ S n d m) :
    n < (2*p m)^d * a ∧ p (m+1)^d * a ≤ n ∧ (modulus m).Coprime a := by
  obtain ⟨h,c⟩ := mem_filter.mp (mem_sdiff.mp ha).1
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have hp := (prime (m+1)).pos
  have hs := hp.trans ((stops m).1.trans_le (stops m).2.1)
  exact ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (pow_pos hs d)).mp lo,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (pow_pos hp d)).mp hi,c⟩

lemma spos (ha : a ∈ S n d m) : 0 < a :=
  Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).1

lemma adjacent (ha : a ∈ S n d m) (hb : a ∈ S n d (m+1)) : False := by
  obtain ⟨h,c⟩ := mem_filter.mp (mem_sdiff.mp ha).1
  have free : (p (m+1)).Coprime a := by
    apply Nat.Coprime.of_dvd_left _ (smem hb).2.2
    simp [modulus, (prime (m+1)).dvd_primorial_iff]
  apply (mem_sdiff.mp ha).2
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h).1, ?_⟩, Nat.coprime_mul_iff_left.mpr ⟨c,free⟩⟩
  have hs := (prime (m+1)).pos.trans (stops m).1
  rw [Nat.le_div_iff_mul_le (pow_pos hs d), mul_comm]
  exact (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (stops m).2.2 d)).trans (smem hb).2.1

lemma val (ha : a ∈ S n d m) (i r : ℕ) :
    (y d m a i).factorization r =
      (if p m = r then d-i else 0) + (if p (m+1) = r then i else 0) + a.factorization r := by
  have u := (prime m).pos
  have v := (prime (m+1)).pos
  unfold y
  rw [Nat.factorization_mul (by positivity) (spos ha).ne',
    Nat.factorization_mul (by positivity) (by positivity),
    (prime m).factorization_pow, (prime (m+1)).factorization_pow]
  simp [Finsupp.single_apply]
  split <;> simp_all

lemma absent (ha : a ∈ S n d m) {r : ℕ} (hr : r.Prime) (h : r ∣ modulus m) :
    a.factorization r = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (hr.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left h (smem ha).2.2))

lemma same (ha : a ∈ S n d m) (hb : b ∈ S n d m) (hi : i ≤ d) (hj : j ≤ d)
    (e : y d m a i = y d m b j) : a = b := by
  have lt := inc (Nat.lt_succ_self m)
  have ij : i = j := by
    by_cases h : m = 0
    · subst m
      have t := congrArg (fun z : ℕ => z.factorization (p 1)) e
      have hd : p 1 ∣ modulus 0 := by rw [p1]; decide
      simpa [val ha, val hb, lt.ne, absent ha (prime 1) hd, absent hb (prime 1) hd] using t
    have hd : p m ∣ modulus m := by simp [modulus,h,(prime m).dvd_primorial_iff]
    have t := congrArg (fun z : ℕ => z.factorization (p m)) e
    simp [val ha, val hb, lt.ne', absent ha (prime m) hd, absent hb (prime m) hd] at t
    omega
  subst j
  have := (prime m).pos
  have := (prime (m+1)).pos
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p m^(d-i)*p (m+1)^i) e

-- S₃ versus S₄ and all other pairs. A collision forces adjacent rows,
-- their shared endpoint, and equal seeds. The exclusion rule prevents this.
lemma different (hd : 0 < d) (h : m < l) (ha : a ∈ S n d m) (hb : b ∈ S n d l)
    (hi : i ≤ d) (hj : j ≤ d) (e : y d m a i = y d l b j) : False := by
  have free (r : ℕ) (hr : r ≤ l) : b.factorization (p r) = 0 := by
    apply absent hb (prime r)
    rw [modulus, ite_eq_right (by omega : l ≠ 0), (prime r).dvd_primorial_iff]
    exact inc.monotone hr
  have hv (r : ℕ) := congrArg (fun z : ℕ => z.factorization (p r)) e
  have t := hv m
  simp [val ha, val hb, inc.injective.eq_iff, free m h.le, h.ne', show l+1 ≠ m by omega] at t
  have u := hv (m+1)
  simp [val ha, val hb, inc.injective.eq_iff, free (m+1) h, h.ne'] at u
  split_ifs at u <;> try omega
  have ei : i = d := by omega
  have ej : j = 0 := by omega
  have el : l = m+1 := by omega
  subst i j l
  simp only [y, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one] at e
  have ab := Nat.eq_of_mul_eq_mul_left (pow_pos (prime (m+1)).pos d) e
  subst b
  exact adjacent ha hb

lemma termBounds {q r : ℕ} (h : q ≤ r) (hi : i ≤ d) (a : ℕ) :
    q^d * a ≤ q^(d-i)*r^i*a ∧ q^(d-i)*r^i*a ≤ r^d*a := by
  constructor
  · apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))
    rw [← pow_add, Nat.sub_add_cancel hi]
  · apply Nat.mul_le_mul_right
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h (d-i)))
    rw [← pow_add, Nat.sub_add_cancel hi]

lemma bounds (ha : a ∈ S n d m) (hi : i ≤ d) :
    n < 2^d * y d m a i ∧ y d m a i ≤ n := by
  obtain ⟨lo,up⟩ := termBounds (inc (Nat.lt_succ_self m)).le hi a
  refine ⟨(smem ha).1.trans_le ?_, up.trans (smem ha).2.1⟩
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ lo

lemma xmem (ha : a ∈ X n d l) :
    0 < a ∧ 2^(Exponents.mixed (d+1) l)*a ≤ n ∧ a % 2 = 1 := by
  obtain ⟨h,c⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have := Nat.prime_two.coprime_iff_not_dvd.mp c
  exact ⟨lo, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp hi, by omega⟩

lemma separateOdd {t : ℕ} (ha : a ∈ X n d l) (ht : t.factorization 2 = 0)
    (hlow : n < 2^d * t) (e : 2^i*a = t) : False := by
  rw [← e] at ht
  have h := (xmem ha).1
  rw [Nat.factorization_mul (by positivity) h.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two] at ht
  rw [show i = 0 by omega, pow_zero, one_mul] at e
  rw [← e] at hlow
  have he : d ≤ Exponents.mixed (d+1) l := by simpa using Exponents.mixed_ge (d+1) l
  exact hlow.not_ge ((Nat.mul_le_mul_right a
    (Nat.pow_le_pow_right (by decide : 0 < 2) he)).trans (xmem ha).2.1)

lemma separate (ha : a ∈ X n d l) (hb : b ∈ S n d m) (hj : j ≤ d)
    (e : 2^i*a = y d m b j) : False := by
  have hd : 2 ∣ modulus m := by
    unfold modulus
    split
    · decide
    · exact Nat.prime_two.dvd_primorial_iff.mpr (by have := pmin m; omega)
  have u := val hb j 2
  rw [absent hb Nat.prime_two hd, ite_eq_right (by have := pmin m; omega : p m ≠ 2),
    ite_eq_right (by have := pmin (m+1); omega : p (m+1) ≠ 2)] at u
  exact separateOdd ha (by simpa using u) (bounds hb hj).1 e

lemma missingRatio {A : Set ℕ} {q r : ℕ} (hf : GPFree A (d+1)) (ha : 0 < a)
    (hq : 0 < q) (hqr : q < r) : ∃ i ≤ d, q^(d-i)*r^i*a ∉ A := by
  simp only [← Nat.lt_succ_iff]
  apply hf (fun i => q^(d-i)*r^i*a) ((r : ℝ) / q)
  · exact (one_lt_div (by positivity)).mpr (by exact_mod_cast hqr)
  · simp only [pow_zero, mul_one]; positivity
  · intro i hi
    push_cast
    rw [show d - i = d - (i+1) + 1 by omega, pow_succ, pow_succ]
    field_simp

-- The gap between the S₄ and S₅ parameter intervals admits the ratio 9/7.
-- The seed may contain 3. Its factors 2, 5 and 7 are the only ones we restrict.
def Z (n d : ℕ) := seeds 70 (n / 11^d) (n / 10^d)
def z (d a i : ℕ) := 7^(d-i)*9^i*a

lemma zmem (ha : a ∈ Z n d) : 0 < a ∧ n < 11^d*a ∧ 10^d*a ≤ n := by
  obtain ⟨lo,up⟩ := mem_Ioc.mp (mem_filter.mp ha).1
  exact ⟨Nat.zero_lt_of_lt lo, by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp lo,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp up⟩

lemma zBounds (ha : a ∈ Z n d) (hi : i ≤ d) :
    n < 2^d * z d a i ∧ z d a i ≤ n := by
  obtain ⟨lo,up⟩ := termBounds (by decide : 7 ≤ 9) hi a
  refine ⟨(zmem ha).2.1.trans_le ?_, up.trans ((Nat.mul_le_mul_right a
    (Nat.pow_le_pow_left (by decide : 9 ≤ 10) d)).trans (zmem ha).2.2)⟩
  apply le_trans (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by decide : 11 ≤ 2*7) d))
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ lo

lemma zVal (ha : a ∈ Z n d) (i r : ℕ) :
    (z d a i).factorization r =
      (if 7 = r then d-i else 0) + (if 3 = r then 2*i else 0) + a.factorization r := by
  unfold z
  rw [show 9 = (3:ℕ)^2 by decide, ← pow_mul,
    Nat.factorization_mul (by positivity) (zmem ha).1.ne',
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_seven.factorization_pow, Nat.prime_three.factorization_pow]
  simp [Finsupp.single_apply]
  split <;> simp_all

lemma zAbsent (ha : a ∈ Z n d) {r : ℕ} (hr : r.Prime) (h : r ∣ 70) :
    a.factorization r = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (hr.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left h (mem_filter.mp ha).2))

lemma zSame (ha : a ∈ Z n d) (hb : b ∈ Z n d) (hi : i ≤ d) (hj : j ≤ d)
    (e : z d a i = z d b j) : a = b := by
  have t := congrArg (fun w : ℕ => w.factorization 7) e
  simp [zVal ha, zVal hb, zAbsent ha Nat.prime_seven (by decide),
    zAbsent hb Nat.prime_seven (by decide)] at t
  have : i = j := by omega
  subst j
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 7^(d-i)*9^i) e

lemma zSeparate (ha : a ∈ X n d l) (hb : b ∈ Z n d) (hj : j ≤ d)
    (e : 2^i*a = z d b j) : False := by
  apply separateOdd ha _ (zBounds hb hj).1 e
  simp [zVal hb, zAbsent hb Nat.prime_two (by decide)]

lemma zDifferent (hd : 0 < d) (ha : a ∈ Z n d) (hb : b ∈ S n d m)
    (hi : i ≤ d) (hj : j ≤ d) (e : z d a i = y d m b j) : False := by
  have hv (r : ℕ) := congrArg (fun w : ℕ => w.factorization r) e
  have h5 : (y d m b j).factorization 5 = 0 := by
    rw [← e]
    simp [zVal ha, zAbsent ha Nat.prime_five (by decide)]
  by_cases hm : m = 0
  · -- Only the first term of S₃ avoids 5, and it is too small.
    subst m
    simp [val hb, p0, p1] at h5
    have : j = 0 := by omega
    subst j
    simp [y, p0] at e
    have up := (smem hb).2.1
    rw [p1] at up
    have lo : 7^d*a ≤ 3^d*b := e ▸ (termBounds (by decide : 7 ≤ 9) hi a).1
    have h : 3^d*n < 3^d*n := calc
      _ < 3^d*(11^d*a) := Nat.mul_lt_mul_of_pos_left (zmem ha).2.1 (by positivity)
      _ ≤ 5^d*(7^d*a) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)
      _ ≤ 5^d*(3^d*b) := Nat.mul_le_mul_left _ lo
      _ = 3^d*(5^d*b) := mul_left_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ up
    exact h.false
  have free (r : ℕ) (hr : r ≤ m) : b.factorization (p r) = 0 := by
    apply absent hb (prime r)
    rw [modulus, ite_eq_right hm, (prime r).dvd_primorial_iff]
    exact inc.monotone hr
  -- All remaining rows avoid 3, so only the first term of Z can occur.
  have h3 := hv (p 0)
  rw [zVal ha, val hb, free 0 (Nat.zero_le _)] at h3
  simp [inc.injective.eq_iff, hm, ← p0, ← p2] at h3
  have : i = 0 := by omega
  subst i
  simp [z] at e
  by_cases h1 : m = 1
  · subst m
    simp [val hb, p1, p2] at h5
    have : j = d := by omega
    subst j
    simp [y, p2] at e
    subst b
    have lo := (smem hb).1
    rw [p1] at lo
    exact lo.not_ge (zmem ha).2.2
  have h7 := hv (p 2)
  rw [zVal ha, val hb, free 2 (by omega), p2, zAbsent ha Nat.prime_seven (by decide)] at h7
  have hn := (inc (show 2 < m+1 by omega)).ne'
  rw [p2] at hn
  simp [hn] at h7
  split_ifs at h7 <;> try omega
  have hm2 : m = 2 := inc.injective (by rwa [p2])
  have : j = 0 := by omega
  subst m j
  simp [y, p2] at e
  subst b
  have up := (smem hb).2.1
  rw [p3] at up
  exact (zmem ha).2.1.not_ge up

def holes (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 n).filter (fun z => z ∉ A)

def omissions (A : Set ℕ) (n a : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (fun i => 2^i*a ≤ n ∧ 2^i*a ∉ A)

variable {A : Set ℕ}

lemma enoughOmissions (hf : GPFree A (d+1)) (hd : 2 ≤ d) (ha : a ∈ X n d l) :
    l < #(omissions A n a) := by
  classical
  have hpos := (xmem ha).1
  apply Exponents.mixed_lower (by omega : 3 ≤ d+1)
  intro u s hs hlast
  obtain ⟨i,hi,miss⟩ := hf (fun j => 2^(u+s*j)*a) ((2:ℝ)^s)
    (one_lt_pow₀ (by norm_num) hs.ne') (by positivity) (by
      intro j _
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
      push_cast
      ring)
  have he : u+s*i ≤ Exponents.mixed (d+1) l :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left s (by omega : i ≤ d+1-1)) u).trans (by omega)
  have up : 2^(u+s*i)*a ≤ n :=
    (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2) he)).trans (xmem ha).2.1
  have small := (u+s*i).lt_two_pow_self.trans_le ((Nat.le_mul_of_pos_right _ hpos).trans up)
  exact ⟨i,hi,mem_filter.mpr ⟨mem_range.mpr small,up,miss⟩⟩

/-- Index the omitted exponents in increasing order for each fixed odd part. -/
def missingIndex (A : Set ℕ) (n a l : ℕ) :=
  if h : l < #(omissions A n a) then
    (omissions A n a).orderEmbOfFin rfl ⟨l,h⟩
  else 0

lemma missingIndex_mem (ha : a ∈ X n d l) (h : l < #(omissions A n a)) :
    2^(missingIndex A n a l)*a ∈ holes A n := by
  classical
  rw [missingIndex, dite_eq_left h]
  obtain ⟨_,up,miss⟩ := mem_filter.mp
    ((omissions A n a).orderEmbOfFin_mem rfl ⟨l,h⟩)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos (by positivity) (xmem ha).1,up⟩,miss⟩

lemma missingIndex_unique (ha : a ∈ X n d l) (hb : b ∈ X n d m)
    (hl : l < #(omissions A n a)) (hm : m < #(omissions A n b))
    (he : 2^(missingIndex A n a l)*a = 2^(missingIndex A n b m)*b) :
    l = m ∧ a = b := by
  obtain ⟨hi,rfl⟩ := oddPartUnique (xmem ha).2.2 (xmem hb).2.2 he
  rw [missingIndex, dite_eq_left hl,
      missingIndex, dite_eq_left hm] at hi
  exact ⟨congrArg Fin.val (((omissions A n a).orderEmbOfFin rfl).injective hi),rfl⟩

-- Each dyadic label uses its own omitted exponent. Each S or Z uses a missing term.
lemma packingCore (hd : 2 ≤ d) (L M : ℕ)
    (hx : ∀ {l a}, a ∈ X n d l → l < #(omissions A n a))
    (hy : ∀ {m a}, a ∈ S n d m → ∃ i ≤ d, y d m a i ∉ A)
    (hzmiss : ∀ {a}, a ∈ Z n d → ∃ i ≤ d, z d a i ∉ A) :
    (∑ l ∈ range L, #(X n d l)) + ((∑ m ∈ range M, #(S n d m)) + #(Z n d)) ≤ #(holes A n) := by
  classical
  let B : Finset ((Σ _ : ℕ, ℕ) ⊕ (Σ _ : ℕ, ℕ) ⊕ ℕ) :=
    ((range L).sigma (X n d)).disjSum (((range M).sigma (S n d)).disjSum (Z n d))
  let seq : ((Σ _ : ℕ, ℕ) ⊕ (Σ _ : ℕ, ℕ) ⊕ ℕ) → ℕ → ℕ :=
    Sum.elim (fun w _ => 2^(missingIndex A n w.2 w.1)*w.2) (Sum.elim (fun w => y d w.1 w.2) (z d))
  have choose (z : ↥B) : ∃ i ≤ d, seq z.val i ∈ holes A n := by
    rcases z with ⟨⟨l,a⟩ | (⟨m,a⟩ | a),hz⟩
    · have ha := (mem_sigma.mp (inl_mem_disjSum.mp hz)).2
      exact ⟨0,Nat.zero_le _,missingIndex_mem ha (hx ha)⟩
    · have ha := (mem_sigma.mp (inl_mem_disjSum.mp (inr_mem_disjSum.mp hz))).2
      obtain ⟨i,hi,miss⟩ := hy ha
      have h := bounds ha hi
      have hy : 0 < y d m a i := Nat.pos_of_ne_zero (by
        intro e
        have := h.1
        rw [e, mul_zero] at this
        omega)
      exact ⟨i, hi, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy,h.2⟩,miss⟩⟩
    · have ha := inr_mem_disjSum.mp (inr_mem_disjSum.mp hz)
      obtain ⟨i,hi,miss⟩ := hzmiss ha
      have hz : 0 < z d a i := mul_pos (by positivity) (zmem ha).1
      exact ⟨i, hi, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,(zBounds ha hi).2⟩,miss⟩⟩
  choose i hi hm using choose
  let f : ↥B → ↥(holes A n) := fun z => ⟨seq z.val (i z),hm z⟩
  suffices Function.Injective f by
    simpa [B,card_sigma] using card_le_card_of_injective this
  intro u v huv
  have he : seq u.val (i u) = seq v.val (i v) := congrArg Subtype.val huv
  have hu := hi u
  have hv := hi v
  apply Subtype.ext
  clear huv
  rcases u with ⟨⟨l,a⟩ | (⟨l,a⟩ | a),ha⟩ <;> rcases v with ⟨⟨m,b⟩ | (⟨m,b⟩ | b),hb⟩ <;>
    simp only [B, inl_mem_disjSum, inr_mem_disjSum, mem_sigma] at ha hb
  · obtain ⟨rfl,rfl⟩ := missingIndex_unique ha.2 hb.2 (hx ha.2) (hx hb.2) he
    rfl
  · exact (separate ha.2 hb.2 hv he).elim
  · exact (zSeparate ha.2 hb hv he).elim
  · exact (separate hb.2 ha.2 hu he.symm).elim
  · rcases lt_trichotomy l m with h|h|h
    · exact (different (by omega) h ha.2 hb.2 hu hv he).elim
    · subst m
      simp [same ha.2 hb.2 hu hv he]
    · exact (different (by omega) h hb.2 ha.2 hv hu he.symm).elim
  · exact (zDifferent (by omega) hb ha.2 hv hu he.symm).elim
  · exact (zSeparate hb.2 ha hu he.symm).elim
  · exact (zDifferent (by omega) ha hb.2 hu hv he).elim
  · simp [zSame ha hb hu hv he]

lemma packing (hf : GPFree A (d+1)) (hd : 2 ≤ d) (n L M : ℕ) :
    (∑ l ∈ range L, #(X n d l)) + ((∑ m ∈ range M, #(S n d m)) + #(Z n d)) ≤ #(holes A n) :=
  packingCore hd L M (fun ha => enoughOmissions hf hd ha)
    (fun {m _} ha => missingRatio hf (spos ha) (prime m).pos (inc (Nat.lt_succ_self m)))
    (fun ha => missingRatio hf (zmem ha).1 (by decide : 0 < 7) (by decide : 7 < 9))

end Density
end
end MasterThesis
