module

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
def X (n d l : ℕ) := seeds 2 0 (n / 2^(l*(d+1)+d))
def S (n d m : ℕ) := seeds (modulus m) (n / stop m ^ d) (n / p (m+1) ^ d)
def x (d l a i : ℕ) := 2^(l*(d+1)+i)*a
def y (d m a i : ℕ) := p m^(d-i)*p (m+1)^i*a

variable {n d m l a b i j : ℕ}

lemma smem (ha : a ∈ S n d m) :
    n < stop m ^ d * a ∧ p (m+1)^d * a ≤ n ∧ (modulus m).Coprime a := by
  obtain ⟨h,c⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have hp := (prime (m+1)).pos
  have hs := hp.trans (stops m).1
  exact ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (pow_pos hs d)).mp lo,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (pow_pos hp d)).mp hi,c⟩

lemma spos (ha : a ∈ S n d m) : 0 < a :=
  Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp ha).1).1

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
-- their shared endpoint, and equal seeds. The trimmed intervals exclude this.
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
  exact (smem ha).1.not_ge ((Nat.mul_le_mul_right a
    (Nat.pow_le_pow_left (stops m).2.2 d)).trans (smem hb).2.1)

lemma bounds (ha : a ∈ S n d m) (hi : i ≤ d) :
    n < 2^d * y d m a i ∧ y d m a i ≤ n := by
  have h := inc (Nat.lt_succ_self m)
  have lo : p m ^ d * a ≤ y d m a i := by
    unfold y
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le i))
    rw [← pow_add, Nat.sub_add_cancel hi]
  have up : y d m a i ≤ p (m+1)^d * a := by
    unfold y
    apply Nat.mul_le_mul_right
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le (d-i)))
    rw [← pow_add, Nat.sub_add_cancel hi]
  refine ⟨(smem ha).1.trans_le ?_, up.trans (smem ha).2.1⟩
  apply le_trans (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (stops m).2.1 d))
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ lo

lemma xmem (ha : a ∈ X n d l) :
    0 < a ∧ 2^(l*(d+1)+d)*a ≤ n ∧ a % 2 = 1 := by
  obtain ⟨h,c⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have := Nat.prime_two.coprime_iff_not_dvd.mp c
  exact ⟨lo, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp hi, by omega⟩

lemma separate (ha : a ∈ X n d l) (hb : b ∈ S n d m) (hj : j ≤ d)
    (e : x d l a i = y d m b j) : False := by
  have hd : 2 ∣ modulus m := by
    unfold modulus
    split
    · decide
    · exact Nat.prime_two.dvd_primorial_iff.mpr (by have := pmin m; omega)
  have u := val hb j 2
  rw [absent hb Nat.prime_two hd, ite_eq_right (by have := pmin m; omega : p m ≠ 2),
    ite_eq_right (by have := pmin (m+1); omega : p (m+1) ≠ 2), ← e] at u
  have h := (xmem ha).1
  unfold x at u e
  rw [Nat.factorization_mul (by positivity) h.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two] at u
  rw [show l*(d+1)+i = 0 by omega, pow_zero, one_mul] at e
  have hlow := (bounds hb hj).1
  rw [← e] at hlow
  exact hlow.not_ge ((Nat.mul_le_mul_right a
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ l*(d+1)+d))).trans (xmem ha).2.1)

lemma missingY {A : Set ℕ} (hf : GPFree A (d+1)) (ha : a ∈ S n d m) :
    ∃ i ≤ d, y d m a i ∉ A := by
  have u := (prime m).pos
  have v := (prime (m+1)).pos
  have w := spos ha
  simp only [← Nat.lt_succ_iff]
  apply hf (y d m a) ((p (m+1) : ℝ) / p m)
  · exact (one_lt_div (by positivity)).mpr (by exact_mod_cast inc (Nat.lt_succ_self m))
  · unfold y; positivity
  · intro i hi
    unfold y
    push_cast
    rw [show d - i = d - (i+1) + 1 by omega, pow_succ, pow_succ]
    field_simp

def holes (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 n).filter (fun z => z ∉ A)

-- Choose one omitted term from each progression. Disjointness makes the choice injective.
lemma packing {A : Set ℕ} (hf : GPFree A (d+1)) (hd : 0 < d) (n L M : ℕ) :
    (∑ l ∈ range L, #(X n d l)) + (∑ m ∈ range M, #(S n d m)) ≤ #(holes A n) := by
  classical
  let B : Finset ((Σ _ : ℕ, ℕ) ⊕ (Σ _ : ℕ, ℕ)) :=
    ((range L).sigma (X n d)).disjSum ((range M).sigma (S n d))
  let seq : ((Σ _ : ℕ, ℕ) ⊕ (Σ _ : ℕ, ℕ)) → ℕ → ℕ :=
    Sum.elim (fun z => x d z.1 z.2) (fun z => y d z.1 z.2)
  have choose (z : ↥B) : ∃ i ≤ d, seq z.val i ∈ holes A n := by
    rcases z with ⟨⟨l,a⟩ | ⟨m,a⟩,hz⟩
    · have ha := (mem_sigma.mp (inl_mem_disjSum.mp hz)).2
      have h := xmem ha
      have hu : 0 < x d l a 0 := mul_pos (by positivity) h.1
      obtain ⟨i, hi, miss⟩ := hf (x d l a) 2 (by norm_num) hu (by
        intro i _
        unfold x
        rw [← Nat.add_assoc, pow_succ]
        push_cast
        ring)
      refine ⟨i,by omega,mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos (by positivity) h.1,?_⟩,miss⟩⟩
      exact (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show l*(d+1)+i ≤ l*(d+1)+d by omega))).trans h.2.1
    · have ha := (mem_sigma.mp (inr_mem_disjSum.mp hz)).2
      obtain ⟨i,hi,miss⟩ := missingY hf ha
      have h := bounds ha hi
      have hy : 0 < y d m a i := Nat.pos_of_ne_zero (by
        intro e
        have := h.1
        rw [e, mul_zero] at this
        omega)
      exact ⟨i, hi, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy,h.2⟩,miss⟩⟩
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
  rcases u with ⟨⟨l,a⟩ | ⟨l,a⟩,ha⟩ <;> rcases v with ⟨⟨m,b⟩ | ⟨m,b⟩,hb⟩ <;>
    simp only [B, inl_mem_disjSum, inr_mem_disjSum, mem_sigma] at ha hb
  · have h := blockTermUnique (l := l+1) (m := m+1) (k := d+1) (by omega) (by omega)
      (xmem ha.2).2.2 (xmem hb.2).2.2 (Nat.lt_succ_of_le hu) (Nat.lt_succ_of_le hv) he
    simp [h.2.1, Nat.succ.inj h.1]
  · exact (separate ha.2 hb.2 hv he).elim
  · exact (separate hb.2 ha.2 hu he.symm).elim
  · rcases lt_trichotomy l m with h|h|h
    · exact (different hd h ha.2 hb.2 hu hv he).elim
    · subst m
      simp [same ha.2 hb.2 hu hv he]
    · exact (different hd h hb.2 ha.2 hv hu he.symm).elim

end Density
end
end MasterThesis
