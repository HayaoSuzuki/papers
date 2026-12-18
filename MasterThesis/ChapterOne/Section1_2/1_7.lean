module

public import Mathlib.Data.Nat.Choose.Factorization

public section

namespace MasterThesis
open Nat

/-- Between consecutive multiples of p, no new factor p enters the factorial. -/
private theorem betweenMultiples {p k t : ℕ} (lo : p * k ≤ t) (hi : t < p * (k + 1)) :
    (factorial t).factorization p = (factorial (p * k)).factorization p := by
  induction t, lo using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have h : ¬ p ∣ t + 1 := Nat.not_dvd_of_lt_of_lt_mul_succ (Nat.succ_le_succ ht) hi
    rw [factorial_succ, factorization_mul (Nat.succ_ne_zero _) (factorial_ne_zero _),
        Finsupp.add_apply, factorization_eq_zero_of_not_dvd h, zero_add]
    exact ih (by omega)

/-- Lemma 1.7 (p. 3). The strict lower bound is written without division. -/
theorem lemma_1_7 (n p : ℕ) (hn : 3 ≤ n) (hp : p.Prime)
    (hl : 2 * n < 3 * p) (hu : p ≤ n) : ¬ p ∣ (2 * n).choose n := by
  have hp2 : 2 < p := by omega
  -- Only p occurs in 1,...,n. The cofactor 1 contributes no further p.
  have hden : (factorial n).factorization p = 1 := by
    rw [betweenMultiples (k := 1) (by omega) (by omega),
        factorization_factorial_mul hp, factorization_factorial_eq_zero_of_lt (by omega)]
  -- Only p and 2p occur in 1,...,2n. Neither 1 nor 2 is divisible by p.
  have hnum : (factorial (2 * n)).factorization p = 2 := by
    rw [betweenMultiples (k := 2) (by omega) (by omega),
        factorization_factorial_mul hp, factorization_factorial_eq_zero_of_lt hp2]
  -- Count p on both sides of choose(2n,n) * n! * n! = (2n)!.
  have hle : n ≤ 2 * n := by omega
  have heq := choose_mul_factorial_mul_factorial hle
  rw [show 2 * n - n = n by omega] at heq
  have hc := (choose_pos hle).ne'
  have hf := factorial_ne_zero n
  rw [← heq, factorization_mul (mul_ne_zero hc hf) hf, factorization_mul hc hf,
      Finsupp.add_apply, Finsupp.add_apply, hden] at hnum
  intro hdvd
  have := hp.factorization_pos_of_dvd hc hdvd
  omega

end MasterThesis
