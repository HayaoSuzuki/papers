module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

public section

namespace MasterThesis
open Nat Finset

/-- Terms after b vanish, so the finite sum represents the full series. -/
theorem legendreTail {p n b k : ℕ} (hp : p.Prime) (hb : n < p ^ (b + 1))
    (hk : b < k) : n / p ^ k = 0 :=
  Nat.div_eq_of_lt (hb.trans_le (Nat.pow_le_pow_right hp.pos hk))

/-- Lemma 1.8 (pp. 3–4). Legendre's formula with any sufficient cutoff b. -/
theorem lemma_1_8 (n p : ℕ) (hn : 1 ≤ n) (hp : p.Prime)
    (b : ℕ) (hb : n < p ^ (b + 1)) :
    (factorial n).factorization p = ∑ k ∈ Icc 1 b, n / p ^ k := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [factorial_one, factorization_one, Finsupp.zero_apply]
    exact (sum_eq_zero fun k hk => legendreTail (b := 0) hp
      (by simpa using hp.one_lt) (mem_Icc.mp hk).1).symm
  | succ n hn ih =>
    obtain ⟨u, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n + 1) (Nat.succ_ne_zero n) p hp.ne_one
    have hu : (n + 1).factorization p = u := by
      have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
      rw [he, factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, Finsupp.add_apply,
          factorization_pow_self hp, factorization_eq_zero_of_not_dvd hm, add_zero]
    have hd (k : ℕ) : p ^ k ∣ n + 1 ↔ k ≤ u := by
      rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n), hu]
    have hub : u ≤ b := by
      by_contra! h
      exact (Nat.not_le_of_lt hb) (Nat.le_of_dvd (Nat.succ_pos n) ((hd _).mpr h))
    -- Exactly the terms with 1 ≤ k ≤ u increase by one.
    have step (k : ℕ) : (n + 1) / p ^ k = n / p ^ k + if k ≤ u then 1 else 0 := by
      simp only [Nat.succ_div, hd]
    have indices : (Icc 1 b).filter (fun k => k ≤ u) = Icc 1 u := by
      ext k
      simp only [mem_filter, mem_Icc]
      omega
    have count : (∑ k ∈ Icc 1 b, if k ≤ u then 1 else 0 : ℕ) = u := by
      rw [← sum_filter, indices]
      simp [Nat.card_Icc]
    rw [factorial_succ, factorization_mul (Nat.succ_ne_zero _) (factorial_ne_zero _),
        Finsupp.add_apply, hu, ih (by omega)]
    simp_rw [step]
    rw [sum_add_distrib, count, add_comm]

end MasterThesis
