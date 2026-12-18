module

public import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum

public section

namespace MasterThesis
open Finset

/-- The two equal middle terms omit at least the term at index zero. -/
theorem middleChooseStrict (m : ℕ) (hm : 0 < m) :
    (2 * m + 1).choose m < 4 ^ m := by
  have sub : ({0, m, m + 1} : Finset ℕ) ⊆ range (2 * m + 1 + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have h := Finset.sum_le_sum_of_subset sub (f := fun i => (2 * m + 1).choose i)
  have symm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (show m ≤ 2 * m + 1 by omega),
        show 2 * m + 1 - m = m + 1 by omega]
  rw [sum_insert (by simp [Ne.symm hm.ne']), sum_insert (by simp), sum_singleton,
      Nat.choose_zero_right, symm, Nat.sum_range_choose, pow_succ, pow_mul] at h
  change 1 + (_ + _) ≤ 4 ^ m * 2 at h
  omega

/-- Lemma 1.6 (p. 3). The product of the primes up to n is less than 4^n. -/
theorem lemma_1_6 (n : ℕ) (hn : 1 ≤ n) :
    (∏ p ∈ range (n + 1) with p.Prime, p) < 4 ^ n := by
  change primorial n < 4 ^ n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rcases (k + 2).even_or_odd with ⟨m, hm⟩ | ho
      · -- Odd case, k + 3 = 2m + 1.
        have h : k + 3 = m + 1 + m := by omega
        have hi := ih (m + 1) (by omega) (by omega)
        have hc : (m + 1 + m).choose (m + 1) < 4 ^ m := by
          rw [Nat.choose_symm_add, show m + 1 + m = 2 * m + 1 by omega]
          exact middleChooseStrict m (by omega)
        rw [h]
        calc
          _ ≤ primorial (m + 1) * (m + 1 + m).choose (m + 1) :=
            by
              have hd : (∏ p ∈ Ico (m + 1 + 1) (m + 1 + m + 1) with p.Prime, p) ∣
                  (m + 1 + m).choose (m + 1) := by
                refine prod_primes_dvd _ (fun _ hq => (mem_filter.mp hq).2.prime) ?_
                intro p hq
                rw [mem_filter, mem_Ico] at hq
                exact Nat.Prime.dvd_choose_add hq.2 (by omega) (by omega) (by omega)
              rw [primorial_add (m + 1) m]
              exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.choose_pos (by omega)) hd)
          _ < 4 ^ (m + 1) * 4 ^ m :=
            Nat.mul_lt_mul_of_lt_of_le hi hc.le (by simp)
          _ = _ := (pow_add _ _ _).symm
      · -- Even case, k + 3 is composite.
        rw [primorial_succ (by omega) ho]
        exact (ih (k + 2) (by omega) (by omega)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega))

end MasterThesis
