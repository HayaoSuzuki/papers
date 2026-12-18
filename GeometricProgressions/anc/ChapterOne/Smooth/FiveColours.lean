module
public import ChapterOne.Simplex.OnePrime
public import ChapterOne.Section1_3.«1_4».Gaps
public import ChapterOne.Section1_3.«1_4»
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The five-colour threshold contributes an explicit extra saving for k = 6t+10. -/
@[expose] public section
namespace MasterThesis
open Exponents Density Simplex

theorem fifth_threshold {p k : ℕ} (hp : p.Prime) (t : ℕ) (h : k = 6*t+10) :
    W (PrimeSet.tau p k) 4 = p^(5*k-10) := by
  rw [PrimeSet.W_prime hp (by omega)]
  subst k
  have e := five_colours t
  congr 1
  omega

theorem five_colour_gain {k : ℕ} (t : ℕ) (h : k = 6*t+10) :
    coverGain k + 510 / (2 : ℝ)^(5*k) ≤
      (∑' i, mixedDyadic k i) - 1 / ((2 : ℝ)^k - 1) := by
  have hk : 3 ≤ k := by omega
  have hm : k.minFac = 2 := (Nat.minFac_eq_two_iff k).mpr (by omega)
  have hc : cutoff k 4 + 1 = 5*k-1 := by
    simp [cutoff, hm]
    omega
  have he : mixed k 4 + 1 = 5*k-9 := by rw [h]; exact five_colours t
  have hs : saving k 4 = 510 / (2 : ℝ)^(5*k) := by
    rw [savingEq hk, he, hc]
    generalize hx : 5*k-9 = m
    rw [show 5*k-1 = m+8 by omega, show 5*k = m+9 by omega, pow_add, pow_add]
    field_simp
    ring
  have hb := (savingSummable hk).sum_le_tsum {4} (fun i _ => saving_nonneg hk i)
  have ht := shiftedSum (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ht
  rw [Finset.sum_singleton, hs] at hb
  unfold saving at hb
  rw [(mixedSummable hk).tsum_sub ht.summable, ht.tsum_eq] at hb
  linarith only [hb]

end MasterThesis
