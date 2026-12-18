module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace MasterThesis
open Finset

/-- In the decomposition N = r*s + c, the s multiples of r are excluded. -/
theorem countNonmultiples (N r : ℕ) (hr : 0 < r) :
    #{m ∈ Ioc 0 N | ¬ r ∣ m} = (r - 1) * (N / r) + N % r := by
  have h := card_filter_add_card_filter_not (s := Ioc 0 N) (fun m => r ∣ m)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at h
  rw [Nat.sub_mul, one_mul]
  have hmul := Nat.mul_le_mul_right (N / r) (show 1 ≤ r from hr)
  rw [one_mul] at hmul
  have := Nat.div_add_mod N r
  omega

/-- Lemma 1.11 (p. 6). Count positive integers at most t not divisible by r. -/
theorem lemma_1_11 (t : ℝ) (ht : 0 < t) (r : ℕ) (hr : 0 < r) :
    (1 - 1 / (r : ℝ)) * t - 1 < (#{m ∈ Ioc 0 ⌊t⌋₊ | ¬ r ∣ m} : ℝ) := by
  let s := ⌊t⌋₊ / r
  let c := ⌊t⌋₊ % r
  let q := #{m ∈ Ioc 0 ⌊t⌋₊ | ¬ r ∣ m}
  have hq : q = (r - 1) * s + c := countNonmultiples _ _ hr
  have hsum : q + s = ⌊t⌋₊ := by
    rw [hq, add_right_comm, ← Nat.succ_mul, show (r - 1).succ = r by omega]
    exact Nat.div_add_mod _ _
  have hupper : t < (q : ℝ) + s + 1 := by
    rw [← Nat.cast_add, hsum]
    exact Nat.lt_floor_add_one t
  have hs : s = ⌊t / (r : ℝ)⌋₊ := (Nat.floor_div_natCast t r).symm
  have hle : (s : ℝ) ≤ t / r := by
    rw [hs]
    exact Nat.floor_le (div_nonneg ht.le (Nat.cast_nonneg r))
  calc
    _ = t - t / r - 1 := by ring
    _ ≤ t - s - 1 := by linarith
    _ < (q : ℝ) := by linarith

end MasterThesis
