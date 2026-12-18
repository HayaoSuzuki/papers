module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace MasterThesis
open Finset

private noncomputable def P (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)

private lemma P_succ (n : ℕ) :
    P (n + 1) = P n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) :=
  prod_range_succ _ _

-- Multiply by the square of the even product to recover (2n)!.
private lemma P_factorial (n : ℕ) :
    P n * (2 ^ n * (n.factorial : ℝ)) ^ 2 = (2 * n).factorial := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P_succ, pow_succ, Nat.factorial_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [← ih]
    field_simp
    ring

private lemma P_choose (n : ℕ) :
    P n * 4 ^ n = ((2 * n).choose n : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  have e := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at e
  rw [← P_factorial] at e
  apply mul_right_cancel₀ (show (n.factorial : ℝ) ^ 2 ≠ 0 by
    have := Nat.factorial_pos n
    positivity)
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul] at e
  norm_num at e
  linarith

-- Q r contains the factors with odd denominators 3 through 2r+1.
private noncomputable def Q (r : ℕ) : ℝ :=
  ∏ i ∈ range r, (1 - 1 / (2 * (i : ℝ) + 3) ^ 2)

private lemma Q_succ (r : ℕ) :
    Q (r + 1) = Q r * (1 - 1 / (2 * (r : ℝ) + 3) ^ 2) :=
  prod_range_succ _ _

private lemma Q_identity (r : ℕ) :
    Q r * (4 * ((r : ℝ) + 1) * P (r + 1) ^ 2) = 1 := by
  induction r with
  | zero => norm_num [P, Q]
  | succ r ih =>
    rw [Q_succ, P_succ (r + 1)]
    push_cast
    calc
      _ = Q r * (4 * ((r : ℝ) + 1) * P (r + 1) ^ 2) := by
        field_simp
        ring
      _ = 1 := ih

private lemma Q_bound (r : ℕ) : Q r ≤ 1 ∧ (0 < r → Q r < 1) := by
  induction r with
  | zero => simp [Q]
  | succ r ih =>
    have h : 1 < (2 * (r : ℝ) + 3) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    rw [Q_succ]
    have ha := (one_div_lt_one_div_of_lt zero_lt_one h)
    rw [div_one] at ha
    have strict : Q r * (1 - 1 / (2 * (r : ℝ) + 3) ^ 2) < 1 :=
      (mul_le_of_le_one_left (sub_nonneg.mpr ha.le) ih.1).trans_lt
        (sub_lt_self _ (by positivity))
    exact ⟨strict.le, fun _ => strict⟩

/-- Lemma 1.9 (p. 4). The empty product gives equality for n = 1. -/
theorem lemma_1_9 (n : ℕ) (hn : 1 ≤ n) :
    (4 : ℝ) ^ n / (2 * Real.sqrt n) ≤ ((2 * n).choose n : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs : 1 ≤ (2 * Real.sqrt (↑(r + 1 : ℕ)) * P (r + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    have h := mul_le_of_le_one_left (show 0 ≤ 4 * ((r : ℝ) + 1) * P (r + 1) ^ 2 by positivity)
      (Q_bound r).1
    rw [Q_identity] at h
    linarith
  have hp : 0 ≤ P (r + 1) := prod_nonneg fun _ _ => by positivity
  have h : 1 ≤ 2 * Real.sqrt (↑(r + 1 : ℕ)) * P (r + 1) := by
    nlinarith [show 0 ≤ 2 * Real.sqrt (↑(r + 1 : ℕ)) * P (r + 1) by positivity]
  rw [← P_choose, div_le_iff₀ (by positivity)]
  simp only [Nat.succ_eq_add_one]
  exact le_trans (le_of_eq (by ring : (4 : ℝ) ^ (r + 1) = 1 * 4 ^ (r + 1)))
    ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))

end MasterThesis
