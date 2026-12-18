module
public import ChapterOne.Simplex.Chains.LiftPairs
import Mathlib.Tactic.NormNum

/-! Check the pairwise exchange inequalities in exact rational arithmetic.
This test is independent of the rounded upper bound. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Across

def rowQ (r : Ratio) (L U j : ℕ) : ℚ :=
  1 / ((L*r.q^j : ℕ) : ℚ) - 1 / ((max (L*r.q^j) (U*r.p^j) : ℕ) : ℚ)

def gainQ (d T : ℕ) (V : Labels) (r : Ratio) : ℚ :=
  ∑ l ∈ V, ∑ j ∈ range T,
    (rowQ r (r.q^d*l.1) (r.p^d*l.2) ((d+1)*j) -
      rowQ r (r.q^d*l.1) (r.p^d*l.2) ((d+1)*j+1))

def keepQ (d : ℕ) (r : Ratio) : ℚ :=
  (((r.p-1)*(r.q-1) : ℕ) : ℚ) / ((r.p*r.q : ℕ) : ℚ) *
    ∑ z : Exponent d, (1 : ℚ) / (part r z : ℚ)

def check (d T : ℕ) (V : Labels) (a b : Ratio) :=
  decide (gainQ d T V b * (1-keepQ d a) ≤ gainQ d T V a * (1-keepQ d b))

lemma checked {d T : ℕ} {V : Labels} {l : List Ratio}
    (h : l.Pairwise fun a b => check d T V a b = true) :
    l.Pairwise (priority (gain d T V) (keep d)) := by
  apply h.imp
  intro a b hab
  have le := of_decide_eq_true hab
  rw [← Rat.cast_le (K := ℝ)] at le
  simpa only [gainQ,keepQ,rowQ,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_one,priority,gain,keep,rawVolume] using le

def rewardQ (d T : ℕ) (V : Labels) : List Ratio → ℚ
  | [] => 0
  | r :: rs => gainQ d T V r + keepQ d r * rewardQ d T V rs

theorem exact_reward (d T : ℕ) (V : Labels) (l : List Ratio) :
    (rewardQ d T V l : ℝ) = reward (gain d T V) (keep d) l := by
  induction l with
  | nil => simp [rewardQ,reward]
  | cons a l ih =>
    rw [rewardQ,reward,Rat.cast_add,Rat.cast_mul,ih]
    simp only [gainQ,keepQ,rowQ,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_one,gain,keep,rawVolume]

set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

theorem priority3 : (List.ofFn bigR).Pairwise (priority (gain 2 2 labels3) (keep 2)) :=
  checked (by decide +kernel)

theorem priority4 : (List.ofFn allR).Pairwise (priority (gain 3 2 labels4) (keep 3)) :=
  checked (by decide +kernel)

theorem priority5 : (List.ofFn allR).Pairwise (priority (gain 4 2 labels5) (keep 4)) :=
  checked (by decide +kernel)

theorem priority6 : (List.ofFn allR).Pairwise (priority (gain 5 2 labels6) (keep 5)) :=
  checked (by decide +kernel)

end MasterThesis.Simplex.Chains.Lift
