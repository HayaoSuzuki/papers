module
public import ChapterOne.Simplex.Chains.Extended
public import ChapterOne.Simplex.Chains.FullReward
import Mathlib.Tactic.NormNum

/-! Exact rational comparisons for the internal thresholds and external pairs. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift.Extended
open Repeat

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem alpha3 : alpha 3 < 0.767829666 := by
  have cert : (337596364161013/437500000000000 : ℚ) -
      8/35 * rewardQ 2 2 labels3 (List.ofFn bigR) < 767829666/10^9 := by decide +kernel
  have h := (Rat.cast_lt (K := ℝ)).mpr cert
  refine (triple).trans_lt ?_
  rw [← sub_sub]
  norm_num [Rat.cast_sub,Rat.cast_mul,Rat.cast_div] at h ⊢
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem alpha4 : alpha 4 < 0.916415177 := by
  have cert : (1027615/1119744 : ℚ) -
      1/3 * rewardQ 3 2 labels4 (List.ofFn allR) < 916415177/10^9 := by decide +kernel
  have h := (Rat.cast_lt (K := ℝ)).mpr cert
  refine (repeat_reward small primes (by decide) points4 table4 face4
    (by decide) repeat4 2).trans_lt ?_
  rw [← sub_sub]
  norm_num [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Numeric.mass,
    Density.weight,show Nat.totient 6 = 2 by decide] at h ⊢
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem alpha5 : alpha 5 < 0.963827280 := by
  have cert : (79961/82944 : ℚ) -
      1/3 * rewardQ 4 2 labels5 (List.ofFn allR) < 963827280/10^9 := by decide +kernel
  have h := (Rat.cast_lt (K := ℝ)).mpr cert
  refine (repeat_reward small primes (by decide) points5 table5 face5
    (by decide) repeat5 2).trans_lt ?_
  rw [← sub_sub]
  norm_num [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Numeric.mass,
    Density.weight,show Nat.totient 6 = 2 by decide] at h ⊢
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem alpha6 : alpha 6 < 0.982806748 := by
  have cert : (326083/331776 : ℚ) -
      1/3 * rewardQ 5 2 labels6 (List.ofFn allR) < 982806748/10^9 := by decide +kernel
  have h := (Rat.cast_lt (K := ℝ)).mpr cert
  refine (repeat_reward small primes (by decide) points6 table6 face6
    (by decide) repeat6 2).trans_lt ?_
  rw [← sub_sub]
  norm_num [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Numeric.mass,
    Density.weight,show Nat.totient 6 = 2 by decide] at h ⊢
  exact h

end MasterThesis.Simplex.Chains.Lift.Extended
