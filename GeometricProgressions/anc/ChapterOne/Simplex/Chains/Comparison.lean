module
public import ChapterOne.Simplex.Chains.Extended
import Mathlib.Tactic.NormNum

/-! Isolate the effect of extending the block table with the same 37 pairs. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift.Extended
open Tail

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem pairs_only : alpha 3 < 0.768863577 := by
  have cert : (169024350206823/218750000000000 : ℚ) -
      8/35 * rewardQ 2 2 labels3 (List.ofFn bigR) < 768863577/10^9 := by decide +kernel
  have h := (Rat.cast_lt (K := ℝ)).mpr cert
  refine (triple_reward big large_primes points3 2).trans_lt ?_
  rw [← sub_sub]
  norm_num [Rat.cast_sub,Rat.cast_mul,Rat.cast_div] at h ⊢
  exact h

/-- Every new threshold survives both prefix replacements. -/
theorem extra_terms :
    (∀ l ∈ lines3, 640 < last 2 l) ∧
    (8/35 : ℚ) * (lines3.map (fun l => (1:ℚ) / last 2 l)).sum *
      ((List.range 7).map (fun i => (1:ℚ)/5^i)).sum *
      ((List.range 6).map (fun j => (1:ℚ)/7^j)).sum > 40439/10^8 := by
  decide +kernel

/- Gain from the six additional ranks at fixed external pairs and fixed disjoint tail. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem refinement_gain :
    (8 : ℚ) * SmoothProof.units longer7 / (35 * 10^14) + 62951/10^8 <
    8 * SmoothProof.units refined7 / (35 * 10^14) := by
  rw [units,show SmoothProof.units longer7 = 99628222734001 by decide +kernel]
  norm_num

end MasterThesis.Simplex.Chains.Lift.Extended
