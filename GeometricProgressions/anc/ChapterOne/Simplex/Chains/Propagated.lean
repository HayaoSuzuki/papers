module
public import ChapterOne.Simplex.Chains.Extended
public import ChapterOne.Simplex.Chains.FullReward
public import ChapterOne.Smooth.PropagationTables
import Mathlib.Tactic.NormNum

/-! Add the 37 external pairs to the propagated internal bounds. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift.Propagated
open Propagation

theorem triples :
    alpha 3 ≤ 1 - (internal : ℝ) - 8/35 * (rewardQ 2 2 labels3 (List.ofFn Extended.bigR) : ℝ) := by
  have h := full_reward (by decide) (by decide) Extended.big Extended.large_primes points3 2
  rw [show Density.weight 210 = 8/35 by norm_num [Density.weight,SmoothProof.phi210]] at h
  rw [sub_sub]
  exact h.trans (sub_le_sub_left (add_le_add internal_le le_rfl) _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem alpha3 : alpha 3 < 0.764844850 := by
  have reward : (381916714910 : ℚ)/10^14 ≤ 8/35 * rewardQ 2 2 labels3 (List.ofFn Extended.bigR) :=
    by decide +kernel
  have cert : (14008332732870083/18224259802560000 : ℚ) -
      8/35 * rewardQ 2 2 labels3 (List.ofFn Extended.bigR) < 764844850/10^9 :=
    (sub_le_sub_left reward _).trans_lt (by norm_num)
  rw [← exact_internal] at cert
  have h := (Rat.cast_lt (K := ℝ)).mpr cert
  refine triples.trans_lt ?_
  norm_num [Rat.cast_sub,Rat.cast_mul,Rat.cast_div] at h ⊢
  exact h

end MasterThesis.Simplex.Chains.Lift.Propagated
