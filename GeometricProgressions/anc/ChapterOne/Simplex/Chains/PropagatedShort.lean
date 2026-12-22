module
public import ChapterOne.Simplex.Chains.Propagated
public import ChapterOne.Simplex.ShortPropagation
import Mathlib.Tactic.NormNum

/-! Combine the improved dyadic series with the 38 outside pairs. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift.Propagated
open Propagation Across

private theorem upper_of_loss {d : ℕ} {V : Labels} {s : ℚ}
    (hd : 1 < d) (hv : Points 6 d V)
    (hs : (s : ℝ) ≤ Density.weight 6 * series (PrimeSet.tau 6 (d+1)))
    {u : ℚ} (cert : 1 - s - 1/3 * rewardQ d 2 V (List.ofFn Extended.allR) < u) :
    alpha (d+1) < (u : ℝ) := by
  have h := full_reward (by decide) hd Extended.small Extended.primes hv 2
  have hu := (Rat.cast_lt (K := ℝ)).mpr cert
  rw [Rat.cast_sub,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hu
  refine h.trans_lt (lt_of_le_of_lt ?_ hu)
  rw [sub_sub]
  refine sub_le_sub_left (add_le_add hs ?_) _
  rw [show Density.weight 6 = 1/3 by norm_num [Density.weight,show Nat.totient 6 = 2 by decide]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem alpha4 : alpha 4 < 0.916397828 := by
  have h := upper_of_loss (by decide) points4 loss4
    (u := 916397828/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem alpha5 : alpha 5 < 0.963795086 := by
  have h := upper_of_loss (by decide) points5 loss5
    (u := 963795086/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem alpha6 : alpha 6 < 0.982798871 := by
  have h := upper_of_loss (by decide) points6 loss6
    (u := 982798871/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

end MasterThesis.Simplex.Chains.Lift.Propagated
