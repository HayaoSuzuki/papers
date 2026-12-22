module
public import ChapterOne.Simplex.Chains.Transfer
public import ChapterOne.Smooth.Refined
import Mathlib.Tactic.NormNum

/-! Pair the outside primes through 397. The order for triples differs
by one adjacent transposition after dropping (5,7). -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift.Extended
open Tail

def pairs (i : Fin 38) : ℕ × ℕ :=
  [(347,349),(269,271),(227,229),(197,199),(379,383),(191,193),
   (179,181),(313,317),(307,311),(149,151),(277,281),(137,139),
   (367,373),(353,359),(331,337),(389,397),(257,263),(233,239),
   (127,131),(59,61),(283,293),(167,173),(109,113),(157,163),
   (103,107),(241,251),(97,101),(41,43),(211,223),(67,71),
   (83,89),(73,79),(17,19),(47,53),(11,13),(31,37),(23,29),(5,7)].get i

def large (i : Fin 37) :=
  pairs (if i = 19 then 20 else if i = 20 then 19 else i.castSucc)

theorem primes : ∀ i, (pairs i).1.Prime ∧ (pairs i).2.Prime := by decide +kernel
theorem large_primes (i : Fin 37) : (large i).1.Prime ∧ (large i).2.Prime := primes _

abbrev allR := plan 6 pairs
abbrev bigR := plan 210 large

set_option maxHeartbeats 10000000 in
theorem small : Schedule 6 allR := schedule_of (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 10000000 in
theorem big : Schedule 210 bigR := schedule_of (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem positive : ∀ t ∈ refined7, 0 < t := by
  have h : refined7.all (fun t => decide (0 < t)) = true := by decide +kernel
  simpa using List.all_eq_true.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem units : SmoothProof.units refined7 = 99903635838987 := by decide +kernel

theorem triple :
    alpha 3 ≤ 1 - ((99903635838987 : ℝ) / 10^14 * (8/35) +
      8/35 * (rewardQ 2 2 labels3 (List.ofFn bigR) : ℝ)) := by
  apply uniform (by decide)
  intro A hf
  have h := boost big points3 hf (triples_available_of valid_refined7 positive points3 hf)
    (SmoothProof.total_limit _ positive) 2
  have e : Density.weight 210 = 8/35 := by norm_num [Density.weight,SmoothProof.phi210]
  rw [identify big large_primes,← exact_reward,e] at h
  have lower := SmoothProof.rounded_loss _ positive
  rw [units,SmoothProof.scale] at lower
  exact h.trans (sub_le_sub_left (add_le_add (by exact_mod_cast lower) le_rfl) _)

end MasterThesis.Simplex.Chains.Lift.Extended
