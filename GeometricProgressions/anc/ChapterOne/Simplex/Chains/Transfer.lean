module
public import ChapterOne.Simplex.Chains.OrderCheck
import Mathlib.Tactic.NormNum

/-! Pass the exact rational payoff, with no per-row rounding, to the
density estimates for triples and for tables of mixed thresholds. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Density Across

variable {K M d T : ℕ} {P : Fin K → ℕ × ℕ} {V : Labels}

theorem triple_reward (hs : Schedule 210 (plan 210 P)) (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime)
    (hv : Points 210 2 V) (T : ℕ) :
    alpha 3 ≤ 1 - ((99451299586354 : ℝ) / 10^14 * (8/35) +
      8/35 * (rewardQ 2 T V (List.ofFn (plan 210 P)) : ℝ)) := by
  apply uniform (by decide)
  intro A hf
  have h := boost hs hv hf (triples_available hv hf)
    (SmoothProof.total_limit _ SmoothProof.positive_steps) T
  have e : weight 210 = 8/35 := by norm_num [weight,SmoothProof.phi210]
  rw [identify hs pr,← exact_reward,e] at h
  exact h.trans (sub_le_sub_left (add_le_add block_loss le_rfl) _)

theorem table_reward {ts : List ℕ} (hs : Schedule 6 (plan 6 P)) (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime)
    (hd : 0 < d) (hv : Points 6 d V) (ht : Numeric.Table (d+1) 0 ts) (T : ℕ) :
    alpha (d+1) ≤ 1 - (Numeric.mass ts +
      1/3 * (rewardQ d T V (List.ofFn (plan 6 P)) : ℝ)) := by
  apply uniform (by omega)
  intro A hf
  have h := available hd hf ht hv.quiet (fun l hl => ⟨16,(hv.good l hl).2.2⟩)
  have e : weight 6 = 1/3 := by norm_num [weight,show Nat.totient 6 = 2 by decide]
  rw [exact_reward,← e,← identify hs pr]
  exact boost hs hv hf h ht.limit T

def old (i : Fin 22) := ((ratios i).p,(ratios i).q)
def oldBig (i : Fin 21) := old i.succ

theorem old_schedule : Schedule 6 (plan 6 old) := by
  rw [funext (show ∀ i, plan 6 old i = ratios i by decide +kernel)]
  exact all_pairs

theorem old_big_schedule : Schedule 210 (plan 210 oldBig) := by
  rw [funext (show ∀ i, plan 210 oldBig i = later i by decide +kernel)]
  exact later_pairs

theorem old_prime : ∀ i, (old i).1.Prime ∧ (old i).2.Prime := by decide +kernel

theorem old_big_prime (i : Fin 21) : (oldBig i).1.Prime ∧ (oldBig i).2.Prime := old_prime i.succ

end MasterThesis.Simplex.Chains.Lift
