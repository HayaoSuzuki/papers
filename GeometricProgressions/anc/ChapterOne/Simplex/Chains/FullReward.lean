module
public import ChapterOne.Simplex.Chains.Transfer
public import ChapterOne.Smooth.MixedLimit
public import ChapterOne.Simplex.AcrossExtension
public import ChapterOne.Simplex.RepeatTables
import Mathlib.Tactic.NormNum

/-! Add the external progressions to the full series of internal thresholds. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Density Across
variable {K M d : ℕ} {P : Fin K → ℕ × ℕ} {V : Labels}

theorem full_reward (hm : 0 < M) (hd : 1 < d) (hs : Schedule M (plan M P))
    (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime) (hv : Points M d V) (T : ℕ) :
    alpha (d+1) ≤ 1 - (weight M * (∑' i, 1 / (W (PrimeSet.tau M (d+1)) i : ℝ)) +
      weight M * (rewardQ d T V (List.ofFn (plan M P)) : ℝ)) := by
  apply uniform (by omega)
  intro A hf
  have eq := PrimeSupport.Limit.optimal_cost hm hd
  have avail (n : ℕ) : ∑ a ∈ seeds M 0 n, PrimeSet.tau M (d+1) (n/a) ≤ #(rest M V A n) := by
    have := restore hv.quiet (PrimeSupport.restrict M hf) n
    have := eq n
    omega
  have ht := threshold_limit hm (PrimeSet.tau_mono M (Nat.succ_pos d))
    (PrimeSet.tau_zero M (Nat.succ_pos d))
    (fun n => (Nat.le_add_left _ _).trans (eq n).le)
  rw [exact_reward,← identify hs pr]
  exact boost hs hv hf avail ht T

theorem repeat_reward {c b : ℕ} {l s : List ℕ} (hs : Schedule 6 (plan 6 P))
    (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime) (hd : 1 < d) (hv : Points 6 d V)
    (ht : Numeric.Table (d+1) 0 l) (face : W (PrimeSet.tau 2 (d+1)) b ≤ 3*c)
    (len : s.length = b+1) (tail : Repeat.Certified (d+1) c l.length s) (T : ℕ) :
    alpha (d+1) ≤ 1 - (Numeric.mass l + 3/2 * Numeric.mass s +
      1/3 * (rewardQ d T V (List.ofFn (plan 6 P)) : ℝ)) := by
  refine (full_reward (by decide) hd hs pr hv T).trans (sub_le_sub_left (add_le_add
    (Repeat.loss (by omega) ht face len tail) ?_) _)
  rw [show weight 6 = 1/3 by norm_num [weight,show Nat.totient 6 = 2 by decide]]

end MasterThesis.Simplex.Chains.Lift
