module
public import ChapterOne.Simplex.Split
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Reuse one face of a smooth grid at every scale. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.PrimeSet
open Finset

/-- Clipping the thresholds from below at c makes the dilation estimate
uniform, even when the exact first threshold is unknown. -/
theorem geometric_tail {p M k c b : ℕ} (hp : p.Prime) (hm : 1 < M) (hc : p.Coprime M)
    (hk : 0 < k) (face : W (tau M k) b ≤ p*c) (n : ℕ) :
    (p : ℝ) / (p-1) * (∑ i ∈ range (b+1), 1 / (max (W (tau (p*M) k) (i+n)) c : ℕ) : ℝ)
    ≤ ∑' i, 1 / (W (tau (p*M) k) (i+n) : ℝ) := by
  let t i := max (W (tau (p*M) k) (i+n)) c
  let f i := 1 / (W (tau (p*M) k) (i+n) : ℝ)
  let g i := 1 / (t i : ℝ)
  have hr : 1 < p*M := hm.trans_le (Nat.le_mul_of_pos_left M hp.pos)
  have pos i := W_pos hr hk (i+n)
  have ht (i) : 0 < t i := (pos i).trans_le (le_max_left _ _)
  have le (i) : g i ≤ f i := one_div_le_one_div_of_le
    (by exact_mod_cast pos i) (by exact_mod_cast (le_max_left (W (tau (p*M) k) (i+n)) c))
  have hf : Summable f := (summable_nat_add_iff n).mpr (summable_reciprocals (by omega : 0 < p*M) hk)
  have hg : Summable g := Summable.of_nonneg_of_le (fun i => by unfold g; positivity) le hf
  have step (i) : t (i+(b+1)) ≤ p * t i := by
    apply max_le
    · rw [show i+(b+1)+n = i+n+b+1 by omega]
      exact (split_threshold hp hm hc hk _ b).trans (max_le
        (Nat.mul_le_mul_left p (le_max_left _ _))
        (face.trans (Nat.mul_le_mul_left p (le_max_right _ _))))
    · exact (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ hp.pos)
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hh (i) : g i ≤ (p : ℝ) * g (i+(b+1)) := by
    have h1 := ht i
    have h2 := ht (i+(b+1))
    unfold g
    field_simp
    exact_mod_cast (step i).trans_eq (Nat.mul_comm _ _)
  have hs := hg.tsum_le_tsum hh (((summable_nat_add_iff (b+1)).mpr hg).mul_left (p:ℝ))
  rw [tsum_mul_left] at hs
  refine le_trans ?_ (hg.tsum_le_tsum le hf)
  change (p : ℝ) / (p-1) * (∑ i ∈ range (b+1), g i) ≤ ∑' i, g i
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
  rw [← hg.sum_add_tsum_nat_add (b+1)] at hs ⊢
  linarith

end MasterThesis.Simplex.PrimeSet
