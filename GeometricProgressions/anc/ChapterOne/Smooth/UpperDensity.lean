module
public import ChapterOne.Smooth.FiveColours
public import ChapterOne.Simplex.AcrossTriples
public import ChapterOne.Simplex.AcrossNumeric
public import ChapterOne.Simplex.DensityGlue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Upper density bounds for all lengths and sharper estimates for lengths three through six. -/
@[expose] public section
namespace MasterThesis.Simplex
open SmoothProof Finset

private theorem uniform {k : ℕ} (hk : 0 < k) {b : ℝ}
    (h : ∀ {A : Set ℕ}, GPFree A k → Density.upperDensity A ≤ b) : alpha k ≤ b := by
  refine csSup_le ?_ ?_
  · refine ⟨Density.upperDensity ∅, ∅, ?_, rfl⟩
    intro _ _ _ _ _
    exact ⟨0, hk, by simp⟩
  · rintro _ ⟨A, ha, rfl⟩
    exact h ha

open Density in
theorem all_lengths (k : ℕ) (hk : 3 ≤ k) :
    alpha k ≤ thesisBound k - (∑' i, gain (k-1) i) - extra (k-1)
      - ((∑' l, mixedDyadic k l) - 1 / ((2:ℝ)^k - 1)) ∧
    thesisBound k - (∑' i, gain (k-1) i) - extra (k-1)
      - ((∑' l, mixedDyadic k l) - 1 / ((2:ℝ)^k - 1)) < thesisBound k := by
  constructor
  · exact uniform (by omega) fun {A} hf => (density_thesis_refinement A k hk hf).1
  · apply (density_thesis_refinement ∅ k hk ?_).2
    intro _ _ _ _ _
    exact ⟨0, by omega, by simp⟩

open Density

noncomputable def nathanson (k : ℕ) : ℝ :=
  1 - 1 / ((2:ℝ)^k - 1) - 2/5 * (1/(5:ℝ)^(k-1) - 1/(6:ℝ)^(k-1))
    - 4/15 * (1/(7:ℝ)^(k-1) - 1/(10:ℝ)^(k-1))

/-- The improvement over the three-ratio bound, with index i corresponding to m=i+5. -/
theorem upper_bound (k : ℕ) (hk : 3 ≤ k) :
    alpha k ≤ nathanson k -
      (∑' i, (mainTerm (k-1) (i+1) - overlapTerm (k-1) i + gain (k-1) i)) -
      extra (k-1) - ((∑' l, mixedDyadic k l) - 1 / ((2:ℝ)^k - 1)) ∧
    nathanson k -
      (∑' i, (mainTerm (k-1) (i+1) - overlapTerm (k-1) i + gain (k-1) i)) -
      extra (k-1) - ((∑' l, mixedDyadic k l) - 1 / ((2:ℝ)^k - 1)) < thesisBound k ∧
    thesisBound k < nathanson k := by
  have hd : 1 < k-1 := by omega
  obtain ⟨hm,ho⟩ := sums hd
  have hs := (summable_nat_add_iff 1).mpr hm
  have first : mainTerm (k-1) 0 = 4/15 * (1/(7:ℝ)^(k-1) - 1/(10:ℝ)^(k-1)) := by
    simp only [mainTerm, term, Nat.zero_add, p1, p2]
    norm_num [show Nat.primesLE 5 = {2,3,5} by decide, Finset.prod_insert]
  have pos (i : ℕ) : 0 < mainTerm (k-1) (i+1) - overlapTerm (k-1) i := by
    have hp := (prime (i+1+2)).pos
    have hu := primorial_pos (p (i+1+1))
    have hv := Nat.totient_pos.mpr hu
    unfold mainTerm overlapTerm term
    rw [← mul_sub, ← euler, sub_sub_sub_cancel_right]
    refine mul_pos (by unfold weight; positivity) (sub_pos.mpr ?_)
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ (by exact_mod_cast inc (show i+3 < i+4 by omega))
        (by positivity) (by omega))
  have gap := (hs.sub ho).tsum_pos (fun i => (pos i).le) 0 (pos 0)
  have eq : thesisBound k = nathanson k -
      ∑' i, (mainTerm (k-1) (i+1) - overlapTerm (k-1) i) := by
    unfold thesisBound nathanson
    rw [hs.tsum_sub ho, hm.tsum_eq_zero_add, first]
    ring
  have h := all_lengths k hk
  rw [eq] at h
  rw [(hs.sub ho).tsum_add (gainSummable hd), sub_add_eq_sub_sub, eq]
  exact ⟨h.1, h.2, sub_lt_self _ gap⟩

theorem alpha_three : alpha 3 < 0.769934916 := by
  have hb := rounded_loss seven positive_steps
  have he := Finset.sum_le_sum (s := (univ : Finset Label)) (fun z _ => tick_le z)
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ticks] at he
  rw [← div_eq_mul_inv] at he
  rw [units_seven] at hb
  refine (uniform (by decide) Across.combined).trans_lt
    ((sub_le_sub_left (add_le_add_left (add_le_add hb he) _) _).trans_lt ?_)
  norm_num [scale, Across.extra_gain]

theorem small_lengths :
    alpha 3 < 0.769934916 ∧ alpha 4 < 0.917860609 ∧
    alpha 5 < 0.964415746 ∧ alpha 6 < 0.982947616 :=
  ⟨alpha_three,
   (uniform (by decide) Across.bound_four).trans_lt Across.decimals.1,
   (uniform (by decide) Across.bound_five).trans_lt Across.decimals.2.1,
   (uniform (by decide) Across.bound_six).trans_lt Across.decimals.2.2⟩

end MasterThesis.Simplex
