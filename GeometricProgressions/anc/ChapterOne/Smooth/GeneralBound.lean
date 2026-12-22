module
public import ChapterOne.Smooth.GridTail
import Mathlib.Tactic.Linarith

/-! Combining the first vertical column with the mixed dyadic thresholds. -/
@[expose] public section
namespace MasterThesis.Simplex
open Density Finset

noncomputable def nathanson (k : ℕ) : ℝ :=
  1 - 1 / ((2:ℝ)^k - 1) - 2/5 * (1/(5:ℝ)^(k-1) - 1/(6:ℝ)^(k-1))
    - 4/15 * (1/(7:ℝ)^(k-1) - 1/(10:ℝ)^(k-1))

/-- Extra omissions forced by mixed thresholds on the dyadic chains. -/
noncomputable def delta (k : ℕ) := (∑' l, mixedDyadic k l) - 1 / ((2:ℝ)^k - 1)

lemma delta_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ delta (d+1) := by
  rw [delta, sub_nonneg, ← (dyadicSum d).tsum_eq]
  exact (dyadicSum d).summable.tsum_le_tsum (dyadic_le_mixed hd)
    (mixedSummable (by omega))

/-- The tail starts at ratio 11/7, i.e. m=5 in the paper. -/
noncomputable def densityBound (k : ℕ) :=
  nathanson k - (∑' i, row (k-1) (i+2)) - extra (k-1) - delta k

/-- Improvement from one column of ratio 3, for every length. -/
noncomputable def gridBound (k : ℕ) :=
  densityBound k - Vertical.saving (k-1) (index (k-1))

theorem vertical_upper (k : ℕ) (hk : 3 ≤ k) :
    alpha k ≤ gridBound k - Rescale.gain (k-1) ∧ gridBound k < densityBound k ∧ densityBound k < nathanson k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd : 2 ≤ d := by omega
  have hw := Vertical.window hd (index_spec d).1 (index_spec d).2
  refine ⟨?_, sub_lt_self _ (Vertical.saving_pos hw), ?_⟩
  · apply alpha_le_of_forall (Nat.succ_pos d)
    intro A hf
    have h := Vertical.density hd hw hf
    rw [← (row_summable hd).sum_add_tsum_nat_add 2, sum_range_succ,
      sum_range_one, row0, second_row] at h
    unfold gridBound densityBound nathanson delta
    rw [Nat.succ_sub_one]
    linarith only [h]
  · rw [densityBound, Nat.succ_sub_one]
    have hr : 0 ≤ ∑' i, row d (i+2) := tsum_nonneg fun i => row_nonneg d (i+2)
    exact (sub_le_self _ (delta_nonneg hd)).trans_lt
      ((sub_lt_self _ (extra_pos (by omega))).trans_le (sub_le_self _ hr))

/-- The two counts can overlap. Take the smaller upper bound. -/
theorem upper_bound (k : ℕ) (hk : 3 ≤ k) :
    alpha k ≤ min (gridBound k) (axesBound (k-1) - ternaryGain (k-1)) - Rescale.gain (k-1) ∧
    min (gridBound k) (axesBound (k-1) - ternaryGain (k-1)) - Rescale.gain (k-1) <
      min (gridBound k) (axesBound (k-1)) ∧
    min (gridBound k) (axesBound (k-1)) <
      min (densityBound k) (1 - defect (k-1) (index (k-1))) ∧
    densityBound k < nathanson k := by
  obtain ⟨hv,sv,old⟩ := vertical_upper k hk
  have ha := axes_upper (show 2 ≤ k-1 by omega)
  have ht := grid_tail_upper (show 2 ≤ k-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ha ht
  exact ⟨le_sub_iff_add_le.mpr (le_min (le_sub_iff_add_le.mp hv) (le_sub_iff_add_le.mp ht)),
    (sub_lt_self _ (Rescale.gain_pos (by omega))).trans_le
      (min_le_min le_rfl (sub_le_self _ (ternary_pos _).le)),
    lt_min ((min_le_left _ _).trans_lt sv)
    ((min_le_right _ _).trans_lt ha.2), old⟩

end MasterThesis.Simplex
