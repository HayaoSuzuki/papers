module
public import ChapterOne.Simplex.Chains.Separate3
public import ChapterOne.Simplex.Chains.Separate4
public import ChapterOne.Simplex.Chains.Separate5
public import ChapterOne.Simplex.Chains.Separate6
public import ChapterOne.Smooth.PropagationTables
public import ChapterOne.Simplex.ShortPropagation
import Mathlib.Tactic.NormNum

/-! Combine the two independent lists with the internal threshold series. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift.Separate
open Propagation Across

private theorem estimate {M d : ℕ} {V : Labels} {s x w j u : ℚ}
    (hm : 0 < M) (hd : 1 < d) (hv : Points M d V) (a : Credit M d V x)
    (hs : (s : ℝ) ≤ Density.weight M * series (PrimeSet.tau M (d+1)))
    (hw : Density.weight M = (w : ℝ)) (hj : j ≤ w * x) (hu : 1 - (s+j) < u) :
    alpha (d+1) < (u : ℝ) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr hu
  rw [Rat.cast_sub,Rat.cast_one,Rat.cast_add] at h
  refine (a.upper hm hd hv).trans_lt (lt_of_le_of_lt ?_ h)
  refine sub_le_sub_left (add_le_add hs ?_) _
  rw [hw,← Rat.cast_mul]
  exact Rat.cast_le.mpr hj

theorem alpha3 : alpha 3 < 0.764790213 := by
  have hs := internal_le
  have hw : Density.weight 210 = ((8/35 : ℚ) : ℝ) := by
    norm_num [Density.weight,SmoothProof.phi210]
  have h := estimate (by decide) (by decide) points3 credit3 (s := internal)
    (by norm_num [hw]; exact hs) hw units3 (u := 764790213/10^9)
    (by rw [← sub_sub,exact_internal]; norm_num)
  norm_num at h ⊢
  exact h

private theorem weight6 : Density.weight 6 = ((1/3 : ℚ) : ℝ) := by
  norm_num [Density.weight,show Nat.totient 6 = 2 by decide]

theorem alpha4 : alpha 4 < 0.916396370 := by
  have h := estimate (by decide) (by decide) points4 credit4 loss4 weight6 units4
    (u := 916396370/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem alpha5 : alpha 5 < 0.963795053 := by
  have h := estimate (by decide) (by decide) points5 credit5 loss5 weight6 units5
    (u := 963795053/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem alpha6 : alpha 6 < 0.982798870 := by
  have h := estimate (by decide) (by decide) points6 credit6 loss6 weight6 units6
    (u := 982798870/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

end MasterThesis.Simplex.Chains.Lift.Separate
