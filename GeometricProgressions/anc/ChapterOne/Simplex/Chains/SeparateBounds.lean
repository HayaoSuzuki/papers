module
public import ChapterOne.Simplex.Chains.Separate3
public import ChapterOne.Simplex.Chains.Separate4
public import ChapterOne.Simplex.Chains.Separate5
public import ChapterOne.Simplex.Chains.Separate6
public import ChapterOne.Simplex.Adaptive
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

theorem alpha3 : alpha 3 < 0.764756328 := by
  have hs := Adaptive.inside3
  have hw : Density.weight 210 = ((8/35 : ℚ) : ℝ) := by
    norm_num [Density.weight,SmoothProof.phi210]
  have h := estimate (by decide) (by decide) points3 credit3 (s := Adaptive.loss3)
    (by norm_num [hw]; exact hs) hw units3 (u := 764756328/10^9)
    (by rw [← sub_sub,Adaptive.exact3]; norm_num)
  norm_num at h ⊢
  exact h

private theorem weight6 : Density.weight 6 = ((1/3 : ℚ) : ℝ) := by
  norm_num [Density.weight,show Nat.totient 6 = 2 by decide]

set_option maxRecDepth 5000 in
theorem alpha4 : alpha 4 < 0.916333289 := by
  have h := estimate (by decide) (by decide) points4 credit4 Adaptive.inside4 weight6 units4
    (u := 916333289/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem alpha5 : alpha 5 < 0.963788522 := by
  have h := estimate (by decide) (by decide) points5 credit5 Adaptive.inside5 weight6 units5
    (u := 963788522/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem alpha6 : alpha 6 < 0.982788283 := by
  have h := estimate (by decide) (by decide) points6 credit6 Adaptive.inside6 weight6 units6
    (u := 982788283/10^9) (by decide +kernel)
  norm_num at h ⊢
  exact h

end MasterThesis.Simplex.Chains.Lift.Separate
