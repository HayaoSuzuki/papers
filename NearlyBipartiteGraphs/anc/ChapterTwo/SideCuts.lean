module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.SideCuts
open Finset

variable {ι κ : Type*}

/-- The first side is fixed. The weights available on its complement are
x, the linear costs are r and the remaining capacity is C. -/
def Threshold (I : Finset ι) (x r w : ι → ℝ) (θ : ℝ) : Prop :=
  ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ x i ∧
    (r i < θ → w i = x i) ∧ (θ < r i → w i = 0)

def SingleSplit (I : Finset ι) (x w : ι → ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, 0 < w i → w i < x i → 0 < w j → w j < x j → i = j

/-- Take a least-cost coordinate, stop inside it or take it in full
and continue. The argument includes ties and an empty complement. -/
theorem threshold_exists (I : Finset ι) (x r : ι → ℝ) (C : ℝ) {b : ℝ}
    (hb : 0 < b) (hx : ∀ i ∈ I, 0 ≤ x i) :
    ∃ w, Threshold I x r w (2*b*(C - ∑ i ∈ I, w i)) ∧ SingleSplit I x w := by
  classical
  induction I using Finset.strongInductionOn generalizing C with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp [Threshold], by simp [SingleSplit]⟩
    obtain ⟨i, hi, low⟩ := I.exists_min_image r ne
    by_cases h : 2*b*C ≤ r i
    · refine ⟨fun _ => 0, ?_, by simp [SingleSplit]⟩
      intro j hj
      have he := h.trans (low j hj)
      simp only [sum_const_zero, sub_zero]
      exact ⟨le_rfl, hx j hj, fun bad => False.elim (he.not_gt bad), fun _ => trivial⟩
    have pos : 0 < 2*b := by positivity
    by_cases k : 2*b*(C - x i) ≤ r i
    · let y := C - r i / (2*b)
      have hy : 0 ≤ y := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by linarith))
      have uy : y ≤ x i := by
        have a := (le_div_iff₀ pos).mpr (show (C-x i)*(2*b) ≤ r i by linarith)
        unfold y
        linarith
      have eq : 2*b*(C - y) = r i := by
        unfold y
        rw [sub_sub_cancel, mul_div_cancel₀ _ pos.ne']
      refine ⟨fun j => if j = i then y else 0, ?_, ?_⟩
      · simp only [sum_ite_eq', ite_eq_left hi, eq]
        intro j hj
        by_cases ji : j = i
        · subst j
          simp [hy, uy]
        · have le := low j hj
          simp [ji, hx j hj, le.not_gt]
      · intro j _ l _ hj _ hl _
        have ji : j = i := by by_contra hji; simp [hji] at hj
        have li : l = i := by by_contra hli; simp [hli] at hl
        exact ji.trans li.symm
    obtain ⟨w, hw, hs⟩ := ih _ (erase_ssubset hi) (C - x i)
      (fun j hj => hx j (mem_erase.mp hj).2)
    let θ := 2*b*(C - x i - ∑ j ∈ I.erase i, w j)
    have ok : r i ≤ θ := by
      by_contra! lt
      have hzero : ∑ j ∈ I.erase i, w j = 0 := by
        refine sum_eq_zero fun j hj => (hw j hj).2.2.2 ?_
        exact lt.trans_le (low j (mem_erase.mp hj).2)
      unfold θ at lt
      rw [hzero, sub_zero] at lt
      exact k lt.le
    let z := fun j => if j = i then x i else w j
    have sumz : ∑ j ∈ I, z j = x i + ∑ j ∈ I.erase i, w j := by
      rw [← add_sum_erase I z hi]
      congr 1
      · simp [z]
      · exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    refine ⟨z, ?_, ?_⟩
    · rw [sumz, ← sub_sub]
      intro j hj
      by_cases ji : j = i
      · subst j
        exact ⟨by simpa [z] using hx i hi, by simp [z], fun _ => by simp [z],
          fun lt => False.elim (ok.not_gt lt)⟩
      · simpa [z, ji] using hw j (mem_erase.mpr ⟨ji, hj⟩)
    · intro j hj l hl hj₁ hj₂ hl₁ hl₂
      have ji : j ≠ i := by rintro rfl; simp [z] at hj₂
      have li : l ≠ i := by rintro rfl; simp [z] at hl₂
      simp only [z, ite_eq_right ji, ite_eq_right li] at hj₁ hj₂ hl₁ hl₂
      exact hs j (mem_erase.mpr ⟨ji, hj⟩) l (mem_erase.mpr ⟨li, hl⟩) hj₁ hj₂ hl₁ hl₂

/-- Terms independent of the second side are omitted. -/
noncomputable def value (I : Finset ι) (r w : ι → ℝ) (b C : ℝ) : ℝ :=
  (∑ i ∈ I, w i * r i) + b * (C - ∑ i ∈ I, w i)^2

/-- The two positive parts give the exact loss before the mass correction. -/
theorem threshold_term {x r w z θ : ℝ} (full : r < θ → w = x)
    (empty : θ < r → w = 0) :
    (z - w) * (r - θ) =
      z * max (r - θ) 0 + (x - z) * max (θ - r) 0 := by
  rcases lt_trichotomy r θ with lt | eq | gt
  · rw [full lt, max_eq_right (by linarith : r-θ ≤ 0),
        max_eq_left (by linarith : 0 ≤ θ-r)]
    ring
  · simp [eq]
  · rw [empty gt, max_eq_left (by linarith : 0 ≤ r-θ),
        max_eq_right (by linarith : θ-r ≤ 0)]
    ring

theorem exact_gap (I : Finset ι) (x r w z : ι → ℝ) (b C θ : ℝ)
    (ht : θ = 2*b*(C - ∑ i ∈ I, w i)) (hw : Threshold I x r w θ) :
    value I r z b C - value I r w b C =
      (∑ i ∈ I, (z i * max (r i - θ) 0 + (x i - z i) * max (θ - r i) 0)) +
        b * ((∑ i ∈ I, z i) - ∑ i ∈ I, w i)^2 := by
  have eq : (∑ i ∈ I, (z i * max (r i - θ) 0 + (x i - z i) * max (θ - r i) 0)) =
      ∑ i ∈ I, (z i - w i) * (r i - θ) :=
    sum_congr rfl fun i hi =>
      (threshold_term (z := z i) (hw i hi).2.2.1 (hw i hi).2.2.2).symm
  rw [eq, ht]
  unfold value
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul]
  ring

theorem optimal (I : Finset ι) (x r w z : ι → ℝ) (C : ℝ) {b : ℝ}
    (hb : 0 < b) (hw : Threshold I x r w (2*b*(C - ∑ i ∈ I, w i)))
    (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ x i) :
    value I r w b C ≤ value I r z b C := by
  apply sub_nonneg.mp
  rw [exact_gap I x r w z b C _ rfl hw]
  refine add_nonneg (sum_nonneg fun i hi => ?_) (by positivity)
  exact add_nonneg (mul_nonneg (hz i hi).1 (le_max_right _ _))
    (mul_nonneg (sub_nonneg.mpr (hz i hi).2) (le_max_right _ _))

/-- Averaging the exact improvement over choices of the neighboring root
uses only its total mass and the common weight at each outside vertex. -/
theorem average_gap (I : Finset ι) (U : Finset κ) (x r w c : ι → ℝ)
    (p D : κ → ℝ) (z : κ → ι → ℝ) (b C d θ : ℝ)
    (ht : θ = 2*b*(C - ∑ i ∈ I, w i)) (hw : Threshold I x r w θ)
    (total : ∑ u ∈ U, p u = d)
    (mass : ∀ u ∈ U, ∑ i ∈ I, z u i = D u)
    (hc : ∀ i ∈ I, ∑ u ∈ U, p u * z u i = x i * c i) :
    ∑ u ∈ U, p u * (value I r (z u) b C - value I r w b C) =
      (∑ i ∈ I, x i * (c i * max (r i - θ) 0 +
                      (d - c i) * max (θ - r i) 0)) +
      b * ∑ u ∈ U, p u * (D u - ∑ i ∈ I, w i)^2 := by
  simp_rw [exact_gap I x r w _ b C θ ht hw]
  simp only [mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm, sum_comm (s := U) (t := I)]
  rw [← sum_add_distrib, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    simp only [← mul_assoc, mul_sub, sum_sub_distrib, ← sum_mul, total, hc i hi]
    ring
  · refine sum_congr rfl fun u hu => ?_
    rw [mass u hu]
    ring

/-- Pairwise degree differences are bounded by deviations from any
chosen mass. There is no division by the degree of the first root. -/
theorem dispersion (U : Finset κ) (p D : κ → ℝ) (d t : ℝ)
    (total : ∑ u ∈ U, p u = d) :
    (∑ u ∈ U, ∑ v ∈ U, p u * p v * (D u - D v)^2) / 2 ≤
      d * ∑ u ∈ U, p u * (D u - t)^2 := by
  have eq : ∀ u v, p u * p v * (D u - D v)^2 =
      p u * (D u - t)^2 * p v + p u * (p v * (D v - t)^2) -
      2 * (p u * (D u - t)) * (p v * (D v - t)) := by
    intro u v
    ring
  simp_rw [eq]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, total]
  linarith only [sq_nonneg (∑ u ∈ U, p u * (D u - t))]

end MasterThesis.SideCuts
