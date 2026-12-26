module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace MasterThesis.TrimPacking
open Finset
variable {ι κ : Type*} (Q : Finset ι) (hits : κ → ι → Bool)

def load (w : ι → ℝ) (e : κ) := ∑ i ∈ Q, if hits e i then w i else 0

theorem load_mono {w y : ι → ℝ} (le : ∀ i ∈ Q, y i ≤ w i) (e : κ) :
    load Q hits y e ≤ load Q hits w e := by
  refine sum_le_sum fun i hi => ?_
  cases a : hits e i <;> simp [le i hi]

theorem scale_one (w : ι → ℝ) (hw : ∀ i ∈ Q, 0 ≤ w i)
    (e : κ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ y, (∀ i ∈ Q, 0 ≤ y i ∧ y i ≤ w i) ∧ load Q hits y e ≤ c ∧
      (∑ i ∈ Q, w i) - ∑ i ∈ Q, y i = max (load Q hits w e - c) 0 := by
  by_cases h : load Q hits w e ≤ c
  · exact ⟨w, fun i hi => ⟨hw i hi, le_rfl⟩, h,
      by rw [max_eq_right (sub_nonpos.mpr h), sub_self]⟩
  have pos := hc.trans_lt (lt_of_not_ge h)
  let t := c / load Q hits w e
  have ht : 0 ≤ t := div_nonneg hc pos.le
  have upper : t ≤ 1 := (div_le_one pos).mpr (lt_of_not_ge h).le
  let y := fun i => if hits e i then t * w i else w i
  have total : load Q hits y e = c := by
    have eq : load Q hits y e = t * load Q hits w e := by
      unfold load
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      cases a : hits e i <;> simp [y, a]
    rw [eq]
    exact div_mul_cancel₀ _ pos.ne'
  refine ⟨y, ?_, total.le, ?_⟩
  · intro i hi
    by_cases v : hits e i
    · simp only [y, v, ite_true]
      exact ⟨mul_nonneg ht (hw i hi), mul_le_of_le_one_left (hw i hi) upper⟩
    simp [y, v, hw i hi]
  rw [max_eq_left (sub_nonneg.mpr (lt_of_not_ge h).le), ← total, ← sum_sub_distrib]
  unfold load
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by cases a : hits e i <;> simp [y, a]

/-- Decreasing the weight of one member only helps the other capacities.
Pay for each pair at most its initial excess. -/
theorem trim (w : ι → ℝ) (hw : ∀ i ∈ Q, 0 ≤ w i)
    (E : Finset κ) (c : κ → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) :
    ∃ y, (∀ i ∈ Q, 0 ≤ y i ∧ y i ≤ w i) ∧ (∀ e ∈ E, load Q hits y e ≤ c e) ∧
      (∑ i ∈ Q, w i) - ∑ i ∈ Q, y i ≤ ∑ e ∈ E, max (load Q hits w e - c e) 0 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨w, fun i hi => ⟨hw i hi, le_rfl⟩, by simp, by simp⟩
  | @insert e E he ih =>
    obtain ⟨v, hv, bound, loss⟩ := ih fun a ha => hc a (mem_insert_of_mem ha)
    obtain ⟨y, hy, fitted, paid⟩ := scale_one Q hits v (fun i hi => (hv i hi).1) e
      (hc e (mem_insert_self _ _))
    refine ⟨y, fun i hi => ⟨(hy i hi).1, (hy i hi).2.trans (hv i hi).2⟩, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact fitted
      exact (load_mono Q hits (fun i hi => (hy i hi).2) j).trans (bound j h)
    rw [sum_insert he]
    have le : max (load Q hits v e - c e) 0 ≤ max (load Q hits w e - c e) 0 :=
      max_le_max (sub_le_sub (load_mono Q hits (fun i hi => (hv i hi).2) e) le_rfl) le_rfl
    linarith only [le, paid, loss]

/-- Upper bound on the expected positive part using two conditional squares.
The signed terms need only have nonnegative means. -/
theorem expected_charge (p u a b : ι → ℝ) (hp : ∀ i ∈ Q, 0 ≤ p i)
    (ha : 0 ≤ ∑ i ∈ Q, p i * a i) (hb : 0 ≤ ∑ i ∈ Q, p i * b i) :
    max (∑ i ∈ Q, p i * u i) 0 ≤ ∑ i ∈ Q, p i * max (u i + a i) (b i) := by
  apply max_le
  · apply le_trans (le_add_of_nonneg_right ha)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hp i hi)
  · exact hb.trans (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (hp i hi))

end MasterThesis.TrimPacking
