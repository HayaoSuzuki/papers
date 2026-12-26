module

public import ChapterTwo.ExteriorWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace MasterThesis.ColorWalks

open Finset MasterThesis.ExteriorWeights

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    {I : Type*} [Fintype I] [DecidableEq I] (c : V → I)

/-- Weighted degree from a vertex into a specified color. -/
def into (v : V) (j : I) :=
  ∑ u, if c u = j then x u * entry G v u else 0

theorem sum_into (v : V) : ∑ j, into G x c v j = degree G x v := by
  unfold into degree
  rw [sum_comm]
  simp

omit [Fintype I] in
theorem own (proper : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) (v : V) :
    into G x c v (c v) = 0 := by
  apply sum_eq_zero
  intro u _
  by_cases h : G.Adj v u
  · simp [Ne.symm (proper h)]
  · simp [entry, h]

/-- Both endpoints are drawn independently, so backtracks are included. -/
def same (v : V) :=
  ∑ u, ∑ w, if c u = c w then
    (x u * entry G v u) * (x w * entry G v w) else 0

theorem count_same (v : V) : ∑ j, (into G x c v j)^2 = same G x c v := by
  simp only [pow_two, into, same, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [sum_ite_eq, mem_univ, ite_true, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : c w = c u
  · simp [h]
  · simp [h, Ne.symm h]

theorem count_all (v : V) : degree G x v ^ 2 =
    ∑ u, ∑ w, (x u * entry G v u) * (x w * entry G v w) := by
  unfold degree
  rw [pow_two, sum_mul]
  simp only [mul_sum]

/-- Center the degree vector on the colors different from the vertex's own color. -/
def deviation (v : V) (a : ℝ) :=
  ∑ j, if c v = j then 0 else (into G x c v j - a)^2

theorem shift (proper : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) (v : V) (a : ℝ) :
    deviation G x c v a =
      same G x c v - 2 * a * degree G x v + (Fintype.card I - 1 : ℝ) * a^2 := by
  have expand (j : I) :
      (if c v = j then 0 else (into G x c v j - a)^2) =
        (into G x c v j)^2 - 2 * a * into G x c v j + a^2 -
          (if c v = j then a^2 else 0) := by
    by_cases h : c v = j
    · subst j
      simp [own G x c proper v]
    · simp only [h, ite_false]
      ring
  simp only [deviation, expand, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_into, count_same, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
    mem_univ, ite_true]
  ring

theorem center (proper : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    {k : ℝ} (hk : 0 < k) (sz : (Fintype.card I : ℝ) = k + 1) (v : V) :
    deviation G x c v (degree G x v / k) =
      same G x c v - degree G x v ^ 2 / k := by
  rw [shift G x c proper, sz]
  field_simp
  ring

theorem weighted_center (proper : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    {k : ℝ} (hk : 0 < k) (sz : (Fintype.card I : ℝ) = k + 1) :
    ∑ v, x v * deviation G x c v (degree G x v / k) =
      (∑ v, x v * same G x c v) - (∑ v, x v * degree G x v ^ 2) / k := by
  simp only [center G x c proper hk sz, mul_sub, sum_sub_distrib, ← mul_div_assoc]
  simp only [div_eq_mul_inv, sum_mul]

theorem four_tests {C W J : ℝ} (j : J = C - W / 3)
    (first : -(3 * J) < -(3/1000))
    (low : -(3 * J) + W/20 < 0) (high : 3 * J - 43*W/50 < 0) :
    1/1000 < J ∧ 7*W/20 < C ∧ C < 31*W/50 := by
  constructor
  · linarith
  constructor <;> linarith

theorem equal_classes {V S J : ℝ} (rel : V - S = 16*J/3)
    (test : V - S ≤ 2/375) : J ≤ 1/1000 := by
  linarith

theorem five_test {D J : ℝ} (h : -(4*J) + (2/25)*(D-131/500) < -(1/25000)) :
    D < 523/2000+50*J := by
  linarith

omit [Fintype I] in
theorem into_nonneg (hx : ∀ v, 0 ≤ x v) (v : V) (j : I) :
    0 ≤ into G x c v j := by
  apply sum_nonneg
  intro u _
  split
  · apply mul_nonneg (hx u)
    unfold entry
    split <;> norm_num
  · exact le_rfl

/-- The change of sampling law divides the contribution at v by its degree. -/
theorem partner_bound (hx : ∀ v, 0 ≤ x v) (v : V) (h : ℝ)
    (hd : 0 < degree G x v)
    (hh : ∀ i, 2 * into G x c v i - degree G x v ≤ h) :
    same G x c v / degree G x v ≤ (degree G x v + h) / 2 := by
  apply (div_le_iff₀ hd).2
  rw [← count_same]
  calc
    _ ≤ ∑ i, ((degree G x v + h) / 2) * into G x c v i := by
      apply sum_le_sum
      intro i _
      rw [pow_two]
      apply mul_le_mul_of_nonneg_right _ (into_nonneg G x c hx v i)
      linarith [hh i]
    _ = _ := by rw [← mul_sum, sum_into]

theorem partner_average {B D S T : ℝ} (pair : 6*B + S ≤ D)
    (localSum : T ≤ (D+S)/2) : T ≤ D - 3*B := by
  linarith

theorem restored {B B' m : ℝ} (repair : B ≤ B' + m)
    (budget : m ≤ 1/100000) (test : B' < 3999/100000) : B < 1/25 := by
  linarith

end MasterThesis.ColorWalks
