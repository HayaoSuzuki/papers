module

public import ChapterTwo.FirstHitGain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.RootRecoloring

open Finset
variable {T R J : Type*}

/-- Average over which pair of positions supplies the first edge.
A pair's contribution can include an arbitrary cost depending on the sample. -/
theorem random_pair (I : Finset T) (P : Finset J) (p f : T → ℝ) (edge : T → J → ℝ)
    (n : ℝ) :
    ∑ i ∈ I, p i * ((∑ j ∈ P, edge i j) / n) * f i =
      (∑ j ∈ P, ∑ i ∈ I, p i * edge i j * f i) / n := by
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, ← mul_sum]
  ring

/-- A cut of minimum cost among the available orders and rules is
no worse than their weighted mean. -/
theorem minimum (I : Finset R) (w c : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (pos : 0 < ∑ i ∈ I, w i) {m : ℝ} (least : ∀ i ∈ I, m ≤ c i) :
    m ≤ (∑ i ∈ I, w i * c i) / ∑ i ∈ I, w i := by
  rw [le_div_iff₀ pos, mul_comm, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (least i hi) (hw i hi)

/-- The weights here include division by 7! and by the certificate scale. -/
theorem excess (I : Finset R) (w c : R → ℝ) {b : ℝ} (pos : 0 < ∑ i ∈ I, w i) :
    ∑ i ∈ I, w i * (c i-b) =
      (∑ i ∈ I, w i) * ((∑ i ∈ I, w i * c i) / (∑ i ∈ I, w i) - b) := by
  rw [mul_sub, mul_div_cancel₀ _ pos.ne', sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Compare total excess with the law biased by the fraction h of
pairs spanning edges. The unweighted certificate mass at sample i is W i. -/
theorem coverage (I : Finset T) (p h W c : T → ℝ) (b : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (cover : ∀ i ∈ I, 2*h i ≤ W i)
    (lo : ∀ i ∈ I, b ≤ c i) :
    2 * (∑ i ∈ I, p i * h i * c i) - 2*b * (∑ i ∈ I, p i * h i) ≤
      ∑ i ∈ I, p i * (W i * (c i - b)) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (cover i hi) (sub_nonneg.mpr (lo i hi))) (hp i hi)
  linarith only [h₁]

/-- Convert the verified nine-position score to a bound on the expected
cost of any pointwise improvement a of the table rule c. -/
theorem saving (I : Finset T) (p h W c a : T → ℝ) {D C b : ℝ}
    (hp : ∀ i ∈ I, 0 ≤ p i) (hh : ∀ i ∈ I, 0 ≤ h i)
    (cover : ∀ i ∈ I, 2*h i ≤ W i) (lo : ∀ i ∈ I, b ≤ c i)
    (ha : ∀ i ∈ I, a i ≤ c i) (hd : 0 < D) (mass : ∑ i ∈ I, p i * h i = D)
    (score : ∑ i ∈ I, p i * (W i * (c i - b)) < D^2/2-C-(2*b+11/1000)*D) :
    (∑ i ∈ I, p i * h i * a i) / D < D/4-C/(2*D)-11/2000 := by
  have bound := (coverage I p h W c b hp cover lo).trans_lt score
  rw [mass] at bound
  have better : ∑ i ∈ I, p i * h i * a i ≤ ∑ i ∈ I, p i * h i * c i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (mul_nonneg (hp i hi) (hh i hi))
  apply (div_lt_iff₀ hd).mpr
  rw [show (D/4-C/(2*D)-11/2000)*D = D^2/4-C/2-11*D/2000 by field_simp]
  linarith only [better,bound]

end MasterThesis.RootRecoloring
