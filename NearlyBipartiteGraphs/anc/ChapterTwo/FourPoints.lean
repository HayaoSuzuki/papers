module
public import ChapterTwo.PowerCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.FourPoints
open Finset Real MasterThesis.PowerCut

variable {ι : Type*}

/-- On one tight cycle let 2*k be the number of cut points, j the
number in the marked set T, and root the event of using the root edge.
When there is a cycle meeting exactly T, hit records a point of T
common to all root pairs in T. -/
lemma count_bound (k j : ℕ) (root hit : Prop) [Decidable root] [Decidable hit]
    (size : j ≤ 4) (hits : j ≤ 2*k) (two : root → k = 1)
    (full : k = 2 → j = 4 → hit) (pair : root → j = 2 → hit) :
    (j : ℝ) + (if root then 1 else 0) ≤
      (k : ℝ) + 1 + (if hit then 1 else 0) := by
  by_cases r : root
  · have K := two r
    by_cases z : hit
    · simp only [r,z,ite_true]; norm_cast; omega
    · have aux : j ≠ 2 := fun j2 => z (pair r j2)
      simp only [r,z,ite_true,ite_false]; norm_cast; omega
  · by_cases z : hit
    · simp only [r,z,ite_true,ite_false]; norm_cast; omega
    · have aux : k ≠ 2 ∨ j ≠ 4 := by
        by_cases K : k = 2
        · exact Or.inr (fun j4 => z (full K j4))
        exact Or.inl K
      simp only [r,z,ite_false]; norm_cast; omega

/-- Average the count bound. If no cycle meets exactly T, set both
events to False. Otherwise the point load is at most the root load. -/
theorem four_points (I : Finset ι) (flow : ι → ℝ) (k j : ι → ℕ)
    (root hit : ι → Prop) [DecidablePred root] [DecidablePred hit]
    (nonneg : ∀ i ∈ I, 0 ≤ flow i) (unit : ∑ i ∈ I, flow i = 1)
    (size : ∀ i ∈ I, j i ≤ 4) (hits : ∀ i ∈ I, j i ≤ 2*k i)
    (two : ∀ i ∈ I, root i → k i = 1)
    (full : ∀ i ∈ I, k i = 2 → j i = 4 → hit i)
    (pair : ∀ i ∈ I, root i → j i = 2 → hit i)
    (load : (∑ i ∈ I, if hit i then flow i else 0) ≤
      ∑ i ∈ I, if root i then flow i else 0) :
    ∑ i ∈ I, flow i * j i ≤ (∑ i ∈ I, flow i * k i) + 1 := by
  have pt (i) (hi : i ∈ I) :=
    mul_le_mul_of_nonneg_left (count_bound (k i) (j i) (root i) (hit i)
      (size i hi) (hits i hi) (two i hi) (full i hi) (pair i hi)) (nonneg i hi)
  have t := sum_le_sum pt
  simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,unit] at t
  linarith only [load,t]

variable {b h c : ℝ}

/-- A bound on each capacity and on each pair controls the power sum
of a whole orientation group. No relation between the group sizes is needed. -/
theorem pair_cap (I : Finset ι) (p : ι → ℝ) (hb : 1 < b)
    (hc : 0 ≤ c) (ch : c ≤ h) (cap : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ h)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i + p j ≤ h+c) :
    ∑ i ∈ I, (p i)^b ≤ h^b + c^b + (max 0 ((∑ i ∈ I, p i)-(h+c)))^b := by
  classical
  have hh := hc.trans ch
  have bp : 0 ≤ b := by linarith
  rcases le_total (∑ i ∈ I, p i) (h+c) with small|large
  · have first := capped I p hb hh cap
    have a := rpow_le_rpow (le_max_left (0:ℝ) ((∑ i ∈ I, p i)-h))
      (max_le hc (by linarith)) bp
    have z := rpow_nonneg (le_max_left (0:ℝ) ((∑ i ∈ I, p i)-(h+c))) b
    linarith only [first,a,z]
  rw [max_eq_right (sub_nonneg.mpr large)]
  by_cases big : ∃ i ∈ I, c ≤ p i
  · obtain ⟨i,hi,lo⟩ := big
    have up := (cap i hi).2
    have rest (j) (hj : j ∈ I.erase i) : 0 ≤ p j ∧ p j ≤ h+c-p i := by
      obtain ⟨ne,hj'⟩ := mem_erase.mp hj
      exact ⟨(cap j hj').1, by linarith [pair i hi j hj' (Ne.symm ne)]⟩
    have bound := capped (I.erase i) p hb (by linarith : 0 ≤ h+c-p i) rest
    have eq := add_sum_erase I p hi
    rw [show (∑ j ∈ I.erase i, p j)-(h+c-p i) = (∑ j ∈ I, p j)-(h+c) by linarith,
      max_eq_right (sub_nonneg.mpr large)] at bound
    have t := spread hb.le hc lo up (by ring : p i + (h+c-p i) = c+h)
    rw [← add_sum_erase I (fun j => (p j)^b) hi]
    linarith only [bound,t]
  have small (j) (hj : j ∈ I) : 0 ≤ p j ∧ p j ≤ c :=
    ⟨(cap j hj).1, le_of_not_ge (fun h => big ⟨j,hj,h⟩)⟩
  rcases le_total ((∑ i ∈ I, p i)-(h+c)) c with short|long
  · have bound := capped_twice I p hb hc small
    rw [max_eq_right (by linarith : 0 ≤ (∑ i ∈ I, p i)-2*c)] at bound
    have t := spread hb.le (sub_nonneg.mpr large) short ch
      (by ring : c + ((∑ i ∈ I, p i)-2*c) = (∑ i ∈ I, p i)-(h+c) + h)
    linarith only [t,bound]
  · let r := (∑ i ∈ I, p i)-(h+c)
    have t := linear I p hb small
    have aux (x : ℝ) (hx : c ≤ x) : c^(b-1)*x ≤ x^b := by
      have nn := hc.trans hx
      have a := mul_le_mul_of_nonneg_right (rpow_le_rpow hc hx (sub_nonneg.mpr hb.le)) nn
      rw [rpow_sub_one' nn (by linarith : b-1 ≠ 0)] at a
      rcases nn.eq_or_lt with z|pos
      · simp [← z, zero_rpow (by linarith : b ≠ 0)]
      rwa [div_mul_cancel₀ _ pos.ne'] at a
    have last := aux r long
    unfold r at last
    linarith only [t,aux h ch,aux c le_rfl,last]

end MasterThesis.FourPoints
