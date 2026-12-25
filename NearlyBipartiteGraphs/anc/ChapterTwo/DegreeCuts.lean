module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.DegreeCuts
open Finset

/-- A partial last vertex provides precisely the desired mass. -/
theorem split_mark {a p w : ℝ} (hp : p ≤ a) (hw : a ≤ p + w) :
    0 ≤ a - p ∧ 0 ≤ w - (a - p) ∧ p + (a - p) = a ∧
      (a - p) + (w - (a - p)) = w := by
  exact ⟨sub_nonneg.mpr hp, by linarith, by ring, by ring⟩

/-- Two independent copies face the same two costs per unit weight. -/
theorem merge_twins {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (rest red blue : ℝ) :
    rest + (x+y) * min red blue ≤ rest + x*red + y*blue := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left red blue) hx
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right red blue) hy
  linarith only [h₁, h₂]

variable {ι : Type*} (I : Finset ι)

/-- The signed marker rows may use either sign. The last draw is fresh. -/
theorem marker_zero (mass mark : ι → ℝ) {a : ℝ}
    (h : ∑ i ∈ I, mass i * mark i = a) (h₁ : ∑ i ∈ I, mass i = 1)
    (coeff : ℝ) :
    (∑ i ∈ I, coeff * (mass i * (mark i - a))) = 0 := by
  rw [← mul_sum]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, h, h₁, one_mul, sub_self, mul_zero]

/-- The wedge and two disjoint edges contribute the second moment
and the square of the first moment, respectively. -/
theorem degree_moment (x d : ι → ℝ) {D : ℝ}
    (mass : ∑ i ∈ I, x i = 1) (mean : ∑ i ∈ I, x i * d i = D) :
    (∑ i ∈ I, x i * d i ^ 2) - D ^ 2 + (D - 11/40) * (D - 11/40) / 3 =
    (∑ i ∈ I, x i * (d i - D)^2) + (D - 11/40)^2 / 3 := by
  have exp : (∑ i ∈ I, x i * (d i - D)^2) =
      (∑ i ∈ I, x i * d i ^ 2) - (∑ i ∈ I, x i * d i) * (2*D) +
      (∑ i ∈ I, x i) * D^2 := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [exp, mass, mean]
  ring

theorem restore_edges {cut deleted : ℝ} (hc : cut < 3999/100000)
    (hd : deleted ≤ 1/100000) : cut + deleted < 1/25 := by
  linarith only [hc, hd]

/-- If every cover of the edges in the union must leave less than
463/1000, a small cover is impossible. -/
theorem cover_bound {u v common cover remaining : ℝ}
    (size : u + v - common - cover ≤ remaining)
    (small : remaining < 463/1000) :
    u + v - common - 463/1000 < cover := by
  linarith only [size, small]

/-- At a maximum of the normalized minimum cost, reducing one weight by t
and restoring it at cost at most t*d/2 forces d ≥ 4*B. -/
theorem min_degree {B d w : ℝ} (pos : 0 < B) (hw : 0 < w)
    (lower : ∀ t : ℝ, 0 < t → t < w → B ≤ B*(1-t)^2 + t*d/2) :
    4*B ≤ d := by
  by_contra! bad
  let t := min (w/2) ((4*B-d)/(4*B))
  have ht : 0 < t :=
    lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have tw : t < w := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hi : t * (4*B) ≤ 4*B-d :=
    (le_div_iff₀ (by linarith : 0 < 4*B)).mp (min_le_right _ _)
  have gap : B*t - 2*B + d/2 < 0 := by linarith only [hi, bad]
  linarith only [lower t ht tw, mul_neg_of_pos_of_neg ht gap]

end MasterThesis.DegreeCuts
