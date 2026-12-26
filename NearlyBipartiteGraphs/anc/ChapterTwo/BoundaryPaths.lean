module

public import ChapterTwo.ExteriorWeights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace MasterThesis.BoundaryPaths
open MasterThesis.ExteriorWeights Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)

def mass (u v : V) := x u * x v * entry G u v

def density := ∑ u, x u * degree G x u

def spent := ∑ u, ∑ v, mass G x u v *
  ((degree G x u + degree G x v) * (2 - (degree G x u + degree G x v)))

def outside (u v i : V) := 1 - entry G u i - entry G v i

/-- Half the weight crossing the boundary of an ordered edge's two neighborhoods. -/
def charge (u v : V) := ∑ i, ∑ j, mass G x i j *
  outside G u v i * (1 - outside G u v j) / 2

/-- Exterior endpoint i, inner vertex j, then the last edge u,v. -/
def path (u v : V) := ∑ i, ∑ j, mass G x i j * outside G u v i * entry G u j

omit [Fintype V] in
theorem mass_symm (u v : V) : mass G x u v = mass G x v u := by
  unfold mass
  rw [entry_symm G u v, mul_comm (x u)]

theorem row (u : V) : ∑ v, mass G x u v = x u * degree G x u := by
  simp only [mass, degree, mul_sum, mul_assoc]

theorem twice_charge (u v : V) : 2 * charge G x u v = path G x u v + path G x v u := by
  simp only [charge, path, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold outside
  ring

theorem directions :
    ∑ u, ∑ v, mass G x u v * charge G x u v =
      ∑ u, ∑ v, mass G x u v * path G x u v := by
  let f := fun u v => mass G x u v * path G x u v
  have h : ∀ u v, 2 * (mass G x u v * charge G x u v) = f u v + f v u := by
    intro u v
    dsimp only [f]
    rw [mul_left_comm, twice_charge, mul_add, mass_symm G x v u]
  have q : (∑ u, ∑ v, f v u) = ∑ u, ∑ v, f u v := sum_comm
  have t : 2 * (∑ u, ∑ v, mass G x u v * charge G x u v) =
      (∑ u, ∑ v, f u v) + ∑ u, ∑ v, f u v := by
    simp only [mul_sum, h, sum_add_distrib, q]
  change _ = ∑ u, ∑ v, f u v
  linarith only [t]

/-- Both endpoints contribute the same degree moment. -/
theorem moment (f : V → ℝ) :
    ∑ u, ∑ v, mass G x u v * (f u + f v) =
      2 * ∑ u, x u * degree G x u * f u := by
  have h : ∀ u, ∑ v, mass G x u v * f v = ∑ v, mass G x v u * f v :=
    fun u => sum_congr rfl fun v _ => by rw [mass_symm G x u v]
  simp only [mul_add, sum_add_distrib, h]
  rw [sum_comm (f := fun u v => mass G x v u * f v)]
  simp only [← sum_mul, row, two_mul]

theorem spent_identity :
    spent G x = 4 * (∑ u, x u * degree G x u * (degree G x u * (1 - degree G x u))) +
      ∑ u, ∑ v, mass G x u v * (degree G x u - degree G x v)^2 := by
  rw [show (4:ℝ) = 2 * 2 by norm_num, mul_assoc, ← moment G x (fun u =>
    degree G x u * (1 - degree G x u))]
  simp only [spent, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

omit [Fintype V] in
theorem mass_nonneg (hx : ∀ i, 0 ≤ x i) (u v : V) : 0 ≤ mass G x u v := by
  unfold mass entry
  split <;> simp [mul_nonneg (hx u) (hx v)]

private theorem tangent {d : ℝ} (hi : d ≤ 463/1000) :
    4*d*(d*(1-d)) ≥ 4*(2486/10000)^2*(1-2486/10000) +
       4*(2486/10000)*(2-3*(2486/10000))*(d-2486/10000) := by
  have h : 0 ≤ 1-2*(2486/10000)-d := by linarith
  linarith only [mul_nonneg (sq_nonneg (d-2486/10000)) h]

theorem spent_lower (hx : ∀ i, 0 ≤ x i) (norm : ∑ i, x i = 1)
    (lo : 2486/10000 ≤ density G x) (hi : ∀ i, degree G x i ≤ 463/1000) :
    747/1000 * density G x < spent G x := by
  let a : ℝ := 4*(2486/10000)^2*(1-2486/10000)
  let b : ℝ := 4*(2486/10000)*(2-3*(2486/10000))
  have h : (∑ i, ((a-b*(2486/10000))*x i + b*(x i * degree G x i))) ≤
      4 * ∑ i, x i * degree G x i * (degree G x i * (1-degree G x i)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold a b
    linarith only [mul_le_mul_of_nonneg_left (tangent (hi i)) (hx i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, norm] at h
  rw [spent_identity]
  refine lt_add_of_lt_of_nonneg ?_ (sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (mass_nonneg G x hx u v) (sq_nonneg _))
  apply lt_of_lt_of_le _ h
  unfold a b density at *
  linarith only [lo]

/-- Consequences of the signed integer bound on the induced path density.
The last term rules out the former average trigger for a recursive reduction. -/
theorem boundary_gap {P S D b : ℝ} (hd : 2486/10000 ≤ D)
    (hs : 747/1000*D < S) (cert : 9/200*S < P) (hb : b ≤ 2/47) :
    1/120 < P ∧ 9/20000 < P - b*S ∧ 1/100000 + D*(b-1/25) < P - S/25 := by
  have d : 0 ≤ D := by linarith
  have s : 0 ≤ S := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · linarith only [hd, hs, cert, mul_le_mul_of_nonneg_right hb s]
  · linarith only [hd, hs, cert, mul_le_mul_of_nonneg_left hb d]

end MasterThesis.BoundaryPaths
