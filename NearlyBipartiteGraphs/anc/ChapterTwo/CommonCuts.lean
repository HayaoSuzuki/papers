module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.CommonCuts
open Finset

variable {ι κ : Type*}

/-- After the roots are fixed, the two extensions and the last probe are
independent. The two extensions use the same distribution. -/
theorem square_probe (I : Finset ι) (J : Finset κ)
    (w f : ι → ℝ) (x g : κ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ J, (w i*f i)*(w j*f j)*(x k*g k)) =
      (∑ i ∈ I, w i*f i)^2 * (∑ k ∈ J, x k*g k) := by
  simp only [← mul_sum, ← sum_mul, sq]

/-- The last vertex measures the difference between the codegree and
one sixth of the sum of the two degrees. -/
theorem relative_probe (I : Finset ι) (x a b : ι → ℝ) :
    (∑ i ∈ I, x i * (a i*b i - (a i+b i)/6)) =
      (∑ i ∈ I, x i * (a i*b i)) -
        ((∑ i ∈ I, x i * a i) + (∑ i ∈ I, x i * b i))/6 := by
  simp only [mul_sub, mul_div_assoc', mul_add, sum_sub_distrib]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]

/-- Symmetrizing the score on a prefix orbit preserves its conditional
mean because the labels have equal probability. -/
theorem orbit_bound (I : Finset ι) (s : ι → ℝ) {mass : ℝ}
    (hm : 0 ≤ mass) (cap : ∑ i ∈ I, s i ≤ ∑ _i ∈ I, (1 : ℝ)) :
    ∑ i ∈ I, mass * s i ≤ ∑ _i ∈ I, mass := by
  simpa only [mul_sum, mul_one] using mul_le_mul_of_nonneg_left cap hm

/-- A signed score with conditional mean in [0,1] charges at most the
positive deficit. The sum ranges over ordered nonedges. -/
theorem deficit_bound (I : Finset ι) (m z t c : ι → ℝ)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ 1) :
    -(∑ i ∈ I, m i * max 0 (t i - c i)) ≤
      ∑ i ∈ I, m i * (z i * (c i - t i)) := by
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (hm i hi)
  have h := mul_le_mul_of_nonneg_left (le_max_right 0 (t i - c i)) (hz i hi).1
  have k := mul_le_mul_of_nonneg_right (hz i hi).2 (le_max_left 0 (t i - c i))
  linarith only [h, k]

theorem certificate {U E extra loss margin : ℝ}
    (upper : E + extra ≤ U) (strict : U < -margin)
    (other : 0 ≤ extra) (bound : -loss ≤ E) : margin < loss := by
  linarith

theorem overlap {u v c : ℝ} : (u+v)/6 ≤ c ↔ u+v-c ≤ 5*c := by
  constructor <;> intro h <;> linarith

theorem many_pairs {loss mass : ℝ}
    (gap : 1/800000 < loss) (bound : loss ≤ (463/3000)*mass) :
    1/125000 < mass := by linarith

/-- In the source-sink cut, excluded vertices pay their price and
retained internal edges pay twice their edge mass. -/
theorem cut_identity (M J selected internal : ℝ) :
    M - J + (J - selected + 2*internal) = M - selected + 2*internal := by
  ring

theorem marker_flow {total union flow chosen : ℝ}
    (cut : chosen = union - flow)
    (small : chosen < 10/27*total - 46/10000000) :
    union - 10/27*total + 46/10000000 < flow := by linarith

/-- Weak overlap forces large total capacity on the three-edge paths.
The flow bound and the cut identity are supplied by the network. -/
theorem path_flow {u v c J F M B paths : ℝ}
    (hu : 27/100 ≤ u) (hv : 27/100 ≤ v) (weak : c < (u+v)/6)
    (degree : 27/100*(u+v-c) ≤ J) (density : M ≤ 3197/20000)
    (cost : B ≤ M-J+F) (bad : 1/25 < B) (capacity : F ≤ 2*paths) :
    33/20000 < F ∧ 33/40000 < paths := by
  constructor <;> linarith

end MasterThesis.CommonCuts
