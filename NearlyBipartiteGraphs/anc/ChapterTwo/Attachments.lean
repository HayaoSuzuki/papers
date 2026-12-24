module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.Attachments
open Finset

/-- Endpoints with the same preferred class have disjoint neighborhoods there. -/
theorem missing {p q : ℝ} (disjoint : p+q ≤ 1/3) :
    1 ≤ 3*((1/3-p)+(1/3-q)) := by
  linarith

/-- The degree estimate when the two cuts are mixed with probability A.
Here c = (1+2A)/6 and the missing mass m lies in [0,1/3]. -/
theorem local_bound {A r c d m : ℝ} (pos : 0 < A) (size : 0 < r)
    (deficit : 0 ≤ m) (cap : m ≤ 1/3) (eq : 6*c = 1+2*A) :
    c*d - A*d^2/r + 2*(1-A)*m*d ≤
      c^2*r/(4*A) + (1-A)*r/(2*A)*m := by
  have square : c*d - A*d^2/r + 2*(1-A)*m*d ≤
      (c+2*(1-A)*m)^2*r/(4*A) := by
    field_simp
    linarith only [sq_nonneg (2*A*d-(c+2*(1-A)*m)*r)]
  refine square.trans ?_
  have h := mul_nonneg (sq_nonneg (1-A))
    (mul_nonneg deficit (show 0 ≤ 1-3*m by linarith))
  field_simp
  nlinarith only [h, congrArg (fun x : ℝ => x*(1-A)*m) eq]

/-- Sum the pointwise bounds using the actual degree at each outside vertex. -/
theorem sum_budget {ι : Type*} (I : Finset ι) (x d m : ι → ℝ)
    {A r c J S H U : ℝ} (pos : 0 < A) (size : 0 < r)
    (eq : 6*c = 1+2*A) (nonneg : ∀ v ∈ I, 0 ≤ x v)
    (range : ∀ v ∈ I, 0 ≤ m v ∧ m v ≤ 1/3)
    (total : ∑ v ∈ I, x v = r)
    (degrees : ∑ v ∈ I, x v*d v = 2*J)
    (second : ∑ v ∈ I, x v*d v^2 = S)
    (prod : ∑ v ∈ I, x v*(m v*d v) = H)
    (gap : ∑ v ∈ I, x v*m v = U) :
    2*c*J - (A/r)*S + 2*(1-A)*H ≤ c^2*r/(4*A)*r + (1-A)*r/(2*A)*U := by
  have term (v) (hv : v ∈ I) : c*(x v*d v) - (A/r)*(x v*d v^2) +
      2*(1-A)*(x v*(m v*d v)) ≤ c^2*r/(4*A)*x v + (1-A)*r/(2*A)*(x v*m v) := by
    have h := mul_le_mul_of_nonneg_left
      (local_bound (d := d v) pos size (range v hv).1 (range v hv).2 eq) (nonneg v hv)
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have s := sum_le_sum term
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum, ← mul_sum, degrees, second, prod, total, gap] at s
  linarith only [s]

/-- C is the mean cost for monochromatic classes in the core and R the
mean for recolorings. The costs are in units of squared core mass. -/
theorem mix {B C R U Q J K S H A r c b t : ℝ}
    (pos : 0 < A) (le : A ≤ 1) (eq : 6*c = 1+2*A)
    (fixed : B ≤ C + 2*Q/3 + J/3 + 2*K/3)
    (root : B ≤ R + (r/3-U+Q)/2 + J-S/r) (charge : K ≤ 3*H)
    (core : (1-A)*C + A*R ≤ b+t)
    (budget : 2*c*J - (A/r)*S + 2*(1-A)*H ≤ c^2*r/(4*A)*r + (1-A)*r/(2*A)*U) :
    B ≤ b+t + A*r/6 + c^2*r/(4*A)*r + (2/3-A/6)*Q -
      (A/2-(1-A)*r/(2*A))*U := by
  have h := mul_le_mul_of_nonneg_left fixed (sub_nonneg.mpr le)
  have k := mul_le_mul_of_nonneg_left root pos.le
  have z := mul_le_mul_of_nonneg_left charge (sub_nonneg.mpr le)
  have m := congrArg (fun w : ℝ => w*J) eq
  simp only [div_eq_mul_inv _ r] at k budget
  linarith only [h, k, z, m, core, budget]

theorem small {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1/5) :
    1999/50000 + (23/50)*r/6 + (32/575)*r^2 ≤ (1+r)^2/25 - 1/50000 ∧
    3/128*(2/3-(23/50)/6) ≤ (23/50)/2 - (27/46)*r := by
  constructor <;> nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]

theorem large {r : ℝ} (lo : 1/5 ≤ r) (hi : r ≤ 1/3) :
    201/5000 + (4/9)*r/6 + (289/5184)*r^2 ≤ (1+r)^2/25 - 1/50000 ∧
    3/128*(2/3-(4/9)/6) ≤ (4/9)/2 - (5/8)*r := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem restore {B b t U Q eta gamma r : ℝ}
    (nonneg : 0 ≤ U) (rate : 0 ≤ eta) (cap : eta ≤ 3/5)
    (saving : 3/128*eta ≤ gamma)
    (cost : B ≤ b + t + eta*Q - gamma*U)
    (base : b ≤ (1+r)^2/25 - 1/50000)
    (error : t + 3/5*max 0 (Q-3/128*U) ≤ 1/50000) :
    B ≤ (1+r)^2/25 := by
  have h := mul_le_mul (le_max_right 0 (Q-3/128*U)) cap rate (le_max_left _ _)
  linarith only [cost, base, error, h, mul_le_mul_of_nonneg_right saving nonneg]

/-- The density argument after completing three matched pairs of classes. -/
theorem completion {B M W : ℝ} (density : M ≤ 3197/20000)
    (cross : 797/20000 ≤ W) (lift : 3*B ≤ M-W) : B ≤ 1/25 := by
  linarith

theorem interval {r : ℝ} (lo : 1/5 ≤ r) (hi : r ≤ 6) :
    797/20000*(1+r)^2 ≤ r/3 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

end MasterThesis.Attachments
