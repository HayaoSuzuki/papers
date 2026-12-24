module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.FourColors
open Finset

/-- Products of the three entries in an ordered triple factor after summation. -/
theorem cube {ι : Type*} (I : Finset ι) (x f g : ι → ℝ) :
    (∑ u ∈ I, x u*f u*g u)^3 =
    ∑ u ∈ I, ∑ v ∈ I, ∑ w ∈ I, x u*x v*x w*(f u*f v*f w)*(g u*g v*g w) := by
  rw [pow_succ, sq, sum_mul]
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => sum_congr rfl (fun w _ => ?_)))
  ring

/-- A comparison on the three possible classes of intermediate vertices. -/
theorem off_diag (a b c : ℝ) :
    (a*b+b*c+c*a)/3 ≤ ((a+b+c)/3)^2 := by
  nlinarith only [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

/-- The comparison used when the middle vertex has only two available classes. -/
theorem path_average (a b : ℝ) : ((a+b)/2)^2 ≤ (a^2+b^2)/2 := by
  nlinarith only [sq_nonneg (a-b)]

theorem projection {ι : Type*} (I : Finset ι) (x f g : ι → ℝ)
    (positive : ∀ i ∈ I, 0 ≤ x i) :
    2*(∑ i ∈ I, x i*(f i*g i))/540 - (∑ i ∈ I, x i*g i^2)/540^2 ≤
      ∑ i ∈ I, x i*f i^2 := by
  have term (i) (hi : i ∈ I) :
      (2/540)*(x i*(f i*g i)) - (1/540^2)*(x i*g i^2) ≤ x i*f i^2 := by
    nlinarith only [mul_nonneg (positive i hi) (sq_nonneg (f i - g i/540))]
  have h := sum_le_sum term
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  linarith only [h]

theorem triple_weight {e : ℝ} (he : e = 0 ∨ e = 1 ∨ e = 2) :
    (3-11*e+29*(e*(e-1)/2))^2 = 9+55*e-19*(e*(e-1)/2) := by
  rcases he with h|h|h <;> rw [h] <;> norm_num

/-- Cubic minorant after symmetrizing the two orders of the roots. -/
theorem minorant {t d : ℝ} (top : t ≤ 1+d) (hd : d ≤ 7/3) :
    1+d-2*t + (2*t-1-d)*(t-1/12-d)^2/(1-1/12)^2 ≤ max 0 (1+d-2*t) := by
  rw [show ((1:ℝ)-1/12)^2 = 121/144 by norm_num, div_div_eq_mul_div]
  by_cases h : 2*t ≤ 1+d
  · have h' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg (t-1/12-d))
    apply le_trans _ (le_max_right 0 _)
    linarith only [h']
  · have h' := mul_nonneg (show 0 ≤ 2*t-(1+d) by linarith)
      (mul_nonneg (show 0 ≤ (1-1/12)-(t-1/12-d) by linarith)
        (show 0 ≤ (1-1/12)+(t-1/12-d) by linarith))
    apply le_trans _ (le_max_left 0 _)
    linarith only [h']

theorem expansion (p t d : ℝ) :
    (2*t-1-d)*(t-1/12-d)^2 =
      2*(t-p-2*p*d)^3 + (6*p-4/3)*t^2 + (13/72-6*p^2)*t + 2*p^3-1/144 +
      d*((12*p-5)*t^2+(5/2-24*p^2)*t+12*p^3-25/144) +
      d^2*((4-24*p^2)*t+24*p^3-7/6+(16*p^3-1)*d) := by
  ring

/-- The coefficient of the quadratic remainder is affine on a triangle. -/
theorem remainder {p t d : ℝ} (lo : 3/10 ≤ p) (hi : p ≤ 2/3)
    (low : 0 ≤ t) (top : t ≤ 1+d) (hd : p*(1+d) ≤ 1) :
    -5 ≤ (4-24*p^2)*t+24*p^3-7/6+(16*p^3-1)*d := by
  have hp : 0 < p := by linarith
  have p3 := pow_nonneg hp.le 3
  have u : 0 ≤ 1+d-t := by linarith
  have z := mul_nonneg (show 0 ≤ 1-p*(1+d) by linarith) (show 0 ≤ 29/6+8*p^3 by linarith)
  have n := mul_nonneg low (show 0 ≤ 3-9*p+29*p/6 by linarith)
  have j := mul_nonneg hp.le (mul_nonneg (show 0 ≤ 1+d by linarith) p3)
  have s := mul_nonneg (mul_nonneg u (sq_nonneg p)) hp.le
  have k := mul_nonneg low (mul_nonneg hp.le (sq_nonneg (4*p-3)))
  linarith only [z, n, j, s, k, mul_nonneg u (show 0 ≤ 29*p/6-1 by linarith)]

theorem absorb {k b H : ℝ} (hk : 0 < k) :
    b*H ≤ k*H^2+b^2/(4*k) := by
  field_simp
  linarith only [sq_nonneg (2*k*H-b)]

theorem variance_product (u v : ℝ) : u*v ≤ u^2/72+18*v^2 := by
  linarith only [sq_nonneg (u-36*v)]

/-- The third moment of the Gram entries is a sum of squares. -/
theorem gram_cube {ι κ : Type*} (I : Finset ι) (J : Finset κ) (x : ι → ℝ)
    (y : κ → ℝ) (f : ι → κ → ℝ) :
    (∑ r ∈ I, ∑ s ∈ I, x r*x s*(∑ u ∈ J, y u*f r u*f s u)^3) =
    ∑ u ∈ J, ∑ v ∈ J, ∑ w ∈ J, y u*y v*y w*(∑ r ∈ I, x r*f r u*f r v*f r w)^2 := by
  let B := fun r s u v w => x r*x s*(y u*y v*y w*(f r u*f r v*f r w)*(f s u*f s v*f s w))
  have move (r : ι) :
      (∑ s ∈ I, ∑ u ∈ J, ∑ v ∈ J, ∑ w ∈ J, B r s u v w) =
      ∑ u ∈ J, ∑ v ∈ J, ∑ w ∈ J, ∑ s ∈ I, B r s u v w := by
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => ?_)
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  simp only [cube, mul_sum]
  change (∑ r ∈ I, ∑ s ∈ I, ∑ u ∈ J, ∑ v ∈ J, ∑ w ∈ J, B r s u v w) = _
  simp only [move]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun w _ => ?_)
  rw [sq, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ => ?_))
  dsimp [B]
  ring

/-- Cauchy--Schwarz uses the factor 2/3 on each term containing eta. -/
theorem edge_error {p S Z : ℝ} (lo : 0 ≤ p) (hi : p ≤ 2/3)
    (le : S ≤ Z) (nonneg : 0 ≤ Z) :
    2*p*(2*p/3)*S + (2*p+p^2)*(2*Z/3) ≤ 2*Z := by
  have b : 2*p*(2*p/3) + (2*p+p^2)*(2/3) ≤ 2 := by
    nlinarith only [hi, mul_nonneg lo (sub_nonneg.mpr hi)]
  linarith only [mul_le_mul_of_nonneg_right b nonneg,
    mul_le_mul_of_nonneg_left le (sq_nonneg p)]

theorem path_error {p V S Z : ℝ} (lo : 0 ≤ p)
    (le : S ≤ Z) (nonneg : 0 ≤ S) :
    -(5*p/3)*V-3*Z ≤ 4*(2*p/3)*(S-V/3)-p*(S/3+V/9)-2*Z-2/3*(p*V+Z) := by
  linarith only [mul_nonneg lo nonneg, le, nonneg]

/-- Combine the constant, edge and path projections on a triple. -/
theorem test_score {p V Z M c edge path : ℝ}
    (constant : -Z ≤ c) (single : edge ≤ 2*Z)
    (pair : 4/9*p^3*(2*p^2-M-13*V/4)-3*p^2*Z ≤ path) :
    116/3*p^3*(2*p^2-M-13*V/4)-(69+261*p^2)*Z ≤ c*3-33*edge+87*path := by
  linarith only [constant, single, pair]

theorem third {p V Z m H score norm G : ℝ} (pos : 0 < p)
    (test : 116/3*p^3*(2*p^2-(m+H)-13*V/4)-(69+261*p^2)*Z ≤ score)
    (square : norm ≤ 9+110*p-76*p^2/3)
    (proj : 2*score/540 - norm/540^2 ≤ p^3*G) :
    58/405*(2*p^2-m-13*V/4)-(9+110*p-76*p^2/3)/(540^2*p^3) -
      58/405*H - (69+261*p^2)/(270*p^3)*Z ≤ G := by
  field_simp
  linarith only [test, square, proj]

theorem finish {B V S : ℝ} (cap : V+100*S ≤ 1/5000)
    (cost : B ≤ 3987/100000+5/8*(V+100*S)) :
    B ≤ 7999/200000 ∧ B < 1/25 := by
  constructor <;> linarith

end MasterThesis.FourColors
