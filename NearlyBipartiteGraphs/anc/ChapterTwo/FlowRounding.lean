module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.FlowRounding
open Finset Real

/-- One tangent works for the two choices of c, k, H in Theorem 10.
The argument s is the square of the surviving vertex mass. -/
theorem tangent {c k H s Q P : ℝ} (hk : 0 ≤ k) (hH : 0 < H) (hs : 0 < s)
    (hq : 0 < Q) (hp : 0 < P) :
    Q*(c+k*log (s/(H*Q))) ≤ (c-k+k*log (1/(H*P)))*Q+k*P*s := by
  have pos : 0 < P*s/Q := by positivity
  have h := log_le_sub_one_of_pos pos
  have id : s/(H*Q) = 1/(H*P) * (P*s/Q) := by field_simp
  have cost := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub,mul_div_cancel₀ _ hq.ne'] at cost
  rw [id, log_mul (by positivity) pos.ne']
  linarith only [mul_le_mul_of_nonneg_left cost hk]

theorem cut_expansion {a P R b B E : ℝ}
    (bad : a*P+R < B)
    (split : B ≤ a*P+R*(b^2+(1-b)^2)+E/2) :
    4*R*b*(1-b) < E := by linarith

/-- Applies to an ordinary bipartite ball (V = 0) or to a metric
ball with interval mass V and half the boundary point capacity v. -/
theorem ball_expansion {a P R b B V v : ℝ}
    (bad : a*P+R < B)
    (split : B ≤ v+a*(P-V)+R*(1-b)^2) :
    a*V+R*b*(2-b) < v := by linarith

theorem neighborhood_mass {m x R : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ R) (small : R ≤ 6/125)
    (size : m ≤ 1) (ball : x+2*R*(2-x) ≤ m) : 7*R ≤ m*(2-m) := by
  have h : 4*R ≤ m := by nlinarith
  have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-m-4*R by linarith)
  nlinarith

theorem neighborhood_contradiction {L P a : ℝ} (hp : 0 < P) (small : P ≤ 1/25)
    (value : L = log (1/P)) (slope : a = (4+6*L)/5)
    (growth : 7*(6/5)^2*P*(exp (a-2)-1) ≤ a) : False := by
  have hL : 0 ≤ L :=
    value.symm ▸ log_nonneg (show 1 ≤ 1/P by field_simp; linarith)
  have h : 3/5 < exp (-(1/2)) := by
    rw [exp_neg,lt_inv_comm₀ (by norm_num) (exp_pos _)]
    have eq : exp (1/2)^2 = exp 1 := by
      rw [sq,← exp_add]
      norm_num
    nlinarith [exp_one_lt_d9]
  have low : 3/5*(3/10+L/5) ≤ P*exp (a-2) := by
    have id : P = exp (-L) := by
      rw [value,exp_neg,exp_log (by positivity)]
      simp
    rw [id, ← exp_add, show -L+(a-2) = -(1/2)+(L/5-7/10) by linarith, exp_add]
    exact mul_le_mul h.le (by linarith [add_one_le_exp (L/5-7/10)])
      (by linarith) (exp_pos _).le
  linarith only [small,low,growth,slope,hL]

/-- The two consecutive layer sizes, retaining the middle cumulative mass. -/
theorem layers {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (y-x)*(z-y) ≤ y*(√z-√x)^2 := by
  have h := sq_nonneg (y-√x*√z)
  rw [sub_sq, mul_pow, sq_sqrt hx, sq_sqrt hz] at h
  rw [sub_sq, sq_sqrt hz, sq_sqrt hx]
  linarith only [h]

theorem rounded_radius {g : ℕ} (hg : 9 ≤ g) :
    let s := 2*((g+15)/16)
    g ≤ 8*s ∧ 4*s ≤ g ∧
    (g ≤ 15 → s = 2) ∧ (17 ≤ g → 8*s ≤ g+15) := by
  dsimp
  omega

/-- The product s*d with d = (g+3)/2 - 2s. -/
theorem distance_product {g s d : ℝ} (defd : d = (g+3)/2-2*s)
    (cases : (9 ≤ g ∧ g ≤ 15 ∧ s = 2) ∨
             (17 ≤ g ∧ g ≤ 8*s ∧ 8*s ≤ g+15)) :
    g^2/37 ≤ s*d := by
  rw [defd]
  rcases cases with ⟨lo,hi,rfl⟩|⟨lo,l,r⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · have t := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
    nlinarith only [lo,t,l,r,sq_nonneg (g-17)]

theorem side_mass {z m b : ℝ} (nonneg : 0 ≤ z) (small : z ≤ 1/16)
    (seed : 2*z*(2-m) ≤ m) (side : m ≤ b) (half : b ≤ 1/2) :
    11*z/4 ≤ b*(1-b) := by
  have h : 32*z/9 ≤ b := by
    have hm : 0 ≤ m := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right small hm]
  have lin : 32*z/9 ≤ 2/9 := by linarith
  have m1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-b-32*z/9 by linarith)
  have m2 := mul_le_mul_of_nonneg_left lin nonneg
  linarith only [nonneg,m1,m2]

/-- Translate the two geometric bounds into the required flow capacities. -/
theorem flow_scale {g s d J p : ℝ} (hg : 0 < g)
    (lower : g/8 ≤ s) (sep : g^2/37 ≤ s*d)
    (capacity : 44*p^2*s^2/g^4 ≤ J) :
    p^2/32 ≤ d^2*J ∧ 11*p^2/16 ≤ g^2*J := by
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left capacity (sq_nonneg d))
    have h := pow_le_pow_left₀ (by positivity) sep 2
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p),mul_nonneg
      (sq_nonneg p) (show 0 ≤ g^4 by positivity)]
  · apply le_trans _ (mul_le_mul_of_nonneg_left capacity (sq_nonneg g))
    have h := pow_le_pow_left₀ (by positivity) lower 2
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p)]

/-- Weighted Cauchy bound for first crossings. h is outgoing selected
flow, and w is the total forward neighbor weight. -/
theorem crossings {ι : Type*} (I : Finset ι) (x h w : ι → ℝ)
    (pos : ∀ i ∈ I, 0 < x i) (nonneg : ∀ i ∈ I, 0 ≤ h i)
    (mass : ∑ i ∈ I, x i ≤ 1) (cap : ∀ i ∈ I, h i ≤ x i*w i) :
    (∑ i ∈ I, h i)^2 ≤ ∑ i ∈ I, h i*w i := by
  let H := ∑ i ∈ I, h i
  have each (i) (hi : i ∈ I) :
      2*H*h i ≤ H^2*x i+h i*w i := by
    apply le_of_mul_le_mul_left _ (pos i hi)
    linarith only [sq_nonneg (H*x i-h i),
      mul_le_mul_of_nonneg_left (cap i hi) (nonneg i hi)]
  have tot := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at tot
  change 2*H*H ≤ _ at tot
  change H^2 ≤ _
  linarith only [tot,mul_le_mul_of_nonneg_left mass (sq_nonneg H)]

/-- Sum the path bounds after grouping the selected tails. -/
theorem group_sum {ι : Type*} (I : Finset ι) (f L w : ι → ℝ)
    {J a P M : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ M) (flow : ∑ i ∈ I, f i = J)
    (pos : ∀ i ∈ I, 0 ≤ f i) (cost : ∑ i ∈ I, f i*L i ≤ P)
    (groups : ∀ i ∈ I, w i ≤ (1+2*a*L i)*M) :
    ∑ i ∈ I, f i*w i ≤ M*(J+2*a*P) := by
  calc
    _ ≤ ∑ i ∈ I, (M*f i+M*(2*a)*(f i*L i)) := by
      refine sum_le_sum (fun i hi => ?_)
      linarith only [mul_le_mul_of_nonneg_left (groups i hi) (pos i hi)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, flow]
      linarith only [mul_le_mul_of_nonneg_left cost (show 0 ≤ M*(2*a) by positivity)]

/-- Transfer from total crossing capacity to the mass of one metric ball. -/
theorem metric_mass {p g J d P a M : ℝ} (hp : 0 < p) (hg : 0 < g)
    (hj : 0 < J) (ha : 0 ≤ a) (hm : 0 ≤ M) (norm : p = g^2*P)
    (sep : p^2/32 ≤ d^2*J) (large : 11*p^2/16 ≤ g^2*J)
    (paths : (d*J)^2 ≤ M*(J+2*a*P)) :
    p^2 ≤ 32*M*(1+32*a/(11*p)) := by
  have ratio : P ≤ J*(16/(11*p)) := by
    apply le_of_mul_le_mul_left _ (show 0 < g^2 by positivity)
    rw [← norm]
    field_simp
    linarith only [large]
  apply le_of_mul_le_mul_left _ hj
  have bound := mul_le_mul_of_nonneg_left ratio
    (show 0 ≤ M*(2*a) by positivity)
  rw [div_eq_mul_inv (32*a)]
  rw [div_eq_mul_inv 16] at bound
  linarith only [paths,bound,mul_le_mul_of_nonneg_left sep hj.le]

theorem exp_eight : (2905:ℝ) < exp 8 := by
  rw [show (8:ℝ) = (8:ℕ)*1 by norm_num,exp_nat_mul]
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8)
  norm_num

/-- The cancellation of p^4 is exact. -/
theorem scale_exp {p a : ℝ} (hp : 0 < p) (slope : a = 11+4*log (1/p)) :
    p^4 * exp (a-3) = exp 8 := by
  rw [show a-3 = 8+(4:ℕ)*log (1/p) by rw [slope]; norm_num; ring,
      exp_add,exp_nat_mul,exp_log (by positivity)]
  field_simp

theorem slope_bound {p a : ℝ} (hp : 0 < p) (unit : p ≤ 1)
    (slope : a = 11+4*log (1/p)) : a*√p ≤ 11 := by
  have hs : 0 < √p := sqrt_pos.2 hp
  have he : log (1/p) = 2*log (1/√p) := by
    rw [show 1/p = (1/√p)^2 by rw [div_pow,sq_sqrt hp.le]; norm_num, log_pow]
    norm_num
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (show 0 < 1/√p by positivity)) hs.le
  rw [sub_mul,div_mul_cancel₀ _ hs.ne'] at h
  have small : √p ≤ 1 := by nlinarith [sq_sqrt hp.le]
  rw [slope,he]
  linarith

/-- After integrating the growth inequality no parameters can satisfy
both the flow lower bound and the metric upper bound. -/
theorem contradiction {p a M : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (slope : a = 11+4*log (1/p))
    (mass : p^2 ≤ 32*M*(1+32*a/(11*p)))
    (growth : 4*M*(exp (a-3)-1) ≤ a) : False := by
  have ha : 11 ≤ a := by
    have h := log_nonneg (show 1 ≤ 1/p by field_simp; linarith)
    linarith
  have ha0 : 0 ≤ a := by linarith
  have he : 0 ≤ exp (a-3)-1 := by
    linarith [add_one_le_exp (a-3)]
  have b := mul_le_mul_of_nonneg_left mass he
  have c := mul_le_mul_of_nonneg_right growth
    (show 0 ≤ 1+32*a/(11*p) by positivity)
  have key : exp 8 ≤ p^4+8*a*p^2+256/11*a^2*p := by
    have h1 : p^2*(exp (a-3)-1) ≤ 8*a*(1+32*a/(11*p)) := by
      linarith only [b,c]
    rw [← scale_exp hp slope]
    field_simp at h1
    linarith only [mul_le_mul_of_nonneg_right h1 hp.le]
  have sq := pow_le_pow_left₀ (by positivity) (slope_bound hp hu slope) 2
  rw [mul_pow,sq_sqrt hp.le] at sq
  have low : p^2 ≤ √p := by
    nlinarith [sq_sqrt hp.le,sqrt_nonneg p,
      mul_le_mul_of_nonneg_left hu hp.le]
  have tiny := pow_le_pow_left₀ hp.le hu 4
  linarith only [key,exp_eight,sq,tiny,slope_bound hp hu slope,
    mul_le_mul_of_nonneg_left low ha0]

/-- A tangent at 1/29 avoids any appeal to numerical logarithms. -/
theorem small_packing {p : ℝ} (hp : 0 < p) (small : p ≤ 1/29) :
    p*(15+4*log (1/p)) < 1 := by
  have hlog : log 29 < 7/2 := by
    have b : (29:ℝ)^2 < exp 7 := by
      rw [show (7:ℝ) = (7:ℕ)*1 by norm_num,exp_nat_mul]
      apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 7)
      norm_num
    have hl := (log_lt_iff_lt_exp (by norm_num : 0 < (29:ℝ)^2)).mpr b
    rw [log_pow] at hl
    norm_num at hl
    linarith
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (show 0 < (1/29)/p by positivity)) hp.le
  rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at h
  have e : log (1/p) = log 29+log ((1/29)/p) := by
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  rw [e]
  linarith only [h,small,mul_lt_mul_of_pos_right hlog hp]

/-- The second threshold in the manuscript, at g = 23. -/
theorem example_23 {p : ℝ} (hp : 0 < p) (size : p ≤ 1/13) :
    p*(2+6/5*log (23^2/p)) < 1 := by
  have hlog : log (13*23^2) < 9 := by
    rw [log_lt_iff_lt_exp (by norm_num), show (9:ℝ) = (9:ℕ)*1 by norm_num, exp_nat_mul]
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 9)
    norm_num
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (show 0 < (1/13)/p by positivity)) hp.le
  rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at h
  have e : log (23^2/p) = log (13*23^2)+log ((1/13)/p) := by
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  rw [e]
  have ub : p*log (13*23^2) < p*9 := mul_lt_mul_of_pos_left hlog hp
  calc
    _ = 2*p+6/5*(p*log (13*23^2)+log ((1/13)/p)*p) := by ring
    _ < 2*p+6/5*(p*9+(1/13-1*p)) := by
      exact add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le ub h)
        (by norm_num)) _
    _ < 1 := by linarith only [size]

end MasterThesis.FlowRounding
