module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.EndpointBudget
open Finset Real

variable {ι : Type*}

/-- One half of this coefficient is charged at each endpoint of a path. -/
def charge (u : ℝ) := max 0 (1 - 119/20 * (1 - u ^ ((1:ℝ)/7)))

lemma charge_le_one {u : ℝ} (hu : 0 ≤ u) (hi : u ≤ 1) : charge u ≤ 1 := by
  have t := rpow_le_one hu hi (by norm_num : (0:ℝ) ≤ 1/7)
  unfold charge
  exact max_le zero_le_one (by linarith)

lemma charge_line {u : ℝ} (hu : 0 ≤ u) (pos : 0 < charge u) :
    charge u ≤ 6/5*u - 2/15 := by
  let t := u ^ ((1:ℝ)/7)
  let z : ℝ := 17/18
  have ht : 0 ≤ t := rpow_nonneg hu _
  have hz : 0 < z := by unfold z; norm_num
  have eq : t^7 = u := by
    unfold t
    rw [← rpow_mul_natCast hu]
    norm_num
  have tangent : 7*z^6*t ≤ u + 6*z^7 := by
    rw [← eq]
    have q : 0 ≤ (t-z)^2 * (t^5+2*z*t^4+3*z^2*t^3+4*z^3*t^2+5*z^4*t+6*z^5) :=
      by positivity
    linarith only [q]
  unfold charge at pos ⊢
  rw [max_eq_right (by exact le_of_not_gt (fun h => by rw [max_eq_left h.le] at pos; exact lt_irrefl _ pos))]
  unfold z t at tangent
  linarith

/-- A cycle visits each branch vertex at most once, so the total
incident load is at most two. Only the positive charges are counted. -/
theorem budget (I : Finset ι) (u : ι → ℝ)
    (range : ∀ i ∈ I, 0 ≤ u i ∧ u i ≤ 1) (mass : ∑ i ∈ I, u i ≤ 2) :
    ∑ i ∈ I, charge (u i) ≤ 2 := by
  classical
  let J := I.filter (fun i => 0 < charge (u i))
  have sub : J ⊆ I := filter_subset _ _
  have eq : ∑ i ∈ J, charge (u i) = ∑ i ∈ I, charge (u i) := by
    apply sum_subset sub
    intro i hi out
    exact le_antisymm (le_of_not_gt (fun p => out (mem_filter.mpr ⟨hi,p⟩))) (le_max_left _ _)
  rw [← eq]
  rcases le_or_gt (J.card:ℝ) 2 with few|many
  · have t : ∑ i ∈ J, charge (u i) ≤ ∑ _i ∈ J, (1:ℝ) :=
      sum_le_sum fun i hi => charge_le_one (range i (sub hi)).1 (range i (sub hi)).2
    exact t.trans (by simpa using few)
  · have n : 3 ≤ J.card := by
      have b : 2 < J.card := by exact_mod_cast many
      omega
    have N : (3:ℝ) ≤ J.card := by exact_mod_cast n
    have t : ∑ i ∈ J, charge (u i) ≤ ∑ i ∈ J, (6/5 * u i - 2/15) :=
      sum_le_sum fun i hi => charge_line (range i (sub hi)).1 (mem_filter.mp hi).2
    have m := (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (range i hi).1)).trans mass
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at t
    linarith

/-- The weighted contribution of one odd position and its two even neighbors. -/
theorem even_pair {x y z c q t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : 0 ≤ c) (up : c ≤ q) (left : t^2 ≤ x*y) (right : t^2 ≤ y*z) :
    2*t*√q ≤ c*x + y + (q-c)*z := by
  have hq := hc.trans up
  have h := sub_nonneg.mpr up
  have prod : q*t^2 ≤ y*(c*x + (q-c)*z) := by
    linarith only [mul_le_mul_of_nonneg_left left hc, mul_le_mul_of_nonneg_left right h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt hq]
  nlinarith only [prod, sq_nonneg (y-(c*x+(q-c)*z))]

/-- The loss from endpoint sharing is absorbed at every length at least twelve. -/
theorem path_gain {u s : ℝ} (hu : 0 < u) (up : u ≤ 1) (len : 12 ≤ s) :
    u + (-(u*log u))/1680 ≤
      u ^ ((13:ℝ)/14) * √(1-2*(1-charge u)/s) := by
  let t := u ^ ((1:ℝ)/7)
  have ht : 0 < t := by unfold t; positivity
  have cap : 1-119/20*(1-t) ≤ charge u := le_max_right _ _
  have hs : 0 < s := by linarith
  have bound : 2*(1-charge u)/s ≤ 119/120*(1-t) := by
    have loss : 0 ≤ 1-t := sub_nonneg.mpr (rpow_le_one hu.le up (by norm_num))
    apply (div_le_iff₀ hs).mpr
    nlinarith only [cap, mul_nonneg loss (sub_nonneg.mpr len)]
  have bern := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ t-1)
    (by norm_num : (0:ℝ) ≤ 119/120) (by norm_num : (119:ℝ)/120 ≤ 1)
  rw [show 1+(t-1) = t by ring] at bern
  have rt : u ^ ((119:ℝ)/1680) ≤ √(1-2*(1-charge u)/s) := by
    apply le_sqrt_of_sq_le
    rw [← rpow_mul_natCast hu.le,show (119:ℝ)/1680*(↑(2:ℕ)) = 1/7*(119/120) by norm_num,
      rpow_mul hu.le]
    change t ^ ((119:ℝ)/120) ≤ _
    linarith only [bern,bound]
  have a := mul_le_mul_of_nonneg_left rt (rpow_nonneg hu.le ((13:ℝ)/14))
  rw [← rpow_add hu,show (13:ℝ)/14+119/1680 = 1+(-1/1680) by norm_num,
    rpow_add hu,rpow_one] at a
  have l := log_le_sub_one_of_pos (rpow_pos_of_pos hu ((-1:ℝ)/1680))
  rw [log_rpow hu] at l
  linarith only [a,mul_le_mul_of_nonneg_left l hu.le]

/-- The neighborhood estimate summed over cycles of mean length S
gives the sharp constant for g ≤ 4r. -/
theorem fractional_bound {g r S P : ℝ} (hg : 0 < g) (hr : 0 < r)
    (size : g ≤ S) (threshold : g ≤ 4*r)
    (spectral : 2*r*P*S^2 ≤ 2*r+(S-g)) :
    P*g^2 ≤ 1 ∧ (P*g^2 = 1 → S = g) := by
  have nonneg := sub_nonneg.mpr size
  have margin : 0 ≤ (S-g)*g*(4*r-g) :=
    mul_nonneg (mul_nonneg nonneg hg.le) (sub_nonneg.mpr threshold)
  have key : (P*g^2-1)*(2*r*S^2) + 2*r*(S-g)^2 ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right spectral (sq_nonneg g),margin]
  have pos : 0 < 2*r*S^2 := by have := hg.trans_le size; positivity
  constructor
  · by_contra! fail
    have strict := mul_pos (sub_pos.mpr fail) pos
    linarith only [key,strict,show 0 ≤ 2*r*(S-g)^2 by positivity]
  intro eq
  rw [eq, sub_self,zero_mul,zero_add] at key
  by_contra ne
  exact (not_lt.mpr key) (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))

/-- In the extension argument, the cost of correcting the labeling is
strictly smaller than the saving unless both defects vanish. -/
theorem repair_savings {g ε D h : ℝ} (hg : 1 ≤ g)
    (size : ε ≤ 1 / (64*g^5)) (old : 0 ≤ D) (weak : 0 ≤ h) (sub : h ≤ ε)
    (defect : 0 < D + h) :
    2*ε*D + h*√D + ε*h < D/(4*g^3) + h/(16*g^2) := by
  have pos : 0 < g := by linarith
  have ep := weak.trans sub
  have small := (le_div_iff₀ (by positivity : 0 < 64*g^5)).mp size
  have lo : 64*ε*g^3 ≤ 1 := by
    have sq : 0 ≤ g^2 - 1 := by nlinarith
    linarith only [small, mul_nonneg (show 0 ≤ ε*g^3 by positivity) sq]
  have low : 64*ε*g^2 ≤ 1 := by
    linarith only [lo, mul_nonneg (show 0 ≤ ε*g^2 by positivity) (sub_nonneg.mpr hg)]
  have sh : 64*g^5*h ≤ 1 := by
    linarith only [small,mul_le_mul_of_nonneg_left sub (show 0 ≤ 64*g^5 by positivity)]
  have cross := sq_nonneg (√D - 4*g^3*h)
  rw [sub_sq, sq_sqrt old] at cross
  have gh : h ≤ g*h := by nlinarith
  have cost : 16*g^3*(2*ε*D + h*√D + ε*h) < 4*D+g*h := by
    linarith only [cross, defect, gh, old, weak, mul_le_mul_of_nonneg_right lo old,
      mul_le_mul_of_nonneg_right low (show 0 ≤ g*h by positivity),
      mul_le_mul_of_nonneg_right sh (show 0 ≤ g*h by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 16*g^3 by positivity)
  rwa [show 16*g^3*(D/(4*g^3) + h/(16*g^2)) = 4*D + g*h by field_simp; ring]

/-- The expected neighborhood deficit controls the excess length of
a normalized packing close to the fractional bound. -/
theorem mean_excess {g r δ s L : ℝ} (hg : 0 < g) (hr : 0 < r)
    (gap : g+1 ≤ 4*r) (small : 4*r*δ ≤ 1/2) (unit : δ ≤ 1)
    (hs : 0 ≤ s) (hl : 0 ≤ L)
    (weighted : L ≤ 2+s/r-2*(g+s)^2*((1-δ)/g^2)) :
    L ≤ 2*δ ∧ s ≤ 4*g*r*δ := by
  have margin : 1/2 ≤ 4*r*(1-δ)-g := by linarith
  have main : L*(2*g*r) + s ≤ 4*g*r*δ := by
    field_simp at weighted
    have sq := mul_nonneg (show 0 ≤ r*s^2 by positivity) (sub_nonneg.mpr unit)
    apply le_of_mul_le_mul_left _ hg
    linarith only [weighted,sq,
      mul_le_mul_of_nonneg_right margin (show 0 ≤ g*s by positivity)]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*g*r by positivity)
    linarith
  · linarith only [main,show 0 ≤ L*(2*g*r) by positivity]

end MasterThesis.EndpointBudget
