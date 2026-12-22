module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace MasterThesis.PowerCut
open Finset Real

variable {ι : Type*} {b h : ℝ}

/-- Moving two summands towards the ends of an interval increases their power sum. -/
lemma spread {l r x y : ℝ} (hb : 1 ≤ b) (hl : 0 ≤ l)
    (hx : l ≤ x) (hr : x ≤ r) (eq : x+y = l+r) :
    x^b + y^b ≤ l^b + r^b := by
  rcases (hx.trans hr).eq_or_lt with z|lt
  · rw [show x = l by linarith,show y = r by linarith]
  let a := (r-x)/(r-l)
  let c := (x-l)/(r-l)
  have hrl := sub_pos.mpr lt
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr) hrl.le
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hx) hrl.le
  have unit : a+c = 1 := by unfold a c; field_simp; ring
  have ax : a*l+c*r = x := by unfold a c; field_simp; ring
  have ay : c*l+a*r = y := by
    rw [show y = l+r-x by linarith]
    unfold a c
    field_simp
    ring
  have top : r ∈ Set.Ici (0:ℝ) := hl.trans lt.le
  have bot : l ∈ Set.Ici (0:ℝ) := hl
  have p := (convexOn_rpow hb).2 bot top ha hc unit
  have q := (convexOn_rpow hb).2 bot top hc ha (by linarith)
  simp only [smul_eq_mul,ax,ay] at p q
  linarith only [p,q,congrArg (fun t => t*(l^b+r^b)) unit]

lemma linear (I : Finset ι) (p : ι → ℝ) (hb : 1 < b)
    (cap : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ h) :
    ∑ i ∈ I, (p i)^b ≤ h^(b-1) * ∑ i ∈ I, p i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨lo,up⟩ := cap i hi
  have t := mul_le_mul_of_nonneg_right (rpow_le_rpow lo up (sub_nonneg.mpr hb.le)) lo
  rw [rpow_sub_one' lo (by linarith : b-1 ≠ 0)] at t
  rcases lo.eq_or_lt with z|pos
  · simp [← z,zero_rpow (by linarith : b ≠ 0)]
  rwa [div_mul_cancel₀ _ pos.ne'] at t

lemma unbounded (I : Finset ι) (p : ι → ℝ) (hb : 1 < b)
    (pos : ∀ i ∈ I, 0 ≤ p i) :
    ∑ i ∈ I, (p i)^b ≤ (∑ i ∈ I, p i)^b := by
  have h := sum_nonneg pos
  apply (linear I p hb (fun i hi => ⟨pos i hi,single_le_sum pos hi⟩)).trans
  rcases h.eq_or_lt with z|hp
  · rw [← z,mul_zero,zero_rpow (by linarith : b ≠ 0)]
  rw [rpow_sub_one hp.ne',div_mul_cancel₀ _ hp.ne']

theorem capped (I : Finset ι) (p : ι → ℝ) (hb : 1 < b) (hh : 0 ≤ h)
    (cap : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ h) :
    ∑ i ∈ I, (p i)^b ≤ h^b + (max 0 ((∑ i ∈ I, p i)-h))^b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact add_nonneg (rpow_nonneg hh _) (rpow_nonneg (le_max_left _ _) _)
  | @insert i I hi ih =>
    have rest := fun j hj => cap j (mem_insert_of_mem hj : j ∈ insert i I)
    have pos := fun j hj => (rest j hj).1
    obtain ⟨lo,up⟩ := cap i (mem_insert_self i I)
    have hs := sum_nonneg pos
    rw [sum_insert hi,sum_insert hi]
    rcases le_total (∑ j ∈ I, p j) h with small|big
    · apply (add_le_add_right (unbounded I p hb pos) _).trans
      rcases le_total (p i + ∑ j ∈ I, p j) h with le|ge
      · have t := spread hb.le (le_refl 0) lo (le_add_of_nonneg_right hs) (by ring :
          p i + (∑ j ∈ I, p j) = 0 + (p i + ∑ j ∈ I, p j))
        rw [zero_rpow (by linarith : b ≠ 0),zero_add] at t
        exact t.trans ((rpow_le_rpow (add_nonneg lo hs) le (by linarith : 0 ≤ b)).trans
          (le_add_of_nonneg_right (rpow_nonneg (le_max_left _ _) _)))
      rw [max_eq_right (sub_nonneg.mpr ge),add_comm (h^b)]
      exact spread hb.le (sub_nonneg.mpr ge) (by linarith) up (by ring)
    · have prev := ih rest
      rw [max_eq_right (sub_nonneg.mpr big)] at prev
      rw [max_eq_right (by linarith : 0 ≤ p i + ∑ j ∈ I, p j - h)]
      have gap := spread hb.le (le_refl 0) lo (by linarith : p i ≤ p i + ∑ j ∈ I, p j - h)
        (by ring : p i + ((∑ j ∈ I, p j)-h) = 0 + (p i + ∑ j ∈ I, p j - h))
      rw [zero_rpow (by linarith : b ≠ 0)] at gap
      linarith

/-- A second use of the cap improves the estimate once s exceeds 2h. -/
theorem capped_twice (I : Finset ι) (p : ι → ℝ) (hb : 1 < b) (hh : 0 ≤ h)
    (cap : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ h) :
    ∑ i ∈ I, (p i)^b ≤ 2*h^b + (max 0 ((∑ i ∈ I, p i)-2*h))^b := by
  classical
  have hp := rpow_nonneg hh b
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact add_nonneg (by positivity) (rpow_nonneg (le_max_left _ _) _)
  | @insert i I hi ih =>
    have rest := fun j hj => cap j (mem_insert_of_mem hj : j ∈ insert i I)
    obtain ⟨lo,up⟩ := cap i (mem_insert_self i I)
    have first := capped (insert i I) p hb hh cap
    rw [sum_insert hi,sum_insert hi] at first ⊢
    rcases le_total (p i + ∑ j ∈ I, p j) (2*h) with small|large
    · have a := rpow_le_rpow (le_max_left (0:ℝ) (p i + ∑ j ∈ I, p j - h))
        (max_le hh (by linarith)) (by linarith : 0 ≤ b)
      have z := rpow_nonneg (le_max_left (0:ℝ) (p i + ∑ j ∈ I, p j - 2*h)) b
      linarith only [first,a,z]
    rw [max_eq_right (sub_nonneg.mpr large)]
    rcases le_total (∑ j ∈ I, p j) (2*h) with small|big
    · have prev := capped I p hb hh rest
      rw [max_eq_right (by linarith : 0 ≤ (∑ j ∈ I, p j)-h)] at prev
      have move := spread hb.le (sub_nonneg.mpr large) (by linarith : p i + ∑ j ∈ I, p j - 2*h ≤ p i)
        up (by ring : p i + ((∑ j ∈ I, p j)-h) = p i + ∑ j ∈ I, p j - 2*h + h)
      linarith only [prev,move]
    · have prev := ih rest
      rw [max_eq_right (sub_nonneg.mpr big)] at prev
      have move := spread hb.le (le_refl 0) lo (by linarith : p i ≤ p i + ∑ j ∈ I, p j - 2*h)
        (by ring : p i + ((∑ j ∈ I, p j)-2*h) = 0 + (p i + ∑ j ∈ I, p j - 2*h))
      rw [zero_rpow (by linarith : b ≠ 0)] at move
      linarith only [prev,move]

abbrev exponent : ℝ := 41/21

lemma near_zero {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/512) :
    2*(10*e)^exponent ≤ e := by
  have nn : 0 ≤ 10*e := by positivity
  have aux : (10*e)^(exponent-1) ≤ 1/20 := by
    apply (rpow_le_rpow_of_exponent_ge' nn (by linarith)
      (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num [exponent])).trans
    apply (rpow_le_rpow nn (by linarith : 10*e ≤ 10/512) (by norm_num : (0:ℝ) ≤ 4/5)).trans
    apply le_of_pow_le_pow_left₀ (n:=5) (by norm_num) (by norm_num)
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 10/512)]
    norm_num
  have t := mul_le_mul_of_nonneg_right aux nn
  rcases nn.eq_or_lt with z|pos
  · rw [← z,zero_rpow (by norm_num [exponent] : exponent ≠ 0)]
    linarith
  rw [rpow_sub_one pos.ne',div_mul_cancel₀ _ pos.ne'] at t
  linarith

/-- In each packed cycle, q is the retained exterior length. A cycle
through the root edge has at most d left, and has nothing left if it
also contains the chosen boundary edge. -/
theorem exterior (I : Finset ι) (f q : ι → ℝ) (root boundary : ι → Prop)
    [DecidablePred root] [DecidablePred boundary] {e d z : ℝ}
    (hd : 0 ≤ d) (pos : ∀ i ∈ I, 0 ≤ f i)
    (rootMiss : (∑ i ∈ I, if root i then 0 else f i) = e)
    (cutMiss : (∑ i ∈ I, if boundary i then 0 else f i) = z)
    (all : ∀ i ∈ I, q i ≤ 1) (arc : ∀ i ∈ I, root i → q i ≤ d)
    (ball : ∀ i ∈ I, root i → boundary i → q i = 0) :
    ∑ i ∈ I, f i * q i ≤ d*z + e := by
  rw [← rootMiss,← cutMiss,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := pos i hi
  by_cases a : root i
  · by_cases b : boundary i
    · simp [a,b,ball i hi a b]
    · simp only [a,b,ite_true,ite_false,add_zero]
      rw [mul_comm d]
      exact mul_le_mul_of_nonneg_left (arc i hi a) h
  · have bd := mul_le_mul_of_nonneg_left (all i hi) h
    by_cases b : boundary i
    · simpa [a,b] using (show f i * q i ≤ f i from by linarith)
    · simp only [a,b,ite_false]
      linarith [mul_nonneg hd h]

/-- The loss on the exterior after giving zero length to the edges
of a second ball. The last premise is the geometric estimate. -/
theorem concentrated (I : Finset ι) (p : ι → ℝ) {e d z P : ℝ}
    (he : 0 ≤ e) (tiny : e ≤ 1/512) (hz : 0 ≤ z) (small : z ≤ 1)
    (width : d ≤ 1/5)
    (cap : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ 1-e ∧ p i ≤ 1-z)
    (rate : ∑ i ∈ I, p i ≤ 1+9*e)
    (pos : 0 ≤ P) (outside : (1-2*d)*P ≤ d*z+e) :
    (∑ i ∈ I, (p i)^exponent) + P^exponent ≤ 1 := by
  have hb : 1 < exponent := by norm_num [exponent]
  have out : 3/5*P ≤ 1/5*z + e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr width) pos,mul_nonneg (sub_nonneg.mpr width) hz]
  rcases le_total (24*e) z with heavy|light
  · have lin := linear I p hb (fun i hi => ⟨(cap i hi).1,(cap i hi).2.2⟩)
    have bern := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ -z)
      (by norm_num [exponent] : 0 ≤ exponent-1) (by norm_num [exponent] : exponent-1 ≤ 1)
    rw [← sub_eq_add_neg] at bern
    have le : (1-z)^(exponent-1) ≤ 1-9/10*z := by unfold exponent at bern; linarith
    have bound := lin.trans (mul_le_mul le rate
      (sum_nonneg fun i hi => (cap i hi).1) (by linarith))
    have loss := rpow_le_self_of_le_one pos (by linarith : P ≤ 1) hb.le
    nlinarith [mul_nonneg he hz]
  · have lim := capped I p hb (by linarith : 0 ≤ 1-e)
      (fun i hi => ⟨(cap i hi).1,(cap i hi).2.1⟩)
    have t := rpow_le_self_of_le_one (by linarith : 0 ≤ 1-e) (by linarith) hb.le
    have u := rpow_le_rpow (le_max_left (0:ℝ) ((∑ i ∈ I, p i)-(1-e)))
      (max_le (by linarith) (by linarith) : max 0 ((∑ i ∈ I, p i)-(1-e)) ≤ 10*e) (by linarith : 0 ≤ exponent)
    have y := rpow_le_rpow pos (by linarith : P ≤ 10*e) (by linarith : 0 ≤ exponent)
    linarith only [lim,t,u,y,near_zero he tiny]

end MasterThesis.PowerCut
