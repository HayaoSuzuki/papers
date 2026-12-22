module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.SquarePacking
open Finset

variable {ι : Type*} {p : ι → ℝ} {h : ℝ}

/-- The total capacity and sum of squares of the boundary strands
charged to one of the two orientations of the interior. -/
def Side (h s b : ℝ) : Prop :=
  0 ≤ s ∧ b ≤ h*s ∧ b ≤ h^2 + (s-h)^2

lemma side (S : Finset ι) (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ h) :
    Side h (∑ i ∈ S, p i) (∑ i ∈ S, p i ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Side, sum_empty, mul_zero, le_refl, true_and]
    positivity
  | @insert i S hi ih =>
    obtain ⟨lo,up⟩ := hp i (mem_insert_self i S)
    obtain ⟨hs,hb,hq⟩ := ih fun j hj => hp j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    have sq : ∑ j ∈ S, p j ^ 2 ≤ (∑ j ∈ S, p j)^2 := by
      rw [sq, sum_mul]
      exact sum_le_sum fun j hj => by
        rw [sq]
        have pos (k) (hk : k ∈ S) := (hp k (mem_insert_of_mem hk)).1
        exact mul_le_mul_of_nonneg_left (single_le_sum pos hj) (pos j hj)
    refine ⟨add_nonneg lo hs,by nlinarith,?_⟩
    rcases le_total (∑ j ∈ S, p j) h with small|big
    · nlinarith [mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr small)]
    · nlinarith [mul_nonneg lo (sub_nonneg.mpr big)]

/-- If neither orientation fits the remaining budget y, both capacity
estimates constrain the rate v at which the ball sweeps volume. -/
theorem two_sides {s t b c v y : ℝ} (hh : 0 < h)
    (left : Side h s b) (right : Side h t c)
    (rate : s+t = 2*v) (through : h ≤ v) (fail : y < min b c) :
    y < h*v ∧ y < h^2+(v-h)^2 := by
  obtain ⟨_,hs,bs⟩ := left
  obtain ⟨_,ht,bt⟩ := right
  obtain ⟨lb,lc⟩ := lt_min_iff.mp fail
  constructor
  · nlinarith
  by_cases small : y < h^2
  · nlinarith [sq_nonneg (v-h)]
  have a : h ≤ s := by nlinarith
  have d : h ≤ t := by nlinarith
  rcases le_total s t with l|l
  · nlinarith [mul_nonneg (show 0 ≤ v-s by linarith) (show 0 ≤ v+s-2*h by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ v-t by linarith) (show 0 ≤ v+t-2*h by linarith)]

/-- The improvement in the integrated bound from retaining the
linear constraint as well as the quadratic one. -/
lemma gain {z v : ℝ} (hh : 0 < h) (hv : h ≤ v)
    (hz : h ≤ z) (small : h^2 + z^2 ≤ 1)
    (lin : h^2 + z^2 ≤ h*v) :
    h / v + (h/3) * (z^2-h^2) ≤ h/(h+z) := by
  have hz0 := hh.trans_le hz
  have hv0 := hh.trans_le hv
  have hsq : 0 < h^2+z^2 := by positivity
  have le : h/v ≤ h^2/(h^2+z^2) := by
    rw [div_le_div_iff₀ hv0 hsq]
    nlinarith [mul_le_mul_of_nonneg_left lin hh.le]
  apply (add_le_add_left le _).trans
  have sm : h+z ≤ 3/2 := by nlinarith [sq_nonneg (z-h)]
  have bd : (z+h)*(h^2+z^2)*(h+z) ≤ 3*z := by
    calc
      _ ≤ (z+h)*1*(3/2) := by gcongr
      _ ≤ _ := by linarith
  have pos := mul_le_mul_of_nonneg_left bd (show 0 ≤ h*(z-h) from
    mul_nonneg hh.le (sub_nonneg.mpr hz))
  rw [← le_sub_iff_add_le',div_sub_div _ _ (by positivity : h+z ≠ 0) hsq.ne',
    le_div_iff₀ (by positivity)]
  linarith only [pos]

lemma correction {b : ℝ} (lo : 1/2 ≤ h) (hi : h ≤ 2/3)
    (hb : 0 ≤ b) (eq : b^2 = 1-2*h^2) :
    9/50*(2/3-h) < 2*h*b^3/9 := by
  have tangent : 3/4*b^2-1/16 ≤ b^3 := by
    nlinarith [mul_nonneg (sq_nonneg (b-1/2)) (show 0 ≤ b+1/4 by linarith)]
  have chord : 9/50*(2/3-h) < (3/4*b^2-1/16)/9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have cube := pow_nonneg hb 3
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) cube]

/-- Algebra after the quarter-circle integral and Cauchy--Schwarz.
Here D bounds the denominator, and R is the integrated correction. -/
theorem scalar {a D R : ℝ} (lo : 1/2 ≤ h) (hi : h < 1) (eq : a^2+h^2 = 1)
    (pos : 0 < D) (est : D ≤ 1275/1000*h + 1083/1000*a)
    (nonneg : 0 ≤ R)
    (corr : h ≤ 2/3 → ∃ b : ℝ, 0 ≤ b ∧ b^2 = 1-2*h^2 ∧ 2*h*b^3/9 ≤ R) :
    1-h < a^2 / D + R := by
  have line : a ≤ 5/4-3/4*h := by
    nlinarith [sq_nonneg (a-4/5),sq_nonneg (h-3/5)]
  have gap : D-1-h < 27/50*(2/3-h) := by linarith
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ pos]
  rcases lt_or_ge D (1+h) with small|big
  · nlinarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr small),mul_nonneg nonneg pos.le]
  have up : h ≤ 2/3 := by linarith
  obtain ⟨b,hb,he,hR⟩ := corr up
  have strict := (correction lo up hb he).trans_le hR
  have first := mul_lt_mul_of_pos_left gap (sub_pos.mpr hi)
  have second := mul_le_mul_of_nonneg_right (show 3*(1-h) ≤ D by linarith)
    (show 0 ≤ (9:ℝ)/50*(2/3-h) by linarith)
  linarith only [first,second,mul_lt_mul_of_pos_right strict pos,eq]

/-- A path of length k+1 has k internal classes. If each adjacent
product is at least p², their sum controls the capacity p. -/
lemma chain {k : ℕ} (w : ℕ → ℝ) {p : ℝ}
    (pos : ∀ i < k, 0 ≤ w i) (bound : ∀ i, i+1 < k → p^2 ≤ w i*w (i+1)) :
    2*(k/2:ℕ)*p ≤ ∑ i ∈ range k, w i := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using pos 0 (by decide)
  | more k ih _ =>
    have base := ih (fun i hi => pos i (by omega)) (fun i hi => bound i (by omega))
    have pair : 2*p ≤ w k + w (k+1) := by
      nlinarith [sq_nonneg (w k-w (k+1)),bound k (by omega),
        pos k (by omega),pos (k+1) (by omega)]
    rw [sum_range_succ,sum_range_succ,show (k+2)/2 = k/2+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith

/-- A signed path can satisfy every edge except a prescribed one
when the parity of its endpoints is wrong. -/
theorem path_coloring (k : ℕ) (l r : Bool) (j : ℕ) (hj : j < k) :
    ∃ c : ℕ → Bool, c 0 = l ∧ c k = r ∧
      ∀ i < k, (c i = c (i+1) ↔ i = j ∧ ((l = r) ↔ k % 2 = 1)) := by
  let c := fun i : ℕ => if i ≤ j then (if i%2 = 0 then l else !l)
    else (if (k-i)%2 = 0 then r else !r)
  refine ⟨c, by simp [c], by simp [c,show ¬k ≤ j by omega], ?_⟩
  intro i hi
  by_cases e : i = j
  · subst i
    simp only [c, le_refl, ite_true, Nat.not_succ_le_self, ite_false]
    cases l <;> cases r <;> split_ifs <;> simp <;> omega
  simp only [e,false_and,iff_false,c]
  split_ifs <;> first | omega | simp

/-- The signed graph is obtained by keeping one constraint per path.
B is the squared cost of the chosen coloring, P a packing bound.
The first premise is the conclusion of the metric argument. -/
theorem transfer (E : Finset ι) (l p m : ι → ℝ) {B P g n R : ℝ}
    (rounding : B ≤ P^2) (dual : g*P ≤ ∑ e ∈ E, l e*p e)
    (hp : 0 ≤ P) (hg : 0 < g) (hr : 0 ≤ R)
    (paths : ∀ e ∈ E, l e*p e ≤ R*m e)
    (size : ∑ e ∈ E, m e ≤ n) :
    g^2 * B ≤ R^2 * n^2 := by
  have le : g*P ≤ R*n := by
    apply (dual.trans (sum_le_sum paths)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left size hr
  calc
    _ ≤ g^2 * P^2 := mul_le_mul_of_nonneg_left rounding (sq_nonneg _)
    _ ≤ _ := by simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hg.le hp) le 2

end MasterThesis.SquarePacking
