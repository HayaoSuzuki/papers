module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.SwitchCuts
open Finset

noncomputable section

/-- A zero coefficient keeps the original color. -/
def pick (d : ℝ) : ℝ := if 0 < d then 1 else 0

theorem pick_optimal {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (d : ℝ) :
    d*p ≤ d*pick d := by
  unfold pick
  split
  · next h => exact mul_le_mul_of_nonneg_left hp.2 h.le
  next h => exact mul_le_mul_of_nonpos_left hp.1 (le_of_not_gt h)

theorem one_side (d : ℝ) : d * pick d = max 0 d := by
  unfold pick
  split
  · next h => rw [mul_one, max_eq_right h.le]
  next h => rw [mul_zero, max_eq_left (le_of_not_gt h)]

theorem sq_gain (d : ℝ) : d * max 0 d = (max 0 d)^2 := by
  rcases le_total 0 d with h | h
  · rw [max_eq_right h, sq]
  rw [max_eq_left h, mul_zero, zero_pow (by decide : 2 ≠ 0)]

theorem split_square (d : ℝ) : (max 0 d)^2 + (max 0 (-d))^2 = d^2 := by
  rcases le_total 0 d with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    ring
  rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  ring

variable {ι κ : Type*} (I : Finset ι) (J : Finset κ)

/-- The two linear terms count each gain separately. The last term
corrects a double count when both ends of the same edge move. -/
def gain (a : ι → ℝ) (b : κ → ℝ) (E : ι → κ → ℝ) (r : ι → ℝ) (s : κ → ℝ) : ℝ :=
  (∑ i ∈ I, a i*r i) + (∑ j ∈ J, b j*s j) -
    2 * ∑ i ∈ I, ∑ j ∈ J, E i j*r i*s j

def best (a : ι → ℝ) (E : ι → κ → ℝ) (s : κ → ℝ) (i : ι) : ℝ :=
  pick (a i - 2 * ∑ j ∈ J, E i j*s j)

theorem round_left (a : ι → ℝ) (b : κ → ℝ) (E : ι → κ → ℝ)
    (r : ι → ℝ) (s : κ → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i ∧ r i ≤ 1) :
    gain I J a b E r s ≤ gain I J a b E (best J a E s) s := by
  have expand (t : ι → ℝ) : gain I J a b E t s =
      (∑ i ∈ I, (a i - 2 * ∑ j ∈ J, E i j*s j)*t i) + ∑ j ∈ J, b j*s j := by
    unfold gain
    simp only [sub_mul, sum_sub_distrib, mul_assoc, sum_mul, ← mul_sum]
    have h : (∑ i ∈ I, ∑ j ∈ J, E i j*(s j*t i)) =
        (∑ i ∈ I, ∑ j ∈ J, E i j*(t i*s j)) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [h]
    ring
  rw [expand, expand]
  exact add_le_add_left (sum_le_sum fun i hi => pick_optimal (hr i hi) _) _

theorem swap (a : ι → ℝ) (b : κ → ℝ) (E : ι → κ → ℝ)
    (r : ι → ℝ) (s : κ → ℝ) :
    gain I J a b E r s = gain J I b a (fun j i => E i j) s r := by
  unfold gain
  rw [sum_comm, add_comm]
  congr 2
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem round_both (a : ι → ℝ) (b : κ → ℝ) (E : ι → κ → ℝ)
    (r : ι → ℝ) (s : κ → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ j ∈ J, 0 ≤ s j ∧ s j ≤ 1) :
    let first := best J a E s
    let second := best I b (fun j i => E i j) first
    gain I J a b E r s ≤ gain I J a b E first second := by
  intro first second
  apply (round_left I J a b E r s hr).trans
  change gain I J a b E first s ≤ _
  rw [swap I J a b E first s, swap I J a b E first second]
  exact round_left J I b a _ s first hs

/-- The total weight of pairs that both move bounds the contribution
of those pairs which are edges. -/
theorem collision (x : ι → ℝ) (y : κ → ℝ) (E : ι → κ → ℝ)
    (r : ι → ℝ) (s : κ → ℝ) {h : ℝ}
    (edge : ∀ i ∈ I, ∀ j ∈ J, E i j ≤ x i*y j)
    (hr : ∀ i ∈ I, 0 ≤ r i) (hs : ∀ j ∈ J, 0 ≤ s j)
    (left : ∑ i ∈ I, x i*r i ≤ h) (right : ∑ j ∈ J, y j*s j ≤ h)
    (pos : 0 ≤ ∑ j ∈ J, y j*s j) :
    (∑ i ∈ I, ∑ j ∈ J, E i j*r i*s j) ≤ h^2 := by
  rw [sq]
  apply le_trans _ (mul_le_mul left right pos (pos.trans right))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (edge i hi j hj) (hr i hi)) (hs j hj)).trans
  exact le_of_eq (by ring)

/-- If the two one-sided cuts and the rounded two-sided cut all save
at most h, then the squared positive parts satisfy the pair bound. -/
theorem pair_bound (x : ι → ℝ) (y : κ → ℝ) (d : ι → ℝ) (e : κ → ℝ) (E : ι → κ → ℝ)
    {h : ℝ} (edge : ∀ i ∈ I, ∀ j ∈ J, E i j ≤ x i*y j)
    (hy : ∀ j ∈ J, 0 ≤ y j)
    (hd : ∀ i ∈ I, d i ≤ 1) (he : ∀ j ∈ J, e j ≤ 1)
    (left : ∑ i ∈ I, x i*d i*pick (d i) ≤ h)
    (right : ∑ j ∈ J, y j*e j*pick (e j) ≤ h)
    (both :
      let a := fun i => x i*d i
      let b := fun j => y j*e j
      let first := best J a E (fun j => max 0 (e j))
      gain I J a b E first (best I b (fun j i => E i j) first) ≤ h) :
    (∑ i ∈ I, x i*(max 0 (d i))^2) + (∑ j ∈ J, y j*(max 0 (e j))^2) ≤ h+2*h^2 := by
  simp only [mul_assoc, one_side] at left right
  have hr (i) (hi : i ∈ I) : 0 ≤ max 0 (d i) ∧ max 0 (d i) ≤ 1 :=
    ⟨le_max_left .., max_le zero_le_one (hd i hi)⟩
  have hs (j) (hj : j ∈ J) : 0 ≤ max 0 (e j) ∧ max 0 (e j) ≤ 1 :=
    ⟨le_max_left .., max_le zero_le_one (he j hj)⟩
  have bound := (round_both I J (fun i => x i*d i) (fun j => y j*e j) E
    (fun i => max 0 (d i)) (fun j => max 0 (e j)) hr hs).trans both
  have correction := collision I J x y E (fun i => max 0 (d i)) (fun j => max 0 (e j))
    edge (fun i hi => (hr i hi).1) (fun j hj => (hs j hj).1) left right
    (sum_nonneg fun j hj => mul_nonneg (hy j hj) (hs j hj).1)
  simp only [gain, mul_assoc, sq_gain] at bound
  simp only [mul_assoc] at correction
  linarith only [bound, correction]

/-- The two contributions at a class add to its squared difference
by split_square. Averaging the three pair bounds gives the scalar
used in the orbit certificate. -/
theorem average (p q r t a b c d e f : ℝ)
    (pq : a+b ≤ (p-t)+2*(p-t)^2) (qr : c+d ≤ (q-t)+2*(q-t)^2)
    (rp : e+f ≤ (r-t)+2*(r-t)^2) :
    0 ≤ (1-4*t)*((p+q+r)/3) + 2*((p^2+q^2+r^2)/3) + 2*t^2 - t -
        ((a+f)+(b+c)+(d+e))/3 := by
  linarith only [pq, qr, rp]

end
end MasterThesis.SwitchCuts
