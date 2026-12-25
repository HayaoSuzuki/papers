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

/-- Clear the two class masses after applying pair_bound with
within-class weights and gains normalized by the opposite mass. -/
theorem rescale_pair (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (x : ι → ℝ) (y : κ → ℝ) (d : ι → ℝ) (e : κ → ℝ) (h : ℝ)
    (bound : (∑ i ∈ I, x i*(max 0 (d i))^2) + (∑ j ∈ J, y j*(max 0 (e j))^2)
      ≤ h+2*h^2) :
    p*(∑ i ∈ I, (p*x i)*(max 0 (q*d i))^2) +
    q*(∑ j ∈ J, (q*y j)*(max 0 (p*e j))^2) ≤ p*q*(p*q*h)+2*(p*q*h)^2 := by
  have pospart (a b : ℝ) (ha : 0 ≤ a) : max 0 (a*b) = a*max 0 b := by
    rcases le_total 0 b with hb | hb
    · rw [max_eq_right hb, max_eq_right (mul_nonneg ha hb)]
    rw [max_eq_left hb, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hb), mul_zero]
  have scale := mul_le_mul_of_nonneg_left bound (sq_nonneg (p*q))
  rw [mul_add] at scale
  refine le_trans (le_of_eq ?_) (scale.trans (le_of_eq (by ring)))
  simp only [mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [pospart _ _ hq]; ring
  exact sum_congr rfl fun j _ => by rw [pospart _ _ hp]; ring

/-- Three pair inequalities, with unnormalized masses, give the
polynomial in the six-draw certificate. Here u, v, w are products
of the corresponding class masses and p, q, r are edge masses. -/
theorem weighted_average (u v w p q r b A B C Z : ℝ)
    (one : A ≤ u*(p-b)+2*(p-b)^2) (two : B ≤ v*(q-b)+2*(q-b)^2)
    (three : C ≤ w*(r-b)+2*(r-b)^2) (stars : Z = 27*(A+B+C)) :
    0 ≤ 27*(u*p+v*q+w*r) - (9*b)*(3*(u+v+w)) +
      2*(27*(p^2+q^2+r^2)-2*(9*b)*(3*(p+q+r))+(9*b)^2) - Z := by
  linarith only [one, two, three, stars]

theorem imbalance (p q r : ℝ) (total : p+q+r = 1) :
    (p-q)^2+(q-r)^2+(r-p)^2 = 3*(p^2+q^2+r^2)-1 ∧
    3*(p*q+q*r+r*p) = 1-((p-q)^2+(q-r)^2+(r-p)^2)/2 := by
  have h := congrArg (fun x : ℝ => x^2) total
  constructor <;> linarith only [h]

/-- In edge counts the penalty of an equitable coloring is at most
1/25. A violation of the conjecture costs at least that much. -/
theorem equitable (n cost : ℕ) (s : ℝ) (small : s * (n : ℝ)^2 ≤ 2)
    (bound : (cost : ℝ) < (3999/100000 + s/50) * (n : ℝ)^2) :
    25*cost ≤ n^2 := by
  by_contra! h
  have gap : n^2 + 1 ≤ 25*cost := h
  have realGap : (n : ℝ)^2 + 1 ≤ 25*(cost : ℝ) := by exact_mod_cast gap
  linarith only [small, bound, realGap, sq_nonneg (n : ℝ)]

/-- Probabilities for the second switching rule. The gains here use
the units 3x for vertex weights and 9 times the actual edge masses. -/
def clipped (a d : ℝ) := min 1 (a * max 0 d)

def quartic (a u : ℝ) := a*u^2 - 4*a^3*u^4/27

theorem clipped_range {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    0 ≤ clipped a d ∧ clipped a d ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg ha (le_max_left ..)), min_le_left ..⟩

theorem quartic_bound {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    quartic a (max 0 d) ≤ d * clipped a d := by
  unfold clipped quartic
  rcases le_total 0 d with hd | hd
  · rw [max_eq_right hd]
    rcases le_total (a*d) 1 with h | h
    · rw [min_eq_right h]
      have hn := mul_nonneg (pow_nonneg ha 3) (pow_nonneg hd 4)
      linarith only [hn]
    rw [min_eq_left h]
    have hpos := mul_nonneg (mul_nonneg hd (sq_nonneg (2*a*d-3)))
        (add_nonneg (mul_nonneg ha hd) (by norm_num : (0 : ℝ) ≤ 3))
    linarith only [hpos]
  rw [max_eq_left hd, mul_zero, min_eq_right zero_le_one]
  exact le_of_eq (by ring)

theorem split_quartic (a d : ℝ) :
    quartic a (max 0 d) + quartic a (max 0 (-d)) = quartic a d := by
  unfold quartic
  rcases le_total 0 d with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    ring
  rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  ring

theorem clipped_mass (x d : ι → ℝ) {a h : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i ∈ I, 0 ≤ x i)
    (side : ∑ i ∈ I, x i*d i*pick (d i) ≤ h) :
    ∑ i ∈ I, x i*clipped a (d i) ≤ a*h := by
  simp only [mul_assoc, one_side] at side
  apply le_trans _ (mul_le_mul_of_nonneg_left side ha)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right 1 _) (hx i hi))
  exact le_of_eq (by ring)

/-- Bound the polynomial gain without a bound on the signed differences.
All three hypotheses about costs concern deterministic cuts. -/
theorem clipped_pair (x : ι → ℝ) (y : κ → ℝ) (d : ι → ℝ) (e : κ → ℝ)
    (E : ι → κ → ℝ) {a h : ℝ} (ha : 0 ≤ a)
    (edge : ∀ i ∈ I, ∀ j ∈ J, E i j ≤ x i*y j)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ j ∈ J, 0 ≤ y j)
    (left : ∑ i ∈ I, x i*d i*pick (d i) ≤ h)
    (right : ∑ j ∈ J, y j*e j*pick (e j) ≤ h)
    (both :
      let u := fun i => x i*d i
      let v := fun j => y j*e j
      let first := best J u E (fun j => clipped a (e j))
      gain I J u v E first (best I v (fun j i => E i j) first) ≤ h) :
    (∑ i ∈ I, x i*quartic a (max 0 (d i))) +
      (∑ j ∈ J, y j*quartic a (max 0 (e j))) ≤ h+2*a^2*h^2 := by
  have bound := (round_both I J (fun i => x i*d i) (fun j => y j*e j) E
    (fun i => clipped a (d i)) (fun j => clipped a (e j))
    (fun _ _ => clipped_range ha _) (fun _ _ => clipped_range ha _)).trans both
  have correction := collision I J x y E (fun i => clipped a (d i))
    (fun j => clipped a (e j)) edge (fun _ _ => (clipped_range ha _).1)
    (fun _ _ => (clipped_range ha _).1) (clipped_mass I x d ha hx left)
    (clipped_mass J y e ha hy right)
    (sum_nonneg fun j hj => mul_nonneg (hy j hj) (clipped_range ha _).1)
  apply le_trans (add_le_add
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (quartic_bound ha (d i)) (hx i hi))
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (quartic_bound ha (e j)) (hy j hj)))
  simp only [gain, mul_assoc] at bound
  simp only [mul_assoc] at correction
  linarith only [bound, correction]

theorem clipped_average (a p q r t A B C U V : ℝ)
    (one : A ≤ (p-t)+2*a^2*(p-t)^2)
    (two : B ≤ (q-t)+2*a^2*(q-t)^2)
    (three : C ≤ (r-t)+2*a^2*(r-t)^2)
    (moments : (A+B+C)/3 = a*U-4*a^3*V/27) :
    0 ≤ (p+q+r)/3-t+2*a^2*((p^2+q^2+r^2)/3-2*t*((p+q+r)/3)+t^2)
      - a*U + 4*a^3*V/27 := by
  linarith only [one, two, three, moments]

theorem restore_edges {cost deleted : ℝ} (hc : cost < 39999/1000000)
    (hd : deleted ≤ 1/1000000) : cost + deleted < 1/25 := by
  linarith only [hc, hd]

end
end MasterThesis.SwitchCuts
