module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Cubelike
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- For binary strings take translation by XOR and the signs of the
binary dot products. Both arguments use the same finite space. -/
structure Walsh (V : Type*) where
  shift : V → Equiv.Perm V
  sign : V → V → ℝ
  symm : ∀ i x, sign i x = sign x i
  unit : ∀ i x, sign i x * sign i x = 1
  linear : ∀ i x y, sign i (shift x y) = sign i x * sign i y
  separates : ∀ x y, x ≠ y → ∃ j, sign j x * sign j y = -1

variable (W : Walsh V)

/-- Translation by a separating character pairs opposite contributions. -/
theorem orthogonal (x y : V) :
    ∑ i, W.sign i x * W.sign i y = if x = y then (Fintype.card V : ℝ) else 0 := by
  by_cases eq : x = y
  · subst y
    simp [W.unit]
  obtain ⟨j,h⟩ := W.separates x y eq
  let f (i : V) := W.sign i x * W.sign i y
  have flip (i : V) : f (W.shift j i) = -f i := by
    unfold f
    rw [W.symm _ x, W.symm _ y, W.linear, W.linear, W.symm x j,
      W.symm y j, W.symm x i, W.symm y i, mul_mul_mul_comm, h, neg_one_mul]
  have step := Equiv.sum_comp (W.shift j) f
  simp_rw [flip, sum_neg_distrib] at step
  rw [ite_eq_right eq]
  change ∑ i, f i = 0
  linarith

def coeff (a : V → ℝ) (i : V) : ℝ := ∑ s, a s * W.sign i s

theorem inversion (a : V → ℝ) (t : V) :
    ∑ i, coeff W a i * W.sign i t = Fintype.card V * a t := by
  simp only [coeff, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]
  simp [mul_ite, mul_comm]

theorem parseval (f : V → ℝ) :
    ∑ i, (coeff W f i)^2 = Fintype.card V * ∑ x, (f x)^2 := by
  calc
    _ = ∑ i, ∑ x, f x * (coeff W f i * W.sign i x) := by
      refine sum_congr rfl fun i _ => ?_
      simp_rw [← mul_left_comm (coeff W f i), ← mul_sum]
      rw [pow_two]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, inversion]
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring

def energy (a f : V → ℝ) : ℝ := ∑ x, ∑ y, a (W.shift x y) * f x * f y

theorem diagonalize (a f : V → ℝ) :
    ∑ i, coeff W a i * (coeff W f i)^2 = Fintype.card V * energy W a f := by
  calc
    _ = ∑ i, ∑ x, ∑ y, coeff W a i * W.sign i (W.shift x y) * f x * f y := by
      refine sum_congr rfl fun i _ => ?_
      rw [pow_two]
      rw [show coeff W f i = ∑ x, f x * W.sign i x from rfl]
      simp only [mul_sum, sum_mul, W.linear]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [sum_comm, energy, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, mul_sum]
      simp_rw [← sum_mul, inversion, mul_assoc]

variable (β : ℝ)

/-- Raw sums throughout. The normalization is cleared by multiplying
the quadratic form by 1000. The threshold is β / 1000. -/
def shiftCost (a : V → ℝ) : ℝ :=
  1000 * (∑ s, a s) - β * Fintype.card V

def Large (a : V → ℝ) : Prop :=
  ∀ i, 0 ≤ 1000 * coeff W a i + shiftCost β a

theorem positive [Nonempty V] (a : V → ℝ) (h : Large W β a) (f : V → ℝ) :
    0 ≤ 1000 * energy W a f + shiftCost β a * ∑ x, (f x)^2 := by
  have s := sum_nonneg (s := univ) (fun i _ => mul_nonneg (h i) (sq_nonneg (coeff W f i)))
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, diagonalize, parseval] at s
  apply nonneg_of_mul_nonneg_right _ (show 0 < (Fintype.card V : ℝ) by positivity)
  linarith only [s]

/-- Conditional on a root, the two auxiliary draws must be independent,
including in the diagonal term. -/
theorem two_trials {I : Type*} [Fintype I] (f g : I → ℝ) :
    ∑ w, ∑ t, f w * g t = (∑ w, f w) * ∑ t, g t := by
  simp_rw [← mul_sum, ← sum_mul]

theorem ordinary {I : Type*} [Fintype I] (f : I → ℝ) :
    0 ≤ ∑ w, ∑ t, f w * f t := by
  rw [two_trials, ← pow_two]
  exact sq_nonneg _

def test (a : V → ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ y, ∑ z, ∑ w, ∑ t,
    (1000 * a (W.shift y z) * (f y w * f z t) +
      (1000 * a z - β) * (f y w * f y t))

theorem test_identity (a : V → ℝ) (f : V → V → ℝ) :
    test W β a f = 1000 * energy W a (fun y => ∑ w, f y w) +
      shiftCost β a * ∑ y, (∑ w, f y w)^2 := by
  unfold test energy
  simp only [sum_add_distrib, ← mul_sum]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [mul_assoc, ← sum_mul]
  · simp_rw [← sum_mul, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul, pow_two, shiftCost, mul_comm (Fintype.card V : ℝ) β]

theorem test_nonneg [Nonempty V] (a : V → ℝ) (h : Large W β a) (f : V → V → ℝ) :
    0 ≤ test W β a f := by
  rw [test_identity]
  exact positive W β a h _

/-- A negative sum of scores forces a cheap character. The separate
integer enumeration supplies negativity after averaging over the roots. -/
theorem cheap [Nonempty V] {I : Type*} [Fintype I] (a : V → ℝ)
    (f : I → V → V → ℝ) (other : ℝ) (ho : 0 ≤ other)
    (neg : other + ∑ i, test W β a (f i) < 0) :
    ∃ j, (∑ s, a s) + coeff W a j < β / 1000 * Fintype.card V := by
  by_contra! h
  have big : Large W β a := by
    intro i
    unfold shiftCost
    linarith only [h i]
  exact neg.not_ge (add_nonneg ho (sum_nonneg fun i _ => test_nonneg W β a big _))

theorem correlation (p : V → ℝ) (s : V) :
    ∑ x, p x * p (W.shift s x) ≤ ∑ x, (p x)^2 := by
  have bound := sum_le_sum (s := univ) (fun x _ =>
    show 2 * (p x * p (W.shift s x)) ≤ (p x)^2 + (p (W.shift s x))^2 by
      linarith only [sq_nonneg (p x - p (W.shift s x))])
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp (W.shift s) (fun x => (p x)^2)] at bound
  linarith

/-- We count ordered endpoints and divide by two. The factor
(1 + sign)/2 selects the differences lying in the kernel. -/
def cost (a p : V → ℝ) (i : V) : ℝ :=
  (∑ s, (a s + a s * W.sign i s) * ∑ x, p x * p (W.shift s x)) / 4

theorem transfer (a p : V → ℝ) (ha : ∀ s, 0 ≤ a s) (i : V)
    (low : (∑ s, a s) + coeff W a i ≤ 1 / 8 * Fintype.card V) :
    cost W a p i ≤ 1 / 32 * (Fintype.card V * ∑ x, (p x)^2) := by
  have nn (s : V) : 0 ≤ a s + a s * W.sign i s := by
    have h : 0 ≤ 1 + W.sign i s := by
      linarith only [W.unit i s, sq_nonneg (1 + W.sign i s)]
    simpa only [mul_add, mul_one] using mul_nonneg (ha s) h
  have b := sum_le_sum (s := univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (correlation W p s) (nn s))
  rw [← sum_mul, sum_add_distrib] at b
  unfold cost
  unfold coeff at low
  have pos : 0 ≤ ∑ x, (p x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [b, mul_le_mul_of_nonneg_right low pos]

theorem budget {e m b : ℝ} (h : b ≤ 1 / 32 * m)
    (small : m + 32 * e ≤ 32 / 25) : b + e ≤ 1 / 25 := by
  linarith

/-- The five cuts in the dense case partition all allowed differences.
A near-extremal graph can therefore lack few edges of the full blow-up. -/
theorem dense_bound {d b ε : ℝ} (cuts : 5 * b ≤ d / 2) (full : d ≤ 5 / 16)
    (near : 1 / 32 - ε ≤ b) :
    b ≤ 1 / 32 ∧ (5 / 16 - d) / 2 ≤ 5 * ε := by
  constructor <;> linarith

section Dense

variable {Q U : Type*} [AddCommGroup Q] [AddCommGroup U]

private theorem cancel_twice {A : Type*} [AddCommGroup A]
    (binary : ∀ x : A, x + x = 0) (x y z : A) :
    (x + z) + (y + z) = x + y := by
  rw [add_add_add_comm, binary, add_zero]

/-- Four translates of the set of full slices meet. Only the upper
bound on slice sizes and their average are used in this step. -/
theorem four_good [Fintype Q] (binary : ∀ x : Q, x + x = 0)
    (size : Q → ℝ) (cap : ∀ x, size x ≤ 5)
    (many : 19 * Fintype.card Q < 4 * ∑ x, size x) (z a b : Q) :
    ∃ w, 4 < size w ∧ 4 < size (w+z) ∧ 4 < size (w+a) ∧ 4 < size (w+b) := by
  have shift (t : Q) : ∑ w, size (w+t) = ∑ w, size w := by
    have inv (x : Q) : x + t + t = x := by rw [add_assoc, binary, add_zero]
    let e : Equiv.Perm Q := ⟨(· + t), (· + t), inv, inv⟩
    exact Equiv.sum_comp e size
  by_contra h
  have point (w : Q) : size w + size (w+z) + size (w+a) + size (w+b) ≤ 19 := by
    by_contra! bad
    apply h
    exact ⟨w, by linarith [cap (w+z), cap (w+a), cap (w+b)],
      by linarith [cap w, cap (w+a), cap (w+b)],
      by linarith [cap w, cap (w+z), cap (w+b)],
      by linarith [cap w, cap (w+z), cap (w+a)]⟩
  have all := sum_le_sum (s := univ) (fun w _ => point w)
  simp only [sum_add_distrib, shift, sum_const, card_univ, nsmul_eq_mul] at all
  linarith

/-- A locally additive assignment on full slices determines one linear
shift on all slices. Its value is independent of the chosen good pair. -/
theorem extend (binQ : ∀ x : Q, x + x = 0) (binU : ∀ x : U, x + x = 0)
    (good : Q → Prop) (c : Q → U)
    (many : ∀ z a b, ∃ w, good w ∧ good (w+z) ∧ good (w+a) ∧ good (w+b))
    (add : ∀ x y, good x → good y → good (x+y) → c x + c y = c (x+y)) :
    ∃ f : Q → U, (∀ z t, f z + f t = f (z+t)) ∧
      ∀ z a, good a → good (a+z) → f z = c a + c (a+z) := by
  have compare (z a w : Q) (ha : good a) (haz : good (a+z))
      (hw : good w) (hwz : good (w+z)) (hwa : good (w+a)) :
      c a + c (a+z) = c w + c (w+z) := by
    have h := add (w+z) (a+z) hwz haz (by rwa [cancel_twice binQ])
    rw [cancel_twice binQ, ← add w a hw ha hwa] at h
    apply add_left_cancel (a := c w)
    rw [← add_assoc, ← h, add_assoc, binU, add_zero, ← add_assoc, binU, zero_add]
  let p (z : Q) := Classical.choose (many z 0 0)
  have hp (z : Q) : good (p z) ∧ good (p z + z) := by
    have h := Classical.choose_spec (many z 0 0)
    exact ⟨h.1, h.2.1⟩
  let f (z : Q) := c (p z) + c (p z + z)
  have pair (z a : Q) (ha : good a) (haz : good (a+z)) : f z = c a + c (a+z) := by
    obtain ⟨w,hw,hwz,hwp,hwa⟩ := many z (p z) a
    exact (compare z (p z) w (hp z).1 (hp z).2 hw hwz hwp).trans
      (compare z a w ha haz hw hwz hwa).symm
  refine ⟨f, ?_, pair⟩
  intro z t
  obtain ⟨a,ha,haz,hazt,_⟩ := many z (z+t) 0
  rw [pair z a ha haz, pair t (a+z) haz (by rwa [add_assoc]), pair (z+t) a ha hazt,
    ← add_assoc, add_assoc (c a), binU, add_zero, add_assoc]

end Dense

/-- Bound the density of pairs with a difference outside the chosen set. -/
theorem rare_pairs (q : V → ℝ) (h : ∀ s, 0 ≤ q s ∧ q s ≤ 1) :
    (∑ s, if q s ≤ 2/3 then q s else 0) ≤ 3 * ∑ s, q s * (1 - q s) := by
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  split
  · next low => nlinarith only [mul_nonneg (h s).1 (sub_nonneg.mpr low)]
  · exact mul_nonneg (by positivity) (mul_nonneg (h s).1 (sub_nonneg.mpr (h s).2))

/-- The overlap of two full sets of steps controls any outside step. -/
theorem outside_step {q overlap missing n : ℝ} (qn : 0 ≤ q)
    (many : n / 8 ≤ overlap) (few : missing < n / 400)
    (sum : q * overlap ≤ 2 * missing) (pos : 0 < n) : q < 1 / 25 := by
  apply lt_of_mul_lt_mul_right _ pos.le
  linarith only [sum, few, mul_le_mul_of_nonneg_left many qn]

theorem outside_cost {q : ℝ} (qn : 0 ≤ q) (small : q ≤ 1 / 25) :
    q / 2 ≤ 25 / 48 * (q * (1 - q)) := by
  nlinarith only [mul_nonneg qn (sub_nonneg.mpr small)]

theorem translate_budget {b ρ : ℝ}
    (h : b ≤ max (31/1000 + 3/2 * ρ) (1/32 + 25/48 * ρ))
    (small : ρ ≤ 3/500) : b ≤ 1/25 := by
  apply h.trans
  apply max_le <;> linarith

/-- A Fourier bound for the full preimage of the Clebsch steps.
The coefficient at the trivial character is 5N/16, and every other
coefficient is at most N/16. The five cuts divide the energy by ten. -/
theorem fiber_bound [Nonempty V] (a p : V → ℝ) (trivial : V)
    (mass : coeff W p trivial = 1)
    (spec : ∀ i, coeff W a i ≤ (Fintype.card V : ℝ) / 16 +
      if i = trivial then (Fintype.card V : ℝ) / 4 else 0) :
    energy W a p / 10 ≤ (4 + Fintype.card V * ∑ x, (p x)^2) / 160 := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (spec i) (sq_nonneg (coeff W p i)))
  rw [diagonalize] at h
  simp only [add_mul, sum_add_distrib, ← mul_sum, parseval, ite_mul, zero_mul] at h
  simp only [sum_ite_eq', mem_univ, ite_true, mass] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card V : ℝ) by positivity)
  linarith only [h]

theorem fiber_budget {M e : ℝ} (minMass : 1 ≤ M)
    (small : M + 32 * e ≤ 32 / 25 ∨ (e = 0 ∧ M ≤ 40 / 31)) :
    e + max (31 * M / 1000) ((4 + M) / 160) ≤ 1 / 25 := by
  rw [add_max]
  apply max_le <;> rcases small with h | ⟨h, h'⟩ <;> linarith

end Cubelike
