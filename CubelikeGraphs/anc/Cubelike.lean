module

public import Cubelike.Steps
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Cubelike
open Finset
open scoped Classical

/-- Binary strings, with pointwise exclusive or. -/
abbrev Bits (m : ℕ) := Fin m → Bool

variable {m : ℕ}

def translate (x y : Bits m) : Bits m := fun j => Bool.xor (x j) (y j)

theorem involution (x y : Bits m) : translate x (translate x y) = y := by
  funext j
  unfold translate
  cases x j <;> cases y j <;> rfl

def bitSign (b c : Bool) : ℝ := if b && c then -1 else 1

def parity (i x : Bits m) : ℝ := ∏ j, bitSign (i j) (x j)

/-- Coordinate characters separate any two distinct bit strings. -/
theorem separate_bits (x y : Bits m) (h : x ≠ y) :
    ∃ i, parity i x * parity i y = -1 := by
  have exists_diff : ∃ j, x j ≠ y j := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨j, hj⟩ := exists_diff
  let i : Bits m := fun k => decide (k = j)
  have single (v : Bits m) : parity i v = bitSign true (v j) := by
    unfold parity
    rw [prod_eq_single j]
    · simp [i]
    · intro k _ hk
      simp [i, hk, bitSign]
    · simp
  refine ⟨i, ?_⟩
  rw [single, single]
  revert hj
  cases x j <;> cases y j <;> simp [bitSign]

/-- The Walsh model on the actual vertex set, in every dimension. -/
def cube (m : ℕ) : Walsh (Bits m) where
  shift x := ⟨translate x, translate x, involution x, involution x⟩
  sign := parity
  symm i x := by
    apply prod_congr rfl
    intro j _
    cases i j <;> cases x j <;> rfl
  unit i x := by
    unfold parity
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro j _
    cases i j <;> cases x j <;> simp [bitSign]
  linear i x y := by
    change parity i (translate x y) = parity i x * parity i y
    unfold parity translate
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    cases i j <;> cases x j <;> cases y j <;> simp [bitSign]
  separates := separate_bits

/-- For a zero-free indicator a and a sign coloring f this is the
number of monochromatic edges. Each edge contributes twice, each time
with factor (1 + f x * f y) / 4. -/
def deletions (a f : Bits m → ℝ) : ℝ :=
  (∑ x, ∑ y, a (translate x y) * (1 + f x * f y)) / 4

theorem deletion_energy (a f : Bits m → ℝ) :
    deletions a f = (Fintype.card (Bits m) * (∑ s, a s) + energy (cube m) a f) / 4 := by
  have row (x : Bits m) : ∑ y, a (translate x y) = ∑ s, a s :=
    Equiv.sum_comp ((cube m).shift x) a
  unfold deletions energy
  simp only [mul_add, mul_one, ← mul_assoc, sum_add_distrib, row, sum_const,
    card_univ, nsmul_eq_mul]
  rfl

theorem parity_deletions (a : Bits m → ℝ) (i : Bits m) :
    deletions a (parity i) =
      Fintype.card (Bits m) * ((∑ s, a s) + coeff (cube m) a i) / 4 := by
  have row (x : Bits m) :
      ∑ y, a ((cube m).shift x y) * parity i x * parity i y = coeff (cube m) a i := by
    unfold coeff
    rw [← Equiv.sum_comp ((cube m).shift x) (fun s => a s * (cube m).sign i s)]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_assoc, (cube m).linear]
    rfl
  rw [deletion_energy]
  unfold energy
  simp only [row, sum_const, card_univ, nsmul_eq_mul, mul_add]

/-- A parity cut attains the optimum over all sign colorings. -/
theorem parity_optimal (a : Bits m → ℝ) :
    ∃ i, ∀ f : Bits m → ℝ, (∀ x, f x * f x = 1) →
      deletions a (parity i) ≤ deletions a f := by
  let W := cube m
  obtain ⟨i, _, hi⟩ := univ.exists_min_image (coeff W a) univ_nonempty
  refine ⟨i, fun f signs => ?_⟩
  have h := sum_le_sum (s := univ) (fun j hj =>
    mul_le_mul_of_nonneg_right (hi j hj) (sq_nonneg (coeff W f j)))
  rw [← mul_sum, parseval, diagonalize] at h
  simp only [pow_two, signs, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have pos : 0 < (Fintype.card (Bits m) : ℝ) := by positivity
  have h' : (Fintype.card (Bits m) : ℝ) * coeff W a i ≤ energy W a f := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [h]
  rw [parity_deletions, deletion_energy]
  unfold W at h'
  linarith only [h']

section Erdos

/-- Sum-free XOR steps give exactly the triangle-free setting of Theorem 1. -/
def SumFreeSteps (S : Finset (Bits m)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, translate x y ∉ S

/-- Each kernel step contributes N/2 monochromatic edges. -/
theorem kernel_deletions (S : Finset (Bits m)) (i : Bits m) :
    deletions (stepIndicator S) (parity i) =
      halfDensity (kernelSteps (cube m) S i) * (Fintype.card (Bits m) : ℝ)^2 / 4 := by
  have hn : 0 < (Fintype.card (Bits m) : ℝ) := by positivity
  rw [parity_deletions, sum_stepIndicator, coeff_difference, step_partition (cube m) S i]
  unfold halfDensity
  field_simp
  ring

/-- Equation (3) of the article for every minimizing parity.
Both densities use the same denominator, half the order of the cube. -/
theorem optimal_cut_halves (S : Finset (Bits m)) (hs : SumFreeSteps S) (i : Bits m)
    (hi : ∀ j, deletions (stepIndicator S) (parity i) ≤
      deletions (stepIndicator S) (parity j)) :
    halfDensity (kernelSteps (cube m) S i) ≤
      halfDensity (crossingSteps (cube m) S i) *
      (1 - halfDensity (crossingSteps (cube m) S i))^2 := by
  let z : Bits m := fun _ => false
  have hz (x : Bits m) : (cube m).sign z x = 1 := by
    change parity z x = 1
    simp [parity, bitSign, z]
  have hzero : z ∉ S := fun h => hs z h z h (show translate z z ∈ S from h)
  apply walsh_halves (cube m) S z i hz hzero hs
  intro j
  have h := hi j
  rw [parity_deletions, parity_deletions] at h
  have hn : 0 < (Fintype.card (Bits m) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  linarith only [h]

/-- The only maximizer of b(1-b)^2 on [0,1] is 1/3, which cannot
be a density in a binary half-space. -/
private theorem dyadic_max (T : Finset (Bits m)) (ht : halfDensity T ≤ 1) :
    halfDensity T * (1 - halfDensity T)^2 < 4/27 := by
  have hn : 0 < (Fintype.card (Bits m) : ℝ) := by positivity
  have ne : 1 - 3 * halfDensity T ≠ 0 := by
    intro h
    have eq : (Fintype.card (Bits m) : ℝ) = 3 * (2 * (T.card : ℝ)) := by
      unfold halfDensity at h
      rw [← mul_div_assoc] at h
      have e := (div_eq_iff hn.ne').mp (sub_eq_zero.mp h).symm
      linarith only [e]
    have natEq : Fintype.card (Bits m) = 3 * (2 * T.card) := by exact_mod_cast eq
    unfold Bits at natEq
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at natEq
    have dvd : 3 ∣ 2^m := ⟨2*T.card, natEq⟩
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dvd)
  have pos := mul_pos (sq_pos_of_ne_zero ne)
    (show 0 < 4 - 3 * halfDensity T by linarith)
  linarith only [pos]

/-- Theorem 1. An optimal cut of the actual XOR graph has strictly
fewer than N²/27 monochromatic edges, without the integer certificate. -/
theorem erdos_bound (S : Finset (Bits m)) (hs : SumFreeSteps S) :
    ∃ i, (∀ f : Bits m → ℝ, (∀ x, f x * f x = 1) →
      deletions (stepIndicator S) (parity i) ≤ deletions (stepIndicator S) f) ∧
      deletions (stepIndicator S) (parity i) < (Fintype.card (Bits m) : ℝ)^2 / 27 := by
  obtain ⟨i, hi⟩ := parity_optimal (stepIndicator S)
  refine ⟨i, hi, ?_⟩
  have cmp := optimal_cut_halves S hs i fun j => hi (parity j) ((cube m).unit j)
  let B := crossingSteps (cube m) S i
  have sub : B ⊆ S := filter_subset _ _
  have bound := sum_free_density (cube m) B fun x hx y hy h =>
    hs x (sub hx) y (sub hy) (sub h)
  have h := cmp.trans_lt (dyadic_max B bound)
  rw [kernel_deletions]
  have hn : 0 < (Fintype.card (Bits m) : ℝ)^2 := by positivity
  linarith only [mul_lt_mul_of_pos_right h hn]

end Erdos

/-- The external certificate supplies the strict sign after averaging.
This step converts the sign, with the paper's normalization, to an
actual cut of the binary graph. -/
theorem certificate_cut {I : Type*} [Fintype I] (a : Bits m → ℝ)
    (f : I → Bits m → Bits m → ℝ) (other : ℝ) (ho : 0 ≤ other)
    (neg : other + ∑ i, test (cube m) 124 a (f i) < 0) :
    ∃ i, deletions a (parity i) < 31 / 1000 * (Fintype.card (Bits m) : ℝ)^2 := by
  obtain ⟨i, hi⟩ := cheap (cube m) 124 a f other ho neg
  refine ⟨i, ?_⟩
  rw [parity_deletions]
  have pos : 0 < (Fintype.card (Bits m) : ℝ) := by positivity
  linarith only [mul_lt_mul_of_pos_left hi pos]

section Clebsch

def axis (j : Fin 4) : Bits 4 := fun k => decide (k = j)

def ones : Bits 4 := fun _ => true

/-- The five distinct steps of the Clebsch graph, each with weight one. -/
def clebsch (s : Bits 4) : ℝ :=
  (if s = ones then 1 else 0) + ∑ j, if s = axis j then 1 else 0

theorem step_sum (g : Bits 4 → ℝ) :
    ∑ s, clebsch s * g s = g ones + ∑ j, g (axis j) := by
  simp only [clebsch, add_mul, sum_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

theorem at_axis (i : Bits 4) (j : Fin 4) :
    parity i (axis j) = bitSign (i j) true := by
  unfold parity
  rw [prod_eq_single j]
  · simp [axis]
  · intro k _ hk
    simp [axis, hk, bitSign]
  · simp

theorem clebsch_count (i : Bits 4) :
    deletions clebsch (parity i) =
      4 * (5 + (parity i ones + ∑ j, bitSign (i j) true)) := by
  have size : (Fintype.card (Bits 4) : ℝ) = 16 := by
    norm_num [Bits]
  have total : ∑ s, clebsch s = 5 := by
    have e := step_sum (fun _ => 1)
    simp at e
    linarith
  have c : coeff (cube 4) clebsch i = parity i ones + ∑ j, bitSign (i j) true := by
    change ∑ s, clebsch s * parity i s = _
    simp only [step_sum, at_axis]
  rw [parity_deletions, size, total, c]
  ring

theorem clebsch_min (i : Bits 4) : 8 ≤ deletions clebsch (parity i) := by
  rw [clebsch_count]
  simp only [parity, ones, Fin.prod_univ_succ, Fin.sum_univ_succ,
    Fin.succ_zero_eq_one]
  cases h₀ : i 0 <;> cases h₁ : i 1 <;> cases h₂ : i 2 <;> cases h₃ : i 3 <;>
    norm_num [bitSign, h₀, h₁, h₂, h₃]

/-- The cost is exactly eight edges, even allowing arbitrary sign cuts. -/
theorem clebsch_sharp :
    deletions clebsch (parity ones) = 8 ∧
    ∀ f : Bits 4 → ℝ, (∀ x, f x * f x = 1) → 8 ≤ deletions clebsch f := by
  constructor
  · rw [clebsch_count]
    norm_num [parity, ones, bitSign]
  · obtain ⟨i, hi⟩ := parity_optimal clebsch
    intro f hf
    exact (clebsch_min i).trans (hi f hf)

end Clebsch

end Cubelike
