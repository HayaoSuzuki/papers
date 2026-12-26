module

public import Cubelike.Halves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Cubelike
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] (W : Walsh V)

/-- Indicator of a finite set of allowed differences. -/
def stepIndicator (S : Finset V) (s : V) : ℝ := if s ∈ S then 1 else 0

/-- Steps that preserve the color of a parity cut. -/
def kernelSteps (S : Finset V) (i : V) := S.filter fun s => W.sign i s = 1

/-- Steps that change the color of a parity cut. -/
def crossingSteps (S : Finset V) (i : V) := S.filter fun s => W.sign i s = -1

/-- Density in a half of the vertex set, with denominator N/2. -/
def halfDensity (T : Finset V) : ℝ := 2 * T.card / (Fintype.card V : ℝ)

theorem sum_stepIndicator (S : Finset V) : ∑ s, stepIndicator S s = (S.card : ℝ) := by
  simp [stepIndicator]

omit [Fintype V] in
private theorem sign_cases (i s : V) : W.sign i s = 1 ∨ W.sign i s = -1 :=
  eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [pow_two, W.unit, one_pow])

omit [Fintype V] in
private theorem sign_upper (i s : V) : W.sign i s ≤ 1 := by
  rcases sign_cases W i s with e | e <;> linarith

private theorem coeff_bound (S : Finset V) (j : V) :
    coeff W (stepIndicator S) j ≤ S.card := by
  rw [← sum_stepIndicator S]
  exact sum_le_sum fun s _ => mul_le_of_le_one_right (by unfold stepIndicator; split <;> simp)
    (sign_upper W j s)

private theorem coeff_const (S : Finset V) (j : V) (c : ℝ)
    (h : ∀ s ∈ S, W.sign j s = c) :
    coeff W (stepIndicator S) j = S.card * c := by
  rw [← sum_stepIndicator S, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ S
  · rw [h s hs]
  · simp [stepIndicator, hs]

private theorem coeff_split (S : Finset V) (i j : V) :
    coeff W (stepIndicator S) j =
      coeff W (stepIndicator (kernelSteps W S i)) j +
      coeff W (stepIndicator (crossingSteps W S i)) j := by
  unfold coeff
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases sign_cases W i s with h | h <;>
    norm_num [stepIndicator, kernelSteps, crossingSteps, h]

private theorem coeff_shift (S : Finset V) (i j : V) :
    coeff W (stepIndicator S) (W.shift i j) =
      coeff W (stepIndicator (kernelSteps W S i)) j -
      coeff W (stepIndicator (crossingSteps W S i)) j := by
  unfold coeff
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [W.symm _ s, W.linear, W.symm s i, W.symm s j]
  rcases sign_cases W i s with h | h <;>
    norm_num [stepIndicator, kernelSteps, crossingSteps, h]

private theorem coeff_halves (S : Finset V) (i : V) :
    coeff W (stepIndicator (kernelSteps W S i)) i = (kernelSteps W S i).card ∧
    coeff W (stepIndicator (crossingSteps W S i)) i = -((crossingSteps W S i).card : ℝ) := by
  constructor
  · simpa using coeff_const W (kernelSteps W S i) i 1 fun _ h => (mem_filter.mp h).2
  · simpa using coeff_const W (crossingSteps W S i) i (-1) fun _ h => (mem_filter.mp h).2

theorem coeff_difference (S : Finset V) (i : V) :
    coeff W (stepIndicator S) i =
      (kernelSteps W S i).card - ((crossingSteps W S i).card : ℝ) := by
  rw [coeff_split W S i, (coeff_halves W S i).1, (coeff_halves W S i).2, sub_eq_add_neg]

theorem step_partition (S : Finset V) (i : V) :
    (S.card : ℝ) = (kernelSteps W S i).card + ((crossingSteps W S i).card : ℝ) := by
  rw [← sum_stepIndicator S, ← sum_stepIndicator, ← sum_stepIndicator, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases sign_cases W i s with h | h <;>
    norm_num [stepIndicator, kernelSteps, crossingSteps, h]

private theorem step_square (S : Finset V) :
    ∑ j, (coeff W (stepIndicator S) j)^2 = (Fintype.card V : ℝ) * S.card := by
  rw [parseval, ← sum_stepIndicator S]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  unfold stepIndicator
  split <;> simp

private theorem step_cubic (S : Finset V)
    (hs : ∀ x ∈ S, ∀ y ∈ S, W.shift x y ∉ S)
    (A B : Finset V) (ha : A ⊆ S) (hb : B ⊆ S) :
    ∑ j, coeff W (stepIndicator A) j * (coeff W (stepIndicator B) j)^2 = 0 := by
  rw [diagonalize]
  suffices energy W (stepIndicator A) (stepIndicator B) = 0 by rw [this, mul_zero]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · have h : W.shift x y ∉ A := fun h => hs x (hb hx) y (hb hy) (ha h)
      simp [stepIndicator, h]
    · simp [stepIndicator, hy]
  · simp [stepIndicator, hx]

/-- A step in the kernel pairs crossing steps with distinct nonsteps
on the same side. Hence the crossing steps occupy at most N/4 points. -/
private theorem crossing_bound (S : Finset V) (z i : V)
    (hz : ∀ x, W.sign z x = 1) (hi : z ≠ i)
    (hs : ∀ x ∈ S, ∀ y ∈ S, W.shift x y ∉ S)
    (hk : (kernelSteps W S i).Nonempty) :
    4 * ((crossingSteps W S i).card : ℝ) ≤ Fintype.card V := by
  obtain ⟨u, hu⟩ := hk
  obtain ⟨us, ui⟩ := mem_filter.mp hu
  let B := crossingSteps W S i
  have h (s : V) : 2 * (stepIndicator B s + stepIndicator B (W.shift u s)) ≤
      1 - W.sign i s := by
    by_cases h₁ : s ∈ B
    · obtain ⟨hS, he⟩ := mem_filter.mp h₁
      have h₂ : W.shift u s ∉ B := fun h => hs u us s hS (mem_filter.mp h).1
      norm_num [stepIndicator, h₁, h₂, he]
    by_cases h₂ : W.shift u s ∈ B
    · have he : W.sign i (W.shift u s) = -1 := (mem_filter.mp h₂).2
      rw [W.linear, ui, one_mul] at he
      norm_num [stepIndicator, h₁, h₂, he]
    simp [stepIndicator, h₁, h₂, sign_upper W i s]
  have ortho : ∑ s, W.sign i s = 0 := by
    have e := orthogonal W z i
    simp_rw [W.symm _ z, hz, one_mul, W.symm _ i, ite_eq_right hi] at e
    exact e
  have bound := sum_le_sum (s := univ) fun s _ => h s
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp (W.shift u) (stepIndicator B),
    sum_stepIndicator, sum_sub_distrib, ortho] at bound
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at bound
  change 4 * (B.card : ℝ) ≤ Fintype.card V
  linarith only [bound]

/-- Full-space Walsh coefficients count each kernel character twice.
The two distinguished indices are the trivial and minimizing parities.
All hypotheses of the moment bound follow from sum-freeness and minimality. -/
theorem walsh_halves (S : Finset V) (z i : V)
    (hz : ∀ x, W.sign z x = 1) (hzS : z ∉ S)
    (hs : ∀ x ∈ S, ∀ y ∈ S, W.shift x y ∉ S)
    (hmin : ∀ j, coeff W (stepIndicator S) i ≤ coeff W (stepIndicator S) j) :
    halfDensity (kernelSteps W S i) ≤
      halfDensity (crossingSteps W S i) * (1 - halfDensity (crossingSteps W S i))^2 := by
  let A := kernelSteps W S i
  let B := crossingSteps W S i
  let a : ℝ := A.card
  let b : ℝ := B.card
  let N : ℝ := Fintype.card V
  have : Nonempty V := ⟨z⟩
  have hn : 0 < N := by unfold N; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  change 2*a/N ≤ 2*b/N * (1 - 2*b/N)^2
  by_cases hk : A.Nonempty
  case neg =>
    have : a = 0 := by simp [a, not_nonempty_iff_eq_empty.mp hk]
    rw [this, mul_zero, zero_div]
    positivity
  have ha : 0 < a := Nat.cast_pos.mpr (card_pos.mpr hk)
  have d : coeff W (stepIndicator S) i = a - b := coeff_difference W S i
  have hab : a ≤ b := by
    have bound := sum_le_sum (s := univ) fun j _ => hmin j
    have inv := inversion W (stepIndicator S) z
    simp_rw [W.symm _ z, hz, mul_one] at inv
    rw [sum_const, card_univ, nsmul_eq_mul, inv, d] at bound
    have empty : stepIndicator S z = 0 := by simp [stepIndicator, hzS]
    rw [empty] at bound
    exact sub_nonpos.mp (le_of_mul_le_mul_left bound hn)
  have hi : z ≠ i := by
    have : 0 < B.card := (Nat.cast_pos (α := ℝ)).mp (ha.trans_le hab)
    obtain ⟨s,h⟩ := card_pos.mp this
    have e : W.sign i s = -1 := (mem_filter.mp h).2
    intro eq
    rw [← eq, hz] at e
    norm_num at e
  have asub : A ⊆ S := filter_subset _ _
  have bsub : B ⊆ S := filter_subset _ _
  let x := coeff W (stepIndicator A)
  let y := coeff W (stepIndicator B)
  have hm (j : V) : -(b-a + x j) ≤ y j := by
    have h := hmin j
    rw [d, coeff_split W S i] at h
    change a-b ≤ x j + y j at h
    linarith
  have hp (j : V) : y j ≤ b-a + x j := by
    have h := hmin (W.shift i j)
    rw [d, coeff_shift W S i] at h
    change a-b ≤ x j - y j at h
    linarith
  have xz : x z = a := by simpa [x, a] using coeff_const W A z 1 fun s _ => hz s
  have yz : y z = b := by simpa [y, b] using coeff_const W B z 1 fun s _ => hz s
  have h := halves_of_moments hn ha hab (crossing_bound W S z i hz hi hs hk)
    x y z i hi xz yz (coeff_halves W S i).1 (coeff_halves W S i).2
    (coeff_bound W A) hm hp (step_square W A) (step_square W B)
    (step_cubic W S hs A A asub asub) (step_cubic W S hs A B asub bsub)
  calc
    _ ≤ 2*(b*(1-2*b/N)^2)/N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hn.le
    _ = _ := by ring

/-- Translation by an element of a sum-free set gives a disjoint copy. -/
theorem sum_free_density (T : Finset V)
    (ht : ∀ x ∈ T, ∀ y ∈ T, W.shift x y ∉ T) :
    halfDensity T ≤ 1 := by
  by_cases h : T.Nonempty
  case neg => simp [halfDensity, not_nonempty_iff_eq_empty.mp h]
  obtain ⟨x, hx⟩ := h
  have : Nonempty V := ⟨x⟩
  have step (y : V) : stepIndicator T y + stepIndicator T (W.shift x y) ≤ 1 := by
    by_cases hy : y ∈ T
    · simp [stepIndicator, hy, ht x hx y hy]
    · simp [stepIndicator, hy]
      split <;> simp
  have bound := sum_le_sum (s := univ) fun y _ => step y
  rw [sum_add_distrib, Equiv.sum_comp (W.shift x) (stepIndicator T),
    sum_stepIndicator, sum_const, card_univ, nsmul_eq_mul, mul_one] at bound
  exact (div_le_iff₀ (by positivity : 0 < (Fintype.card V : ℝ))).mpr (by linarith)

end Cubelike
