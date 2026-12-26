module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.PathPacking
open Finset

variable {ι κ : Type*}

/-- The last draw in the prefix is independent of both internal vertices. -/
theorem path_probe (I : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (p : ι → ι → ℝ) (x g : κ → ℝ) (t : ℝ)
    (hx : ∑ k ∈ J, x k = 1) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ J, (w i * w j * p i j) * (x k * (1 - t * g k))) =
      (∑ i ∈ I, ∑ j ∈ I, w i * w j * p i j) * (1 - t * ∑ k ∈ J, x k * g k) := by
  have h : ∑ k ∈ J, x k * (1 - t * g k) = 1 - t * ∑ k ∈ J, x k * g k := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hx, mul_sum]
    simp only [mul_left_comm t]
  simp only [← mul_sum, h, ← sum_mul]

/-- A second family of squares is only used in the upper bound. -/
theorem score_bound (I : Finset ι) (mass a s t b : ι → ℝ)
    (base : 0 ≤ ∑ i ∈ I, mass i * a i) (sq₁ : 0 ≤ ∑ i ∈ I, mass i * s i)
    (sq₂ : 0 ≤ ∑ i ∈ I, mass i * t i)
    (cap : ∀ i ∈ I, mass i * (a i + s i + t i) ≤ mass i * b i) :
    0 ≤ ∑ i ∈ I, mass i * (a i + s i) ∧
    ∑ i ∈ I, mass i * (a i + s i) ≤ ∑ i ∈ I, mass i * b i := by
  have h := sum_le_sum cap
  simp only [mul_add, sum_add_distrib] at h ⊢
  exact ⟨add_nonneg base sq₁, (le_add_of_nonneg_right sq₂).trans h⟩

/-- At t = θ(k+1), this is the cost of allowing ρ unpaid paths
per ordered pair, before multiplication by ρ. -/
noncomputable def majorant (t s a : ℝ) : ℝ := (s + a)^2 / (4 * s * (1 + t * s))

theorem majorant_bounds (a : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 ≤ majorant t s a ∧ a * (1 - t * a) ≤ majorant t s a ∧
    4 * t * (a * (1 - t * a)) ≤ 1 := by
  unfold majorant
  refine ⟨by positivity, ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 4 * s * (1 + t * s))).mpr
    nlinarith only [sq_nonneg ((1 + 2 * t * s) * a - s)]
  · nlinarith only [sq_nonneg (1 - 2 * t * a)]

/-- Only a strict positive deficit can contribute. Subtracting the
allowed mass from p before summation locates pairs with many paths. -/
noncomputable def excess (a p ρ : ℝ) : ℝ := if 0 < a then max 0 (p - ρ) else 0

theorem pointwise {a p ρ z t s : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ ρ) (hs : 0 < s) (ht : 0 < t)
    (hz : 0 ≤ z) (cap : z ≤ p * (1 - t * a)) :
    z * a - ρ * majorant t s a ≤ p * max 0 a ∧
    4 * t * (z * a - ρ * majorant t s a) ≤ excess a p ρ := by
  obtain ⟨h₀, h₁, h₂⟩ := majorant_bounds a hs ht
  have hg := mul_nonneg hr h₀
  by_cases ha : 0 < a
  · rw [excess, ite_eq_left ha, max_eq_right ha.le]
    have hz' := mul_le_mul_of_nonneg_right cap ha.le
    constructor
    · linarith only [hz', hg, mul_nonneg (mul_nonneg hp ht.le) (sq_nonneg a)]
    have h : z * a - ρ * majorant t s a ≤ (p - ρ) * (a * (1 - t * a)) := by
      linarith only [hz', mul_le_mul_of_nonneg_left h₁ hr]
    by_cases hpr : ρ ≤ p
    · rw [max_eq_right (sub_nonneg.mpr hpr)]
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * t),
        mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hpr)]
    · have hcap := mul_le_mul_of_nonneg_left h₁ hp
      have hneg : z * a - ρ * majorant t s a ≤ 0 := by
        linarith only [hz', hcap, mul_le_mul_of_nonneg_right (le_of_not_ge hpr) h₀]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (le_max_left _ _)
  · rw [excess, ite_eq_right ha, max_eq_left (le_of_not_gt ha), mul_zero]
    have h := sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hz (le_of_not_gt ha)).trans hg)
    exact ⟨h, mul_nonpos_of_nonneg_of_nonpos (by positivity) h⟩

/-- Combine the pointwise inequality with a strict bound on the
expectation of the signed score. The indices are ordered nonedges. -/
theorem many_paths (I : Finset ι) (m a p z : ι → ℝ) {ρ t s γ : ℝ}
    (hm : ∀ i ∈ I, 0 ≤ m i) (hp : ∀ i ∈ I, 0 ≤ p i)
    (hr : 0 ≤ ρ) (hs : 0 < s) (ht : 0 < t)
    (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ p i * (1 - t * a i))
    (cert : γ < ∑ i ∈ I, m i * (z i * a i - ρ * majorant t s (a i))) :
    γ < ∑ i ∈ I, m i * (p i * max 0 (a i)) ∧
    4 * t * γ < ∑ i ∈ I, m i * excess (a i) (p i) ρ := by
  have h := fun i hi => pointwise (hp i hi) hr hs ht (hz i hi).1 (hz i hi).2
  refine ⟨cert.trans_le (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (h i hi).1 (hm i hi)), ?_⟩
  apply (mul_lt_mul_of_pos_left cert (by positivity : 0 < 4 * t)).trans_le
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi).2 (hm i hi)

/-- A proper cut of both neighborhoods followed by independent fair
colors outside the union gives the endpoint bound. -/
theorem endpoint_load {M p : ℝ}
    (density : M ≤ 3197/20000) (cut : 1/25 ≤ (M - p)/2) : p < 2/25 := by
  linarith

/-- K is the mass of crossing edges and H is the mass outside both
neighborhoods. The outside degree sum charges H twice. -/
theorem edge_load {a b r K L H : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (parts : a + b = 1 - r) (cut : 1/25 ≤ L + H) (cross : K ≤ 3/25)
    (inside : 0 ≤ L) (rest : 0 ≤ H) (outside : K + 2 * H ≤ 463/1000 * r) :
    a * b - L + K ≤ 109/500 := by
  have prod : a * b ≤ (1 - r)^2 / 4 := by
    rw [← parts]
    nlinarith only [sq_nonneg (a - b)]
  by_cases h : r ≤ 13/50
  · nlinarith only [prod, cut, outside, rest, hr, h, mul_nonneg hr (sub_nonneg.mpr h)]
  by_cases h' : r ≤ 11/25
  · have hr₁ := le_of_not_ge h
    nlinarith only [prod, cut, cross, outside, hr₁, h',
      mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr h')]
  · have hr₂ := le_of_not_ge h'
    nlinarith only [prod, cross, inside, hr₂, hr',
      mul_nonneg (sub_nonneg.mpr hr₂) (sub_nonneg.mpr hr')]

/-- Per-pair payments need only cover the excess over the allowance. -/
theorem price_bound (I : Finset ι) (m a p f : ι → ℝ) {ρ η A B : ℝ}
    (hm : ∀ i ∈ I, 0 ≤ m i) (hf : ∀ i ∈ I, 0 ≤ f i)
    (cover : ∀ i ∈ I, 0 < a i → p i ≤ ρ + f i)
    (loads : ∑ i ∈ I, m i * f i ≤ 2/25 * A + 109/500 * B)
    (large : η < 2 * ∑ i ∈ I, m i * excess (a i) (p i) ρ) :
    η < 2 * (2/25 * A + 109/500 * B) := by
  apply large.trans_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ loads
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hm i hi)
  by_cases h : 0 < a i
  · rw [excess, ite_eq_left h]
    exact max_le (hf i hi) (by linarith only [cover i hi h])
  · rw [excess, ite_eq_right h]
    exact hf i hi

/-- The five bits record the neighbors of one vertex in cyclic order.
Along the five diagonals, at most two pairs have different bits. -/
theorem diagonal_boundary {a b c d e : ℕ}
    (hab : a + b ≤ 1) (hbc : b + c ≤ 1) (hcd : c + d ≤ 1)
    (hde : d + e ≤ 1) (hea : e + a ≤ 1) :
    (a + c - 2 * min a c) + (c + e - 2 * min c e) +
    (e + b - 2 * min e b) + (b + d - 2 * min b d) +
    (d + a - 2 * min d a) ≤ 2 := by
  omega

theorem diagonal_deficit {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hc : 0 ≤ c) :
    max 0 ((a + b) / 5 - c) ≤ (a + b - 2 * c) / 5 := by
  apply max_le <;> linarith

/-- Each five-cycle is counted in both directions for every diagonal.
Use its weight only if at least one diagonal has a positive deficit. -/
theorem pentagon_mass (I : Finset ι) (w h : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hh : ∀ i ∈ I, h i ≤ 2/5)
    (cert : 1/1000000 < ∑ i ∈ I, 2 * w i * h i) :
    1/800000 < ∑ i ∈ I, w i := by
  have H : (∑ i ∈ I, 2 * w i * h i) ≤ ∑ i ∈ I, 2 * w i * (2/5) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi)
      (mul_nonneg (by norm_num) (hw i hi))
  rw [← sum_mul, ← mul_sum] at H
  linarith only [cert, H]

/-- With at least two classes, one fixed outside vertex restricts each
other class to n-3 choices. If all private paths have two outside
vertices, two nonempty opposite classes are singletons. -/
theorem private_bound {n count : ℕ} (hn : 20 ≤ n)
    (cases : count ≤ 5 * (n - 3) ∨ count ≤ 4 * (n - 3) + 2) :
    1000 * count ≤ 218 * n^2 := by
  have h : 1000 * (5 * (n - 3)) ≤ 218 * n^2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 20 + k - 3 = 17 + k by omega]
    nlinarith
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) h

section Exchange

/-- Paths are represented by their sets of four unordered pairs. -/
def packing (R : ι → Finset κ) (M : Finset ι) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (R p) (R q)

/-- A private path for q can be added as soon as q is removed. -/
theorem insert_path [DecidableEq ι] (R : ι → Finset κ) {M : Finset ι} (pack : packing R M)
    {p : ι} (free : ∀ r ∈ M, Disjoint (R p) (R r)) :
    packing R (insert p M) := by
  intro a ha b hb h
  rcases mem_insert.mp ha with rfl | ha'
  · rcases mem_insert.mp hb with rfl | hb
    · exact (h rfl).elim
    · exact free _ hb
  · rcases mem_insert.mp hb with rfl | hb
    · exact (free _ ha').symm
    · exact pack a ha' b hb h

/-- Different private classes for the same selected path cross.
Otherwise removing that path and inserting the two candidates
increases the cardinality by one. -/
theorem exchange [DecidableEq ι] (R : ι → Finset κ) {P M : Finset ι}
    (sub : M ⊆ P) (pack : packing R M)
    (best : ∀ S ⊆ P, packing R S → #S ≤ #M) {q p t : ι}
    (hq : q ∈ M) (hp : p ∈ P) (ht : t ∈ P) (diff : p ≠ t)
    (hitp : ¬ Disjoint (R p) (R q)) (hitt : ¬ Disjoint (R t) (R q))
    (fp : ∀ r ∈ M.erase q, Disjoint (R p) (R r))
    (ft : ∀ r ∈ M.erase q, Disjoint (R t) (R r)) :
    ¬ Disjoint (R p) (R t) := by
  intro h
  have smaller : packing R (M.erase q) := fun a ha b hb =>
    pack a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  have hnew := insert_path R (insert_path R smaller ft) (p := p) (by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact h
    · exact fp r hr)
  have hsub : insert p (insert t (M.erase q)) ⊆ P :=
    insert_subset hp (insert_subset ht ((erase_subset _ _).trans sub))
  have absent : ∀ z : ι, ¬ Disjoint (R z) (R q) → z ∉ M.erase q := by
    intro z hz he
    obtain ⟨hne, hm⟩ := mem_erase.mp he
    exact hz (pack z hm q hq hne)
  have hp' : p ∉ insert t (M.erase q) := by simp [diff, absent p hitp]
  have bound := best _ hsub hnew
  rw [card_insert_of_notMem hp', card_insert_of_notMem (absent t hitt),
    card_erase_of_mem hq] at bound
  omega

/-- Every candidate hits the selected set. The extra payment is 1
when the number of occupied pairs on the path is exactly 1. -/
theorem count_hits (M : Finset ι) (v : ι → ℕ) (h : 0 < ∑ r ∈ M, v r) :
    2 ≤ ∑ r ∈ M, (v r + if (∑ u ∈ M, v u) = 1 then v r else 0) := by
  by_cases h₁ : (∑ r ∈ M, v r) = 1
  · simp only [ite_eq_left h₁, sum_add_distrib]
    rw [h₁]
  · simp only [ite_eq_right h₁, add_zero]
    omega

/-- Use 734/1000 for the sum of the four loads and 218/1000
for the private paths. The incidence matrix counts common pairs. -/
theorem packing_size (P M : Finset ι) (inc : ι → ι → ℕ) (n : ℕ)
    (cover : ∀ p ∈ P, 0 < ∑ r ∈ M, inc p r)
    (load : ∀ r ∈ M, 1000 * (∑ p ∈ P, inc p r) ≤ 734 * n^2)
    (single : ∀ r ∈ M, 1000 * (∑ p ∈ P,
      if (∑ u ∈ M, inc p u) = 1 then inc p r else 0) ≤ 218 * n^2) :
    2000 * #P ≤ 952 * n^2 * #M := by
  have bound := sum_le_sum (s := P) fun p hp => count_hits M (inc p) (cover p hp)
  rw [sum_const, smul_eq_mul, sum_comm (s := P)] at bound
  have h : (∑ r ∈ M, 1000 * (∑ p ∈ P, (inc p r +
      if (∑ u ∈ M, inc p u) = 1 then inc p r else 0))) ≤ ∑ _r ∈ M, 952 * n^2 := by
    refine sum_le_sum fun r hr => ?_
    rw [sum_add_distrib, mul_add]
    linarith only [load r hr, single r hr]
  rw [← mul_sum, sum_const, smul_eq_mul, mul_comm (#M)] at h
  linarith only [h, bound]

end Exchange

end MasterThesis.PathPacking
