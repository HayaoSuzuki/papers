module
public import ChapterTwo.MinorEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.BlockRounding
open Finset

/-- Pulling a coloring back from the seven labels bounds both
expressions used in the block tree estimate. -/
theorem labels {b t B T : ℝ} (cost : B ≤ b) (mass : t ≤ T) :
    B - T/5 ≤ b - t/5 ∧ B - T/10 ≤ b - t/10 := by
  constructor <;> linarith

/-- Along a tight path in the parity double cover, its prefix and the
reverse of its suffix bound the distances to the two lifts. Their sum
cannot be less than one. -/
theorem lift_distances {a b t : ℝ}
    (pre : a ≤ t) (suf : b ≤ 1-t) (cover : 1 ≤ a+b) :
    a = t ∧ b = 1-t := by
  constructor <;> linarith

/-- On the lifted path the chosen sheet has indicator 0, and its
opposite has indicator 1. An arbitrary tie at 1/2 is allowed. -/
theorem one_violation (n : ℕ) (p : ℕ → ℝ) (c : ℕ → Bool)
    (start : p 0 = 0) (finish : p n = 1)
    (step : ∀ i < n, p i < p (i+1))
    (choice : ∀ i ≤ n, if c i then 1/2 ≤ p i else p i ≤ 1/2) :
    (∑ i ∈ range n, if c i = c (i+1) then (0 : ℝ) else 1) = 1 := by
  let f (i : ℕ) : ℝ := if c i then 1 else 0
  have first : c 0 = false := by
    have h := choice 0 (Nat.zero_le n)
    cases h0 : c 0
    · rfl
    · norm_num [h0, start] at h
  have last : c n = true := by
    have h := choice n le_rfl
    cases hn : c n
    · norm_num [hn, finish] at h
    · rfl
  calc
    _ = ∑ i ∈ range n, (f (i+1) - f i) := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      have ha := choice i h.le
      have hb := choice (i+1) h
      have hl := step i h
      cases h0 : c i <;> cases h1 : c (i+1) <;>
        simp [f, h0, h1] at ha hb ⊢
      linarith
    _ = 1 := by rw [sum_range_sub]; simp [f, first, last]

/-- The chosen pivot pays no extra cost for the circuits it meets. -/
theorem missed {ι : Type*} (I : Finset ι) (hit : ι → Bool) (w v k : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hv : ∀ i ∈ I, if hit i then v i = 1 else v i ≤ k i) :
    (∑ i ∈ I, w i * (v i - 1)) ≤
      ∑ i ∈ I, if hit i then 0 else w i * (k i - 1) := by
  apply sum_le_sum
  intro i hi
  have h := hv i hi
  split at h <;> rename_i he
  · simp [he, h]
  · simp only [ite_eq_right he]
    exact mul_le_mul_of_nonneg_left (by linarith) (hw i hi)

/-- Double-count the incidences of circuits with edges avoiding a
specified vertex. The capacity is computed before contraction. -/
theorem omitted_vertex {ι κ : Type*} (I : Finset ι) (E : Finset κ)
    (w k : ι → ℝ) (use : ι → κ → ℝ) (cap : κ → ℝ) {b u : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (random : b ≤ ∑ i ∈ I, w i * (k i/2 - 1))
    (avoid : ∀ i ∈ I, k i - 2 ≤ ∑ e ∈ E, use i e)
    (pack : ∀ e ∈ E, ∑ i ∈ I, w i * use i e ≤ cap e)
    (mantel : ∑ e ∈ E, cap e ≤ u^2/4) :
    b ≤ u^2/8 := by
  have h : 2*b ≤ u^2/4 := by
    calc
      _ ≤ 2 * ∑ i ∈ I, w i * (k i/2 - 1) := by linarith only [random]
      _ ≤ ∑ i ∈ I, w i * ∑ e ∈ E, use i e := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        linarith only [mul_le_mul_of_nonneg_left (avoid i hi) (hw i hi)]
      _ = ∑ e ∈ E, ∑ i ∈ I, w i * use i e := by simp only [mul_sum]; rw [sum_comm]
      _ ≤ _ := (sum_le_sum pack).trans mantel
  linarith only [h]

/-- Zero edges can be shared between different blocks. We charge them
once over the union of all circuits assigned to the collision bound. -/
theorem zero_charge {ι : Type*} (I : Finset ι) (w k z : ι → ℝ)
    {g b R : ℝ} (hg : 5 ≤ g) (hw : ∀ i ∈ I, 0 ≤ w i)
    (length : ∀ i ∈ I, g ≤ z i + k i)
    (random : b ≤ ∑ i ∈ I, w i * (k i/2 - 1))
    (capacity : ∑ i ∈ I, w i * z i ≤ R/4) :
    8*(g-3)*b ≤ R + 4*(g-2)*(∑ i ∈ I, w i*(k i-3)) := by
  have hg' : 0 ≤ 8*(g-3) := by linarith
  calc
    _ ≤ 8*(g-3)*(∑ i ∈ I, w i * (k i/2 - 1)) :=
      mul_le_mul_of_nonneg_left random hg'
    _ ≤ 4*(∑ i ∈ I, w i*z i) + 4*(g-2)*(∑ i ∈ I, w i*(k i-3)) := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      linarith only [mul_le_mul_of_nonneg_left (length i hi) (hw i hi)]
    _ ≤ _ := by linarith only [capacity]

/-- The block can pay for a cut distribution of violation rate a using
the average reciprocal degree on the original cycles. -/
theorem local_budget {g K N A D a b t : ℝ} (hD : 0 < D)
    (cut : b + t ≤ a*K) (cauchy : N^2 ≤ A*D)
    (degree : g^2 * (a*K) * D ≤ 2*N^2) :
    g^2 * (b+t) ≤ 2*A := by
  apply le_of_mul_le_mul_right _ hD
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cut (sq_nonneg g)) hD.le
  linarith only [h, degree, cauchy]

/-- A sufficient condition expressed in the sum of squared component
masses and the mass-weighted excess of projected lengths over three. -/
theorem mixed {P B u R X b₁ b₂ b₃ : ℝ}
    (density : P ≤ 3197/100000)
    (bound : B ≤ P + b₁ + b₂ + b₃)
    (first : b₁ ≤ u/8) (second : 8*((5:ℝ)-3)*b₂ ≤ R + 4*(5-2)*X)
    (budget : 2*u + R + 12*X + 16*b₃ ≤ 803/6250) :
    B ≤ 1/25 := by
  linarith

/-- The branch weights need not sum to one. -/
theorem large_component {ι : Type*} (I : Finset ι) (u : ι → ℝ) {S : ℝ}
    (pos : ∀ i ∈ I, 0 ≤ u i) (mass : ∑ i ∈ I, u i ≤ 1-S) (large : 3/4 ≤ S) :
    ∑ i ∈ I, (u i)^2 ≤ 803/12500 := by
  have h := MinorEntropy.branch_sum I (fun i => (u i)^2) u
    (show (0:ℝ) ≤ 1 by norm_num) mass (fun i hi => ⟨pos i hi, by simp⟩)
  have := (sum_nonneg pos).trans mass
  nlinarith

/-- Off the pivot, color each remaining component red independently with
probability 1/5. The projected triangles come with one common switching. -/
theorem biased_triangles {b t h u : ℝ} (mass : t ≤ 3197/100000)
    (rest : h ≤ u^2/25) (hu : 0 ≤ u) (small : u ≤ 3/8)
    (cut : b ≤ 2*((1/5)^2*(t-h) + ((1/5)^3+(4/5)^3)*h)) :
    b ≤ 9947/1250000 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 3/8+u by linarith)]

/-- Combine the local cut estimates with the degrees of the original
vertices, keeping the packing contribution outside the retained circuits. -/
theorem combine {ι : Type*} (I : Finset ι) (t b A : ι → ℝ)
    {B P g : ℝ} (hg : 0 < g) (rounding : B ≤ P + ∑ i ∈ I, b i)
    (allowance : ∑ i ∈ I, (2*A i - g^2*t i) ≤ 1 - g^2*P)
    (localBound : ∀ i ∈ I, g^2 * (b i + t i) ≤ 2*A i) :
    B ≤ 1/g^2 := by
  have h : g^2 * (∑ i ∈ I, b i) ≤ 1-g^2*P := by
    rw [mul_sum]
    apply le_trans _ allowance
    exact sum_le_sum (fun i hi => by linarith only [localBound i hi])
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h, mul_le_mul_of_nonneg_left rounding (sq_nonneg g)]

end MasterThesis.BlockRounding
