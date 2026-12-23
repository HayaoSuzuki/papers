module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.WalkCover
open Finset Real

/-- Weighted Cauchy bound on the supported positions in a walk.
The hypothesis on the quadratic sum follows by counting the marks at each vertex. -/
theorem degree_cover {ι : Type*} (I : Finset ι) (y d : ι → ℝ)
    (pos : ∀ i ∈ I, 0 < d i)
    (mass : ∑ i ∈ I, d i * (y i)^2 ≤ 2) :
    (∑ i ∈ I, y i)^2 ≤ 2 * ∑ i ∈ I, 1 / d i := by
  let Y := ∑ i ∈ I, y i
  have one (i) (hi : i ∈ I) :
      4*Y*y i ≤ Y^2 * (d i * (y i)^2) + 4*(1/d i) := by
    have hd := pos i hi
    field_simp
    linarith only [sq_nonneg (Y*d i*y i-2)]
  have tot := sum_le_sum one
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at tot
  change Y^2 ≤ _
  change 4*Y*Y ≤ _ at tot
  linarith only [tot,mul_le_mul_of_nonneg_left mass (sq_nonneg Y)]

/-- A direct sum of two disjoint weight vectors has the claimed mass
when scaled by their respective sums divided by the Euclidean norm. -/
theorem combine {A B : ℝ} (hb : 0 < B) :
    let c := √(A^2+B^2)
    (A/c)^2 + (B/c)^2 = 1 ∧ ((A/c)*A+(B/c)*B)^2 = A^2+B^2 := by
  let c := √(A^2+B^2)
  have hc : 0 < c := by unfold c; positivity
  have eq : c^2 = A^2+B^2 := sq_sqrt (by positivity)
  change (A/c)^2 + (B/c)^2 = 1 ∧ ((A/c)*A+(B/c)*B)^2 = A^2+B^2
  have val : A/c*A+B/c*B = c := by field_simp; linarith only [eq]
  rw [val,div_pow,div_pow,← add_div,← eq,div_self (by positivity : c^2 ≠ 0)]
  exact ⟨rfl,rfl⟩

/-- Entries of the table of remaining cases, by column. -/
def listed (g h b : ℕ) : Bool :=
  match h with
  | 2 => decide ((b = 0 ∧ 9 ≤ g) ∨ (b = 1 ∧ 19 ≤ g))
  | 3 => decide ((b = 0 ∧ 11 ≤ g) ∨ (b = 1 ∧ 15 ≤ g) ∨ (b = 2 ∧ g = 21))
  | 4 => decide ((b = 0 ∧ 13 ≤ g) ∨ (b = 1 ∧ 15 ≤ g) ∨ (b = 2 ∧ 19 ≤ g) ∨ (b = 3 ∧ g = 21))
  | 5 => decide ((b ≤ 2 ∧ 17 ≤ g) ∨ (b = 3 ∧ g = 21))
  | _ => false

/-- True exactly when both general estimates fall short of g²+1. -/
def remaining (g h b : ℕ) : Bool :=
  decide (2*(g+2*h-2+2*b)^2 < (h+1)*(g^2+1) ∧ (2*h-1)^2 < g*h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem small_table : ∀ i : Fin 9, ∀ j : Fin 4, ∀ b : Fin 5,
    remaining (5+2*i.val) (2+j.val) b.val =
      listed (5+2*i.val) (2+j.val) b.val := by
  decide +kernel

/-- Every later column entry is excluded by the comparison at b = 4. -/
theorem table (i : Fin 9) (j : Fin 4) (b : ℕ) :
    remaining (5+2*i.val) (2+j.val) b =
      listed (5+2*i.val) (2+j.val) b := by
  by_cases hb : b < 5
  · exact small_table i j ⟨b,hb⟩
  have done4 : ∀ i : Fin 9, ∀ j : Fin 4,
      listed (5+2*i.val) (2+j.val) 4 = false := by decide +kernel
  have doneB : listed (5+2*i.val) (2+j.val) b = false := by
    have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    rcases this with h|h|h|h <;> simp [h,listed] <;> omega
  rw [doneB]
  have prev : remaining (5+2*i.val) (2+j.val) 4 = false :=
    (small_table i j ⟨4,by decide⟩).trans (done4 i j)
  simp only [remaining,decide_eq_false_iff_not] at prev ⊢
  rintro ⟨a,d⟩
  apply prev
  refine ⟨lt_of_le_of_lt ?_ a,d⟩
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)

set_option maxRecDepth 8192 in
/-- Each remaining entry meets the size and span conditions of the
corresponding paragraph of the proof. -/
theorem routes : ∀ i : Fin 9, ∀ j : Fin 4, ∀ k : Fin 4,
    let g := 5+2*i.val
    let h := 2+j.val
    let b := k.val
    listed g h b = true →
      (b = 0 ∧ 2*h+2 ≤ g-2) ∨
      (b = 1 ∧ 3 ≤ h ∧ 9 ≤ g) ∨
      (b = 1 ∧ h = 2 ∧ 17 ≤ g) ∨
      (b = 2 ∧ 3 ≤ h ∧ 17 ≤ g) ∨
      (b = 3 ∧ 4 ≤ h ∧ g = 21) := by
  decide +kernel

/-- Twice the squared weight in the middle-four construction. -/
def twiceSquare (i : ℕ) : ℕ := if 2 ≤ i ∧ i ≤ 5 then 1 else 2

theorem middle_four : ∀ i : Fin 4,
    twiceSquare i.val + twiceSquare (i.val+2) + twiceSquare (i.val+4) = 4 := by
  decide +kernel

/-- Gain in the large-span cases including the parity split for h = 6. -/
theorem large_span {g h : ℝ} (hg : g ≤ 21)
    (span : 7 ≤ h ∨ (h = 6 ∧ g ≤ 19)) :
    g^2+1 ≤ (g-1)^2 + 2*(2*h-1)^2/h := by
  have hh : 6 ≤ h := by rcases span with hp|hp <;> linarith
  have hp : 0 < h := by linarith
  have gain : 8*h-8 ≤ 2*(2*h-1)^2/h := by
    rw [le_div_iff₀ hp]
    linarith
  rcases span with h1|h1 <;> linarith

theorem parity_split :
    6*((57:ℝ)/100)^2 ≤ 2 ∧ 5*((63:ℝ)/100)^2 ≤ 2 ∧
    21^2+1 ≤ (21-1:ℝ)^2+(6*(57/100)+5*(63/100))^2 := by
  norm_num

/-- Gains from the short walks of lengths g+2, g+4 and g+6. -/
theorem short_gain {g h : ℝ} (hi : g ≤ 21) (hh : 3 ≤ h) :
    g^2+1 ≤ (g-3/10)^2 + 2*(2*h-1)^2/h ∧
    (4 ≤ h → g^2+1 ≤ (g-1/2)^2 + 2*(2*h-1)^2/h) := by
  have hp : 0 < h := by linarith
  have a : 50/3 ≤ 2*(2*h-1)^2/h := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (h-3)]
  constructor
  · nlinarith
  intro h4
  have b : 49/2 ≤ 2*(2*h-1)^2/h := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (h-4)]
  nlinarith

theorem weights :
    (816:ℝ)/1000 ≤ √((2:ℝ)/3) ∧ (707:ℝ)/1000 ≤ √((1:ℝ)/2) ∧
    (632:ℝ)/1000 ≤ √((2:ℝ)/5) := by
  exact ⟨le_sqrt_of_sq_le (by norm_num),le_sqrt_of_sq_le (by norm_num),
    le_sqrt_of_sq_le (by norm_num)⟩

/-- Integer loss bounds in thousandths given the arc counts. -/
theorem bonus :
    4*293 < 1300 ∧ 16*184 < 3300 ∧
    (∀ w : Fin 5, (7+w.val)*293 + 2*(3-w.val)*184 < 3300) ∧
    27*184 < 5500 ∧ 12*293+3*184+4*293 < 5500 ∧
    (∀ w : Fin 6, (9+w.val)*368 + min 7 (2*(4-w.val))*293 ≤ 5438) := by
  decide +kernel

/-- The two four-step walks to the cycle force the two old labels
to differ by two, with the odd orientation chosen for d. -/
theorem attachment {g d : ℕ} (hg : 7 ≤ g) (oddg : Odd g) (odd : Odd d)
    (range : d < g) (first : g ≤ d+4) (second : 3 ≤ d → g ≤ d-2+4) :
    d = g-2 := by
  obtain ⟨a,ha⟩ := oddg
  obtain ⟨b,hb⟩ := odd
  omega

/-- A second shortcut at a length-g compression cannot reach past
the first h+1 steps of the complementary arc. -/
theorem reach {h c d : ℕ} (span : c+d ≤ 2*h)
    (noShorter : d ≤ c+2) : d ≤ h+1 := by
  omega

/-- Once the missing pairs have been counted, the inconsistent
edges among exceptional vertices must have zero cost. -/
theorem repair {g R m ε : ℝ} (hg : 0 < g) (hr : 0 ≤ R) (hm : 0 ≤ m)
    (size : ε ≤ 2/(3*g^2)) (bad : R ≤ ε*m)
    (missing : 35*g/48*m ≤ 16/15*g^3*R) : R = 0 := by
  have bound := bad.trans (mul_le_mul_of_nonneg_right size hm)
  field_simp at bound
  have h := mul_le_mul_of_nonneg_left bound hg.le
  have zero : g^3*R ≤ 0 := by linarith only [h,missing]
  exact le_antisymm (le_of_mul_le_mul_left (by simpa using zero : g^3*R ≤ g^3*0)
    (by positivity)) hr

/-- A deficit of more than 2/(3g²) on a shortest cycle gives
strictly more than g²+1/3 in the reciprocal-degree sum. -/
theorem cover_gap {g D T : ℝ} (hg : 0 < g) (hd : 0 < D)
    (deficit : D < 2-2/(3*g^2)) (cs : g^2 ≤ T*D) :
    g^2+1/3 < 2*T := by
  have hp : 0 < g^2+1/3 := by positivity
  have m := mul_lt_mul_of_pos_left deficit hp
  have less : (g^2+1/3)*(2-2/(3*g^2)) ≤ 2*g^2 := by
    field_simp
    linarith
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [m,less,cs]

end MasterThesis.WalkCover
