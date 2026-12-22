module
public import ChapterOne.Smooth.PropagationBase
public import ChapterOne.Smooth.Refined
public import ChapterOne.Smooth.Rank7At315
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The three replacement counts balance at 5184, 800 and 324. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation
open SmoothProof

def six := steps3 ++ [3072,3888,4096,4608]
def thirty := steps5 ++ [400,432,480,500,512,576,625,648,729,768]
def last := steps7 ++ [200,225,240,245,252,256,294,315]

theorem six_lower : Lower 6 3 (cost six) := by
  have ht : Table (6^16) 0 six := Tail.append_table SmoothProof.table3
    ⟨bound_3_3072,bound_3_3888,bound_3_4096,bound_3_4608,trivial⟩
  exact of_valid ht.valid

theorem thirty_lower : Lower 30 3 (cost thirty) := by
  have ht : Table (30^16) 0 thirty := Tail.append_table SmoothProof.table5
    ⟨bound_5_400,bound_5_432,bound_5_480,bound_5_500,bound_5_512,bound_5_576,
     bound_5_625,bound_5_648,bound_5_729,bound_5_768,trivial⟩
  exact of_valid ht.valid

theorem last_lower : Lower 210 3 (cost last) := by
  have ht : Table (210^16) 0 last := Tail.append_table SmoothProof.table7
    ⟨bound_7_200,bound_7_225,bound_7_240,bound_7_245,bound_7_252,bound_7_256,
     bound_7_294,bound_7_315,trivial⟩
  exact of_valid ht.valid

lemma fit {u : ℕ} (M k : ℕ) (L : List ℕ) {t : ℕ} (h : t ≤ u) :
    ∀ x ≤ t, splice M k u L x = cost L x := fun _ hx => ite_eq_left (hx.trans h)

def internal : ℚ :=
  2/3 * (value axis + gain 2 5184 axis six) +
  1/3 * gain 5 800 six thirty + 4/15 * gain 7 324 thirty last

set_option maxRecDepth 4000 in
theorem exact_internal : 1 - internal = 14008332732870083/18224259802560000 := by decide +kernel

theorem internal_le : (internal : ℝ) ≤ 8/35 * series (PrimeSet.tau 210 3) := by
  have h₀ : ∀ x ∈ axis, 0 < x := by decide +kernel
  have h₂ : ∀ x ∈ six, 0 < x := by decide +kernel
  have h₅ : ∀ x ∈ thirty, 0 < x := by decide +kernel
  have h₇ : ∀ x ∈ last, 0 < x := by decide +kernel
  have a := propagate (p := 2) (t := 5184) (by decide) (by decide) (by decide) (by decide)
    axis_lower (fun _ _ => rfl) six_lower h₀ h₂ (by decide +kernel)
  have b := propagate (p := 5) (M := 6) (t := 800) (by decide) (by decide) (by decide) (by decide)
    (splice_lower (t := 5184) (by decide) six_lower) (fit _ _ _ (by decide)) thirty_lower
    h₂ h₅ (by decide +kernel)
  have c := propagate (p := 7) (M := 30) (t := 324) (by decide) (by decide) (by decide) (by decide)
    (splice_lower (t := 800) (by decide) thirty_lower) (fit _ _ _ (by decide)) last_lower
    h₅ h₇ (by decide +kernel)
  have d := upper (by decide) (by decide) (splice_lower (t := 324) (by decide) last_lower)
  rw [← from_table (by decide) (by decide) axis_lower h₀] at a
  norm_num only [Nat.cast_ofNat,show 2*3 = (6:ℕ) by decide,show 5*6 = (30:ℕ) by decide,
    show 7*30 = (210:ℕ) by decide] at a b c
  simp only [internal,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  linarith only [a,b,c,d]

end MasterThesis.Simplex.Propagation
