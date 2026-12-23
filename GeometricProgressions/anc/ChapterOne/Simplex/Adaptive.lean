module
public import ChapterOne.Simplex.FaceInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Thresholds certified by choosing a coordinate separately at each scale. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation.Adaptive
open SmoothProof Repeat

def extended3 := six ++
  [6144,7776,8192,9216,12288,13824,16384,18432,19683,
   24576,27648,32768,36864,39366,49152,55296,59049,73728,
   78732,98304,110592,118098,131072,147456,165888,177147]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem grid3 : Lower 6 3 (cost extended3) :=
  certify (by decide) axis3 six_lower
    (by decide +kernel)

def loss3 : ℚ :=
  2/3 * (value (powers 3 U3) + gain 2 196608 (powers 3 U3) extended3) +
  1/3 * gain 5 800 extended3 thirty + 4/15 * gain 7 324 thirty last

set_option maxRecDepth 4000 in
theorem exact3 : 1 - loss3 = 597662515296343333/777568418242560000 := by decide +kernel

theorem inside3 : (loss3 : ℝ) ≤ 8/35 * series (PrimeSet.tau 210 3) := by
  have ha := (change_base Nat.prime_two Nat.prime_three (by decide) axis3).lower (by decide) (by decide)
  have h₀ : ∀ x ∈ (powers 3 U3), 0 < x := by decide +kernel
  have h₂ : ∀ x ∈ extended3, 0 < x := by decide +kernel
  have h₅ : ∀ x ∈ thirty, 0 < x := by decide +kernel
  have h₇ : ∀ x ∈ last, 0 < x := by decide +kernel
  have a := propagate (p := 2) (t := 196608) (by decide) (by decide) (by decide) (by decide)
    ha (fun _ _ => rfl) grid3 h₀ h₂ (by decide +kernel)
  have b := propagate (p := 5) (M := 6) (t := 800) (by decide) (by decide) (by decide) (by decide)
    (splice_lower (t := 196608) (by decide) grid3) (fit _ _ _ (by decide)) thirty_lower
    h₂ h₅ (by decide +kernel)
  have c := propagate (p := 7) (M := 30) (t := 324) (by decide) (by decide) (by decide) (by decide)
    (splice_lower (t := 800) (by decide) thirty_lower) (fit _ _ _ (by decide)) last_lower
    h₅ h₇ (by decide +kernel)
  have d := upper (by decide) (by decide) (splice_lower (t := 324) (by decide) last_lower)
  rw [← from_table (by decide) (by decide) ha h₀] at a
  norm_num only [Nat.cast_ofNat,show 2*3 = (6:ℕ) by decide,show 5*6 = (30:ℕ) by decide,
    show 7*30 = (210:ℕ) by decide] at a b c
  simp only [loss3,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  linarith only [a,b,c,d]

def extended4 := L4 ++
  [4374,5832,6912,8192,8748,13122,17496,20736,24576,
   26244,32768,39366,52488,62208,73728,78732,98304,118098,
   131072,157464,186624,221184,236196,294912,354294,393216,472392,
   559872,663552,708588,884736,1062882,1179648,1417176,1594323,1769472,
   2097152,2125764,2654208,3188646,3538944,4194304]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem grid4 : Lower 6 4 (cost extended4) :=
  certify (by decide) axis4 ((with_tail (by decide) table4 repeat4).lower (by decide) (by decide))
    (by decide +kernel)

def loss4 := two_loss 4251528 (powers 2 U4) extended4

theorem inside4 : (loss4 : ℝ) ≤ Density.weight 6 * series (PrimeSet.tau 6 4) :=
  short (t := 4251528) (by decide) axis4 grid4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def extended5 := L5 ++
  [4608,6912,13824,16384,20736,32768,41472,62208,82944,
   124416,165888,248832,331776]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem grid5 : Lower 6 5 (cost extended5) :=
  certify (by decide) axis5 ((with_tail (by decide) table5 repeat5).lower (by decide) (by decide))
    (by decide +kernel)

def loss5 := two_loss 373248 (powers 2 U5) extended5

theorem inside5 : (loss5 : ℝ) ≤ Density.weight 6 * series (PrimeSet.tau 6 5) :=
  short (t := 373248) (by decide) axis5 grid5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def extended6 := L6 ++
  [18432,27648,32768,55296,65536,98304,131072,196608,262144,
   393216,524288]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem grid6 : Lower 6 6 (cost extended6) :=
  certify (by decide) axis6 ((with_tail (by decide) table6 repeat6).lower (by decide) (by decide))
    (by decide +kernel)

def loss6 := two_loss 589824 (powers 2 U6) extended6

theorem inside6 : (loss6 : ℝ) ≤ Density.weight 6 * series (PrimeSet.tau 6 6) :=
  short (t := 589824) (by decide) axis6 grid6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MasterThesis.Simplex.Propagation.Adaptive
