module

public import ChapterOne.Simplex.NumericTransfer
public import ChapterOne.Simplex.Numeric3
public import ChapterOne.Simplex.Numeric4
public import ChapterOne.Simplex.Numeric5
public import ChapterOne.Simplex.Numeric6

/-! Exact rational upper bounds from the finite 2,3-smooth thresholds.
The lists end with the last charged threshold, so the argument does not
require optimality or any information about later jumps. -/

public section
namespace MasterThesis.Simplex
open Density Numeric

variable {A : Set ℕ}

theorem table3 : Table 3 0 [4,9,16,18,32,36,64,81,96,128,144] :=
  ⟨by decide, bound_3_4, by decide, bound_3_9, by decide, bound_3_16,
   by decide, bound_3_18, by decide, bound_3_32, by decide, bound_3_36,
   by decide, bound_3_64, by decide, bound_3_81, by decide, bound_3_96,
   by decide, bound_3_128, by decide, bound_3_144, trivial⟩

theorem table4 : Table 4 0 [8,24,48,54,81,128,192,243,384,486,729,768,972] :=
  ⟨by decide, bound_4_8, by decide, bound_4_24, by decide, bound_4_48,
   by decide, bound_4_54, by decide, bound_4_81, by decide, bound_4_128,
   by decide, bound_4_192, by decide, bound_4_243, by decide, bound_4_384,
   by decide, bound_4_486, by decide, bound_4_729, by decide, bound_4_768,
   by decide, bound_4_972, trivial⟩

theorem table5 : Table 5 0 [16,48,96,162,324,512,768] :=
  ⟨by decide, bound_5_16, by decide, bound_5_48, by decide, bound_5_96,
   by decide, bound_5_162, by decide, bound_5_324, by decide, bound_5_512,
   by decide, bound_5_768, trivial⟩

theorem table6 : Table 6 0 [32,96,243,486,972,1024,1944,2592,3072] :=
  ⟨by decide, bound_6_32, by decide, bound_6_96, by decide, bound_6_243,
   by decide, bound_6_486, by decide, bound_6_972, by decide, bound_6_1024,
   by decide, bound_6_1944, by decide, bound_6_2592, by decide, bound_6_3072, trivial⟩

private lemma sixth : Nat.totient 6 = 2 := by decide

theorem upperDensity_three (hf : GPFree A 3) : upperDensity A ≤ 24973 / 31104 := by
  refine (table3.upper hf).trans ?_
  norm_num [Numeric.mass, weight, sixth]

theorem upperDensity_four (hf : GPFree A 4) : upperDensity A ≤ 514361 / 559872 := by
  refine (table4.upper hf).trans ?_
  norm_num [Numeric.mass, weight, sixth]

theorem upperDensity_five (hf : GPFree A 5) : upperDensity A ≤ 40003 / 41472 := by
  refine (table5.upper hf).trans ?_
  norm_num [Numeric.mass, weight, sixth]

theorem upperDensity_six (hf : GPFree A 6) : upperDensity A ≤ 20383 / 20736 := by
  refine (table6.upper hf).trans ?_
  norm_num [Numeric.mass, weight, sixth]

/-- Each decimal in the table is the least multiple of 10^(-9) above the fraction. -/
theorem rounding :
    ((802887088 : ℝ) < 10^9 * (24973/31104) ∧ 10^9 * (24973/31104 : ℝ) ≤ 802887089) ∧
    ((918711776 : ℝ) < 10^9 * (514361/559872) ∧ 10^9 * (514361/559872 : ℝ) ≤ 918711777) ∧
    ((964578510 : ℝ) < 10^9 * (40003/41472) ∧ 10^9 * (40003/41472 : ℝ) ≤ 964578511) ∧
    ((982976466 : ℝ) < 10^9 * (20383/20736) ∧ 10^9 * (20383/20736 : ℝ) ≤ 982976467) := by
  norm_num

end MasterThesis.Simplex
