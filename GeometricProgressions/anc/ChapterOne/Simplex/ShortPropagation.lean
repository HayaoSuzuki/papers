module
public import ChapterOne.Simplex.PropagationRanks
import Mathlib.Tactic.NormNum

/-! Keep extra dyadic ranks past the face used in the first repetition. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation
open Exponents Repeat

def K4 := [8,64,1024,2048,32768,262144,4194304,8388608,134217728,1073741824]
def K5 := [16,512,16384,524288,1048576,2097152,67108864]
def K6 := [32,1024,65536,2097152,67108864,536870912]

theorem ranks4 : Ranks 2 4 0 K4 := by
  have hk : 3 ≤ 4 := by decide
  have a : mixed 4 0 ≤ 3 := (mixed_le_cutoff hk _).trans (by decide)
  have b : mixed 4 1 ≤ 6 := (mixed_le_cutoff hk _).trans (by decide)
  have c : mixed 4 2 ≤ 10 := (mixed_le_cutoff hk _).trans (by decide)
  have d : mixed 4 3 ≤ 11 := by
    have h := gap_bound (k := 4) (b := 3) hk (by decide) 1 (by
      intro u lo hi
      by_cases h : u ≤ 3
      · exact ⟨u,lo,h,dvd_refl _⟩
      · rw [show u = 4 by omega]
        exact ⟨2,by decide,by decide,by decide⟩)
    omega
  exact ⟨dyadic hk a,dyadic hk b,dyadic hk c,dyadic hk d,
    dyadic hk (join hk d a),dyadic hk (join hk d b),
    dyadic hk (join hk d c),dyadic hk (join hk d d),dyadic hk (join hk d (join hk d a)),
    dyadic hk (join hk d (join hk d b)),trivial⟩

theorem ranks5 : Ranks 2 5 0 K5 := by
  have hk : 3 ≤ 5 := by decide
  have h := (show Nat.Prime 5 by decide).minFac_eq
  have a : mixed 5 0 ≤ 4 := (mixed_le_cutoff hk _).trans (by rw [cutoff,h]; decide)
  have b : mixed 5 1 ≤ 9 := (mixed_le_cutoff hk _).trans (by rw [cutoff,h]; decide)
  have e : mixed 5 4 ≤ 20 := (mixed_le_cutoff hk _).trans (by rw [cutoff,h]; decide)
  have f : mixed 5 5 ≤ 21 := by have := odd_next hk (by decide); omega
  exact ⟨dyadic hk a,dyadic hk b,dyadic hk (join hk b a),dyadic hk (join hk b b),
    dyadic hk e,dyadic hk f,dyadic hk (join hk f a),trivial⟩

theorem ranks6 : Ranks 2 6 0 K6 := by
  have hk : 3 ≤ 6 := by decide
  have a : mixed 6 0 ≤ 5 := (mixed_le_cutoff hk _).trans (by decide)
  have b : mixed 6 1 ≤ 10 := (mixed_le_cutoff hk _).trans (by decide)
  have e : mixed 6 4 ≤ 26 := by
    have := gap_bound (k := 6) (b := 4) hk (by decide) 5 (by
      intro u lo hi
      rw [show u = 6 by omega]
      exact ⟨2,by decide,by decide,by decide⟩)
    omega
  have f : mixed 6 5 ≤ 29 := by
    have := gap_bound (k := 6) (b := 5) hk (by decide) 1 (by
      intro u lo hi
      by_cases h : u ≤ 5
      · exact ⟨u,lo,h,dvd_refl _⟩
      · rw [show u = 6 by omega]
        exact ⟨2,by decide,by decide,by decide⟩)
    omega
  exact ⟨dyadic hk a,dyadic hk b,dyadic hk (join hk b a),dyadic hk (join hk b b),
    dyadic hk e,dyadic hk f,trivial⟩

def L4 := [8,24,48,54,81,128,192,243,384,486,729,768,972,1458,1944,2304,2916]
def L5 := [16,48,96,162,324,512,768,1536,2304]
def L6 := [32,96,243,486,972,1024,1944,2592,3072,6144,9216]

theorem loss4 : (two_loss 2916 K4 L4 : ℝ) ≤ Density.weight 6 * series (PrimeSet.tau 6 4) :=
  two_lower (by decide) ranks4 (with_tail (by decide) table4 repeat4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem loss5 : (two_loss 2304 K5 L5 : ℝ) ≤ Density.weight 6 * series (PrimeSet.tau 6 5) :=
  two_lower (by decide) ranks5 (with_tail (by decide) table5 repeat5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem loss6 : (two_loss 9216 K6 L6 : ℝ) ≤ Density.weight 6 * series (PrimeSet.tau 6 6) :=
  two_lower (by decide) ranks6 (with_tail (by decide) table6 repeat6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MasterThesis.Simplex.Propagation
