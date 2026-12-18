module
public import ChapterOne.Simplex.Deletion
public import ChapterOne.Simplex.DensityAsymptotic
public import ChapterOne.Simplex.PackingOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second term in the extremal upper density, for rational or integer ratios. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Filter Topology Density

variable {d B : ℕ}

/-- A finite construction. All deletions are charged, including exceptional seeds. -/
theorem finite_lower (hd : 500 ≤ d) (hs : 2*d*(2*d) ≤ 2^(d/1000))
    (lo : 2^d*3^B ≤ 3^d) (hi : 3^d < 2^d*3^(B+1)) (N : ℕ) :
    ∃ A : Set ℕ, GPFree A (d+1) ∧
      N ≤ countA A N + (∑ u ∈ seeds 6 0 N, F d B (N/u)) + N/4^d +
        ∑ r ∈ Icc 4 N, N/r^d := by
  have hh (u : ℕ) : ∃ C, #C ≤ F d B (N/u) ∧
      (N/u < cutoff d → Truncated d (N/u) C) := by
    by_cases h : N/u < cutoff d
    · obtain ⟨C,hc,ht⟩ := big_cover hd lo hi h
      exact ⟨C,hc,fun _ => ht⟩
    exact ⟨∅,by simp,fun hx => (h hx).elim⟩
  choose C hc ht using hh
  refine ⟨good d N C,free_of_ratio (by omega) ?_,?_⟩
  · exact fun _ _ _ => good_misses (by omega) ht
  · exact (good_count hc).trans
      (Nat.add_le_add (Nat.add_le_add le_rfl (small_card hs)) (powers_card d N))

def IntFree (A : Set ℕ) (d : ℕ) :=
  ∀ a r : ℕ, 0 < a → 1 < r → ∃ t ≤ d, a * r^t ∉ A

/-- Here d is one less than the length. -/
def integerAlpha (d : ℕ) := sSup {x | ∃ A, IntFree A d ∧ upperDensity A = x}

lemma int_axes {A : Set ℕ} (h : IntFree A d) : AvoidsAxes A d :=
  fun a r ha hr => h a r ha (by omega)

lemma int_bound (hd : 2 ≤ d) (lo : 2^d*3^B ≤ 3^d) (hi : 3^d < 2^d*3^(B+1)) :
    alpha (d+1) ≤ integerAlpha d ∧ integerAlpha d ≤ 1 - defect d B := by
  have up {A} (h : IntFree A d) : upperDensity A ≤ 1 - defect d B :=
    le_sub_comm.mp (defect_le (packing_holes_axes hd lo hi (int_axes h)))
  constructor
  · apply csSup_le
    · exact ⟨upperDensity ∅, ∅, fun _ _ _ _ _ => ⟨0,by omega,by simp⟩,rfl⟩
    rintro _ ⟨A,hA,rfl⟩
    apply le_csSup
    · exact ⟨1 - defect d B,by rintro _ ⟨S,hs,rfl⟩; exact up hs⟩
    refine ⟨A,?_,rfl⟩
    intro a r ha hr
    obtain ⟨t,ht,hm⟩ := hA (fun i => a*r^i) r (by exact_mod_cast hr) (by simpa)
      (by intro i _; push_cast; rw [pow_succ]; ring)
    exact ⟨t,by omega,hm⟩
  · apply csSup_le
    · exact ⟨upperDensity ∅, ∅, fun _ _ _ _ => ⟨0,by omega,by simp⟩,rfl⟩
    rintro _ ⟨A,hA,rfl⟩
    exact up hA

def index (d : ℕ) := (exists_B d).choose

theorem index_spec (d : ℕ) :
    2^d*3^(index d) ≤ 3^d ∧ 3^d < 2^d*3^(index d+1) := (exists_B d).choose_spec

theorem density_upper {A} (hd : 2 ≤ d) (hf : GPFree A (d+1)) :
    upperDensity A ≤ 1 - defect d (index d) :=
  le_sub_comm.mp (defect_le (packing_holes hd (index_spec d).1 (index_spec d).2 hf))

/-- The same pair of bounds holds for both extremal problems. -/
theorem sandwich : ∀ᶠ d : ℕ in atTop,
    1 - defect d (index d) - (1+tailC)/4^d ≤ alpha (d+1) ∧
    alpha (d+1) ≤ integerAlpha d ∧ integerAlpha d ≤ 1 - defect d (index d) := by
  filter_upwards [eventually_ge_atTop 500,eventually_sq] with d hd hs
  obtain ⟨lo,hi⟩ := index_spec d
  exact ⟨reverse_limit (by omega) (finite_lower hd hs lo hi),int_bound (by omega) lo hi⟩

def coefficient (d : ℕ) :=
  min ((3 : ℝ) ^ Int.fract (d * angle)) (4 - (3 : ℝ) ^ Int.fract (d * angle)) / 6

lemma defect_formula (d : ℕ) :
    defect d (index d) = 1/2^(d+1) + coefficient d / 3^d := by
  rw [defect,rho_fract (index_spec d).1 (index_spec d).2]
  rfl

/-- A uniform, two-sided version of the O(4^(-d)) remainder. -/
theorem expansion (a : ℕ → ℝ) (ha : ∀ d, a d = alpha (d+1) ∨ a d = integerAlpha d) :
    ∀ᶠ d in atTop, 0 ≤ 1 - a d - (1/2^(d+1) + coefficient d / 3^d) ∧
      1 - a d - (1/2^(d+1) + coefficient d / 3^d) ≤ (1+tailC)/4^d := by
  filter_upwards [sandwich] with d h
  rw [← defect_formula]
  obtain ⟨h₁,h₂,h₃⟩ := h
  rcases ha d with e|e <;> rw [e] <;> constructor <;> linarith

theorem cluster_set (a : ℕ → ℝ) (ha : ∀ d, a d = alpha (d+1) ∨ a d = integerAlpha d)
    (x : ℝ) : MapClusterPt x atTop (fun d : ℕ => 3^d * (1 - a d - 1/2^(d+1))) ↔
      x ∈ Set.Icc (1/6 : ℝ) (1/3) := by
  apply cluster_iff index_spec
  apply scaled_limit a index
  simpa only [defect_formula] using expansion a ha

end MasterThesis.Simplex
