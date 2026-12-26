import Cubelike
import Mathlib.Tactic.NormNum

-- Check the public theorems of the library after lake build.
#print axioms Cubelike.orthogonal
#print axioms Cubelike.inversion
#print axioms Cubelike.parseval
#print axioms Cubelike.diagonalize
#print axioms Cubelike.positive
#print axioms Cubelike.two_trials
#print axioms Cubelike.ordinary
#print axioms Cubelike.test_identity
#print axioms Cubelike.test_nonneg
#print axioms Cubelike.cheap
#print axioms Cubelike.correlation
#print axioms Cubelike.transfer
#print axioms Cubelike.budget
#print axioms Cubelike.dense_bound
#print axioms Cubelike.four_good
#print axioms Cubelike.extend
#print axioms Cubelike.rare_pairs
#print axioms Cubelike.outside_step
#print axioms Cubelike.outside_cost
#print axioms Cubelike.translate_budget
#print axioms Cubelike.fiber_bound
#print axioms Cubelike.fiber_budget
#print axioms Cubelike.halves_of_moments
#print axioms Cubelike.sum_stepIndicator
#print axioms Cubelike.coeff_difference
#print axioms Cubelike.step_partition
#print axioms Cubelike.walsh_halves
#print axioms Cubelike.sum_free_density
#print axioms Cubelike.involution
#print axioms Cubelike.separate_bits
#print axioms Cubelike.deletion_energy
#print axioms Cubelike.parity_deletions
#print axioms Cubelike.parity_optimal
#print axioms Cubelike.kernel_deletions
#print axioms Cubelike.optimal_cut_halves
#print axioms Cubelike.erdos_bound
#print axioms Cubelike.certificate_cut
#print axioms Cubelike.step_sum
#print axioms Cubelike.at_axis
#print axioms Cubelike.clebsch_count
#print axioms Cubelike.clebsch_min
#print axioms Cubelike.clebsch_sharp

open Cubelike Finset
open scoped Classical

-- Empty step sets need no positive-density assumption, even for one vertex.
example :
    ∃ i : Bits 0, deletions (stepIndicator ∅) (parity i) < 1/27 := by
  obtain ⟨i, _, hi⟩ := erdos_bound (m := 0) ∅ (by simp [SumFreeSteps])
  exact ⟨i, by simpa [Bits] using hi⟩

-- The same one-step graph has densities (0,1) at its optimal cut,
-- but (1,0) at the constant coloring. The minimizing premise matters.
example :
    let u : Bits 1 := fun _ => true
    let z : Bits 1 := fun _ => false
    let S := ({u} : Finset (Bits 1))
    SumFreeSteps S ∧
      halfDensity (kernelSteps (cube 1) S u) = 0 ∧
      halfDensity (crossingSteps (cube 1) S u) = 1 ∧
      halfDensity (kernelSteps (cube 1) S z) = 1 ∧
      halfDensity (crossingSteps (cube 1) S z) = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [SumFreeSteps, mem_singleton, forall_eq]
    exact fun h => Bool.false_ne_true (congrFun h 0)
  · norm_num [kernelSteps, crossingSteps, halfDensity, show (cube 1).sign = parity from rfl,
      parity, bitSign, Finset.filter_singleton, Bits]

-- The Clebsch example has positive kernel density and attains equality.
example :
    let C := ({ones, axis 0, axis 1, axis 2, axis 3} : Finset (Bits 4))
    halfDensity (kernelSteps (cube 4) C ones) = 1/8 ∧
      halfDensity (crossingSteps (cube 4) C ones) = 1/2 := by
  have h : parity ones ones = 1 := by norm_num [parity, ones, bitSign]
  have e (j : Fin 4) : parity ones (axis j) = -1 := by rw [at_axis]; rfl
  have size : ({axis 0, axis 1, axis 2, axis 3} : Finset (Bits 4)).card = 4 := by decide
  norm_num [kernelSteps, crossingSteps, halfDensity, show (cube 4).sign = parity from rfl,
    h, e, Finset.filter_insert, Finset.filter_singleton, size, Bits]
