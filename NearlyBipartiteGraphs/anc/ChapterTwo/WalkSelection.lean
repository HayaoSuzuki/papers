module

public import ChapterTwo.DiagonalBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.WalkSelection
open Finset

variable {V I : Type*} [Fintype I] [DecidableEq I]

/-- Repetitions are allowed when minimizing over finite tuples. -/
def energy (W : V → V → ℝ) (f : I → V) : ℝ := ∑ i, ∑ j, W (f i) (f j)

def row (W : V → V → ℝ) (f : I → V) (i : I) (v : V) : ℝ :=
  ∑ j ∈ univ.erase i, W v (f j)

theorem split (W : V → V → ℝ) (sym : ∀ u v, W u v = W v u)
    (diag : ∀ v, W v v = 1) (f : I → V) (i : I) :
    energy W f = 1 + 2 * row W f i (f i) +
      ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, W (f j) (f k) := by
  have single (j : I) : ∑ k, W (f j) (f k) =
      W (f i) (f j) + ∑ k ∈ univ.erase i, W (f j) (f k) := by
    rw [sum_erase_eq_sub (mem_univ i), sym (f i) (f j)]
    ring
  unfold energy
  rw [← sum_erase_add _ _ (mem_univ i), sum_congr rfl (fun j _ => single j),
      sum_add_distrib, single i, diag]
  unfold row
  ring

/-- Replacing one coordinate does not lower its off-diagonal row sum. -/
theorem minimal (I : Type*) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (W : V → V → ℝ) (sym : ∀ u v, W u v = W v u) (diag : ∀ v, W v v = 1) :
    ∃ f : I → V, (∀ g : I → V, energy W f ≤ energy W g) ∧
        ∀ i v, row W f i (f i) ≤ row W f i v := by
  classical
  obtain ⟨f, _, hf⟩ := univ.exists_min_image (energy W : (I → V) → ℝ) univ_nonempty
  refine ⟨f, fun g => hf g (mem_univ _), ?_⟩
  intro i v
  let g := Function.update f i v
  have sub : ∀ j ∈ univ.erase i, g j = f j :=
    fun _ h => Function.update_of_ne (mem_erase.mp h).1 _ _
  have mid : row W g i (g i) = row W f i v := by
    refine sum_congr rfl fun j hj => ?_
    rw [sub j hj, show g i = v from Function.update_self _ _ _]
  have rest : (∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, W (g j) (g k)) =
      ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, W (f j) (f k) := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    rw [sub j hj, sub k hk]
  have h := hf g (mem_univ _)
  rw [split W sym diag f i, split W sym diag g i, rest, mid] at h
  linarith only [h]

/-- Compare one coordinate with a uniformly chosen replacement. -/
theorem mean_compare {J : Type*} [Fintype J] (W : V → V → ℝ)
    (f : I → V) (i : I) (g : J → V)
    (localMin : ∀ v, row W f i (f i) ≤ row W f i v) :
    (Fintype.card J : ℝ) * row W f i (f i) ≤
      ∑ j ∈ univ.erase i, ∑ k, W (g k) (f j) := by
  rw [sum_comm]
  simpa only [sum_const, card_univ, nsmul_eq_mul, row] using
    sum_le_sum (s := univ) fun k _ => localMin (g k)

/-- A minimizing long tuple has a uniform bound at all points of its support. -/
theorem rows_small [Nonempty I] [Fintype V] [Nonempty V] (W : V → V → ℝ)
    (sym : ∀ u v, W u v = W v u) (diag : ∀ v, W v v = 1)
    (nn : ∀ u v, 0 ≤ W u v) (g : I → V) {c : ℝ}
    (cost : energy W g + Fintype.card I < (Fintype.card I : ℝ)^2 * c) :
    ∃ f : I → V, ∀ j, ∑ i, W (f i) (f j) < Fintype.card I * c := by
  obtain ⟨f, opt, minimalAt⟩ := minimal I W sym diag
  refine ⟨f, fun j => ?_⟩
  have h := mean_compare W f j f (minimalAt j)
  have upper : (∑ u ∈ univ.erase j, ∑ i, W (f i) (f u)) ≤ energy W f := by
    unfold energy
    rw [sum_comm]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) (fun _ _ _ => nn _ _)
  have hr : row W f j (f j) = (∑ i, W (f i) (f j)) - 1 := by
    unfold row
    rw [sum_erase_eq_sub (mem_univ _), diag]
    exact congrArg (· - (1 : ℝ)) (sum_congr rfl fun _ _ => sym _ _)
  rw [hr] at h
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (Fintype.card I))
  linarith only [h.trans (upper.trans (opt g)), cost]

omit [DecidableEq I] in
/-- Using the long tuple as a distribution for the single-coordinate
replacement controls every row in a shorter tuple. -/
theorem short_rows (J : Type*) [Fintype J] [DecidableEq J] [Nontrivial J]
    [Nonempty I] (W : V → V → ℝ)
    (sym : ∀ u v, W u v = W v u) (diag : ∀ v, W v v = 1)
    (f : I → V) {c : ℝ}
    (bound : ∀ j, ∑ i, W (f i) (f j) < Fintype.card I * c) :
    ∃ g : J → V, ∀ j, row W g j (g j) < (Fintype.card J - 1 : ℝ) * c := by
  let Z := fun i j => W (f i) (f j)
  obtain ⟨b, _, hb⟩ := minimal J Z (fun _ _ => sym _ _) (fun _ => diag _)
  refine ⟨f ∘ b, fun j => ?_⟩
  have h := mean_compare Z b j id (hb j)
  obtain ⟨i, hi⟩ := exists_ne j
  have hne : (univ.erase j).Nonempty := ⟨i, mem_erase.mpr ⟨hi,mem_univ _⟩⟩
  have z := h.trans_lt (sum_lt_sum_of_nonempty hne fun k _ => bound (b k))
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card J), Nat.cast_one] at z
  change row Z b j (b j) < _
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (Fintype.card I))
  linarith only [z]

/-- Replication removes the diagonal error of the longer tuple without
changing the original pair distribution. -/
theorem select (J : Type*) [Fintype J] [DecidableEq J] [Nontrivial J]
    [Fintype V] [Nonempty V] (W : V → V → ℝ)
    (sym : ∀ u v, W u v = W v u) (diag : ∀ v, W v v = 1)
    (nn : ∀ u v, 0 ≤ W u v) {c : ℝ}
    (cost : ∑ u, ∑ v, W u v < (Fintype.card V : ℝ)^2 * c) :
    ∃ g : J → V, ∀ j, row W g j (g j) < (Fintype.card J - 1 : ℝ) * c := by
  classical
  let d : ℝ := (Fintype.card V : ℝ)^2 * c - ∑ u, ∑ v, W u v
  have pos : 0 < d := sub_pos.mpr cost
  obtain ⟨m, hm⟩ := exists_nat_gt ((Fintype.card V : ℝ) / d)
  have mp : 0 < (m : ℝ) := (div_nonneg (Nat.cast_nonneg _) pos.le).trans_lt hm
  have : NeZero m := ⟨ne_of_gt (by exact_mod_cast mp)⟩
  let p : V × Fin m → V := Prod.fst
  have count : energy W p = (m : ℝ)^2 * (∑ u, ∑ v, W u v) := by
    simp only [energy, p, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum]
    ring
  have scaled : energy W p + Fintype.card (V × Fin m) <
      (Fintype.card (V × Fin m) : ℝ)^2 * c := by
    rw [count, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have l := mul_lt_mul_of_pos_left ((div_lt_iff₀ pos).mp hm) mp
    unfold d at l
    linarith only [l]
  obtain ⟨f, hf⟩ := rows_small W sym diag nn p scaled
  exact short_rows J W sym diag f hf

theorem entry_le (W : V → V → ℝ) (nn : ∀ u v, 0 ≤ W u v)
    (g : I → V) {i j : I} (ne : j ≠ i) :
    W (g i) (g j) ≤ row W g i (g i) :=
  single_le_sum (f := fun k => W (g i) (g k))
    (fun _ _ => nn _ _) (mem_erase.mpr ⟨ne,mem_univ _⟩)

theorem distinct (W : V → V → ℝ) (nn : ∀ u v, 0 ≤ W u v)
    (diag : ∀ v, W v v = 1) {g : I → V} (h : ∀ i, row W g i (g i) < 1) :
    Function.Injective g := by
  intro i j hEq
  by_contra hn
  have t := (entry_le W nn g (Ne.symm hn)).trans_lt (h i)
  rw [hEq, diag] at t
  exact (lt_irrefl _ t)

end MasterThesis.WalkSelection
