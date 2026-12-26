module

public import ChapterTwo.MatchingLoads
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.MatchingReciprocals
open Finset CoverMatching ForcedMatch MatchingLoads

theorem charge {k size : ℕ} (a : 0 < k) (b : k ≤ size+1)
    (P : Prop) [Decidable P] (free : ¬P → k ≤ size) (two : P → 2 ≤ k) :
    1/(size : ℝ) ≤ 1/(k : ℝ) + (if P then 1 else 0)/((k : ℝ)*(k-1)) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast a
  by_cases m : P
  · have t : (2 : ℝ) ≤ k := by exact_mod_cast two m
    have v : (k : ℝ) ≤ size + 1 := by exact_mod_cast b
    have w : (0 : ℝ) < k-1 := by linarith
    simp only [m, ↓reduceIte]
    calc
      _ ≤ 1/((k : ℝ)-1) := one_div_le_one_div_of_le w (by linarith)
      _ = _ := by field_simp; ring
  · simp only [m, ↓reduceIte, zero_div, add_zero]
    exact one_div_le_one_div_of_le hp (by exact_mod_cast free m)

theorem combine {t k h b : ℕ} (p : 0 < k) (base : t*t ≤ k*h)
    (nz : b ≠ 0 → 2 ≤ k ∧ t*((k-1)*t+b) ≤ (k-1)*(k*h)) :
    (t : ℝ) * (t/(k : ℝ) + b/((k : ℝ)*(k-1))) ≤ h := by
  have kp : (0 : ℝ) < k := by exact_mod_cast p
  by_cases z : b = 0
  · rw [z, Nat.cast_zero, zero_div, add_zero, ← mul_div_assoc]
    exact (div_le_iff₀ kp).mpr (by rw [mul_comm (h : ℝ)]; exact_mod_cast base)
  obtain ⟨two,neq⟩ := nz z
  have t2 : (2 : ℝ) ≤ k := by exact_mod_cast two
  have q : (0 : ℝ) < k-1 := by linarith
  have w : (t : ℝ)*(((k-1 : ℕ) : ℝ)*t+b) ≤ ((k-1 : ℕ) : ℝ)*(k*h) := by
    exact_mod_cast neq
  rw [Nat.cast_sub p,Nat.cast_one] at w
  field_simp
  linarith only [w]

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem matching_bound (E : Finset (V × V)) (ne : E.Nonempty) :
    ∃ M : V × V → Finset (V × V),
      (∀ e ∈ E, M e ⊆ E ∧ Matching (M e) ∧ e ∈ M e) ∧
      (E.card : ℝ) * (∑ e ∈ E, 1/((M e).card : ℝ)) ≤ total E := by
  classical
  obtain ⟨L,R,h⟩ := least_exists E
  let k := L.card+R.card
  have kp : 0 < k := by
    obtain ⟨e,he⟩ := ne
    unfold k
    rcases h.1 e he with a|a
    · have := card_pos.mpr (show L.Nonempty from ⟨_,a⟩)
      omega
    have := card_pos.mpr (show R.Nonempty from ⟨_,a⟩)
    omega
  have two (e : V × V) (d : Double E e) : 2 ≤ k := by
    obtain ⟨A,B,g,l,r⟩ := d
    have a := card_pos.mpr (show A.Nonempty from ⟨_,l⟩)
    have b := card_pos.mpr (show B.Nonempty from ⟨_,r⟩)
    exact le_trans (Nat.add_le_add a b) (g.2 L R h.1)
  have build (e : V × V) : ∃ M : Finset (V × V), e ∈ E →
      M ⊆ E ∧ Matching M ∧ e ∈ M ∧ k ≤ M.card+1 ∧ (¬Double E e → k ≤ M.card) := by
    by_cases i : e ∈ E
    · obtain ⟨M,a⟩ := rooted i h
      exact ⟨M,fun _ => a⟩
    exact ⟨∅, fun he => (i he).elim⟩
  choose M m using build
  refine ⟨M,fun e he => ⟨(m e he).1,(m e he).2.1,(m e he).2.2.1⟩,?_⟩
  have bound := sum_le_sum (s := E) fun e he =>
    charge kp (m e he).2.2.2.1
      (Double E e) (m e he).2.2.2.2 (two e)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, sum_boole, mul_one_div] at bound
  refine le_trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)) ?_
  have base := credit h.1 ∅ (empty_subset _) (by simp)
  rw [card_empty,Nat.add_zero] at base
  apply combine kp base
  intro z
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  exact ⟨two _ (mem_filter.mp he).2, all_stars h _ (filter_subset ..)
    (fun _ m => (mem_filter.mp m).2) ⟨e,he⟩⟩

end MasterThesis.MatchingReciprocals
