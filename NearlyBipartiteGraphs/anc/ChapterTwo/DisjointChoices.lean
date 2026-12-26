module

public import ChapterTwo.MatchingReciprocals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace MasterThesis.DisjointChoices
open Finset

variable {I A : Type*} [DecidableEq I] [DecidableEq A]
variable {M : I → Finset A} {s : Finset I}

omit [DecidableEq I] [DecidableEq A] in
theorem room (positive : ∀ i ∈ s, (M i).Nonempty)
    (cost : (∑ i ∈ s, 1/((M i).card : ℝ)) < 1)
    {j} (in_s : j ∈ s) (largest : ∀ i ∈ s, (M i).card ≤ (M j).card) :
    s.card < (M j).card := by
  have le := sum_le_sum (s := s) fun i m =>
    one_div_le_one_div_of_le
      (show 0 < ((M i).card : ℝ) by exact_mod_cast card_pos.mpr (positive _ m))
      (show ((M i).card : ℝ) ≤ (M j).card by exact_mod_cast largest _ m)
  have u := le.trans_lt cost
  rw [sum_const, nsmul_eq_mul, mul_one_div] at u
  have v := (div_lt_iff₀ (show 0 < ((M j).card : ℝ) by
    exact_mod_cast card_pos.mpr (positive j in_s))).mp u
  rw [one_mul] at v
  exact_mod_cast v

/-- Each chosen option rules out at most one option in each other list.
One distinguished option in every list must also be avoided. -/
theorem select (base : I → A) (C : A → A → Prop)
    (symm : ∀ {x y}, C x y → C y x)
    (mem : ∀ i, base i ∈ M i)
    (sparse : ∀ i j, i ≠ j → ∀ z ∈ M j, ∀ x ∈ M i, ∀ y ∈ M i,
      C x z → C y z → x = y)
    (cost : (∑ i ∈ s, 1/((M i).card : ℝ)) < 1) :
    ∃ f : I → A, (∀ i ∈ s, f i ∈ M i ∧ f i ≠ base i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬C (f i) (f j) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with o|p
    · exact ⟨base,by simp [o],by simp [o]⟩
    obtain ⟨k,hk,high⟩ := exists_max_image s (fun i => (M i).card) p
    have top := room (M := M) (fun i _ => ⟨_,mem i⟩) cost hk high
    let T := s.erase k
    have less : (∑ i ∈ T, 1/((M i).card : ℝ)) < 1 := by
      exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (erase_subset k s)
        (fun i _ _ => by positivity)) cost
    obtain ⟨f,ok,sep⟩ := ih T (erase_ssubset hk) less
    let B (j : I) := (M k).filter fun u => C u (f j)
    have small (j) (m : j ∈ T) : (B j).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro x hx y hy
      have a := mem_filter.mp hx
      have b := mem_filter.mp hy
      exact sparse k j (mem_erase.mp m).1.symm _ (ok _ m).1 x a.1 y b.1 a.2 b.2
    let U := insert (base k) (T.biUnion B)
    have few : U.card ≤ s.card := by
      have v := (card_biUnion_le (s := T) (t := B)).trans (sum_le_sum small)
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] at v
      have w : T.card+1 = s.card := card_erase_add_one hk
      exact (card_insert_le _ _).trans (by omega)
    have ex : ∃ a ∈ M k, a ∉ U := by
      by_contra! all
      exact top.not_ge ((card_le_card all).trans few)
    obtain ⟨a,ha,ua⟩ := ex
    have safe (j) (m : j ∈ T) : ¬C a (f j) :=
      fun g => ua (mem_insert_of_mem (mem_biUnion.mpr ⟨j,m,mem_filter.mpr ⟨ha,g⟩⟩))
    refine ⟨fun i => if i = k then a else f i,?_,?_⟩
    · intro i hi
      by_cases e : i = k
      · subst i
        simp only [↓reduceIte]
        exact ⟨ha,fun z => ua (z.symm ▸ mem_insert_self ..)⟩
      simpa only [e, ↓reduceIte] using ok i (mem_erase.mpr ⟨e,hi⟩)
    intro i hi j hj ne
    by_cases a0 : i = k
    · subst i
      simp only [ne.symm, ↓reduceIte]
      exact safe j (mem_erase.mpr ⟨ne.symm,hj⟩)
    by_cases b0 : j = k
    · subst j
      simp only [a0, ↓reduceIte]
      exact fun c => safe i (mem_erase.mpr ⟨a0,hi⟩) (symm c)
    simp only [a0,b0, ↓reduceIte]
    exact sep i (mem_erase.mpr ⟨a0,hi⟩) j (mem_erase.mpr ⟨b0,hj⟩) ne

end MasterThesis.DisjointChoices
