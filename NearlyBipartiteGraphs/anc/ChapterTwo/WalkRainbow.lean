module

public import ChapterTwo.WalkPacking
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace MasterThesis.WalkRainbow
open Finset

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

def star (F : Finset (Finset V)) (x : V) := F.filter (x ∈ ·)

def avoid (F : Finset (Finset V)) (Z : Finset V) := F.filter (Disjoint Z)

/-- Counting all incidences with the forbidden vertices is an upper bound
on the number of lost edges. -/
theorem cost (F : Finset (Finset V)) (Z : Finset V) {m : ℝ}
    (deg : ∀ v ∈ Z, ((star F v).card : ℝ) ≤ m) :
    (F.card : ℝ) ≤ (avoid F Z).card + Z.card * m := by
  have h : F ⊆ avoid F Z ∪ Z.biUnion (star F) := by
    intro e he
    by_cases dis : Disjoint Z e
    · exact mem_union_left _ (mem_filter.mpr ⟨he,dis⟩)
    obtain ⟨v,hv,hve⟩ := not_disjoint_iff.mp dis
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨he,hve⟩⟩)
  have c := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have w := sum_le_sum deg
  rw [sum_const,nsmul_eq_mul] at w
  apply le_trans _ (add_le_add_right w _)
  exact_mod_cast c

theorem single (F : Finset (Finset V)) (size : ∀ e ∈ F, e.card = 2)
    {x y : V} (ne : x ≠ y) : (star (star F x) y).card ≤ 1 := by
  have eq (e) (h : e ∈ star (star F x) y) : e = {x,y} := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨j,k⟩ := mem_filter.mp a
    have sub : ({x,y} : Finset V) ⊆ e := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨k,b⟩
    exact (eq_of_subset_of_card_le sub (by simp [size _ j,ne])).symm
  exact card_le_one.mpr fun e a f b => (eq e a).trans (eq f b).symm

theorem heavy (F : Finset (Finset V)) (size : ∀ e ∈ F, e.card = 2)
    (Z : Finset V) (x : V) (free : x ∉ Z) (large : Z.card < (star F x).card) :
    ∃ e ∈ F, Disjoint Z e := by
  have d (v) (h : v ∈ Z) : ((star (star F x) v).card : ℝ) ≤ 1 := by
    exact_mod_cast single F size (x := x) (y := v) (fun e => free (e.symm ▸ h))
  have q := cost (star F x) Z d
  have big : (Z.card : ℝ) < (star F x).card := by exact_mod_cast large
  have p : 0 < ((avoid (star F x) Z).card : ℝ) := by linarith
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (avoid (star F x) Z).card by exact_mod_cast p)
  obtain ⟨a,b⟩ := mem_filter.mp he
  exact ⟨e,(mem_filter.mp a).1,b⟩

/-- One color can be reserved at one vertex if a star is large.
Otherwise both ends can be reserved at cost at most M per other color. -/
def Valid (s : Finset I) (F : I → Finset (Finset V)) (M : I → ℝ) : Prop :=
  ∀ i ∈ s, (∀ e ∈ F i, e.card = 2) ∧
  (∀ v, ((star (F i) v).card : ℝ) ≤ M i) ∧
  4 * (s.card - 1 : ℝ) ≤ M i ∧ (s.card - 1 : ℝ) * M i < (F i).card

variable {s : Finset I} {F : I → Finset (Finset V)} {M : I → ℝ}

theorem shrink (h : Valid s F M) {i : I} (hi : i ∈ s) (Z : Finset V)
    (charge : ∀ j ∈ s.erase i,
      ((F j).card : ℝ) ≤ (avoid (F j) Z).card + M j) :
    Valid (s.erase i) (fun j => avoid (F j) Z) M := by
  intro j hj
  obtain ⟨p,d,a,b⟩ := h j (mem_erase.mp hj).2
  have sz : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
  refine ⟨fun e m => p e (mem_filter.mp m).1, fun v => ?_, by linarith, ?_⟩
  · apply le_trans _ (d v)
    have sub : star (avoid (F j) Z) v ⊆ star (F j) v := by
      intro e he
      obtain ⟨u,w⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp u).1,w⟩
    exact_mod_cast card_le_card sub
  · change (((s.erase i).card : ℝ) - 1) * M j < (avoid (F j) Z).card
    rw [← sz] at b
    linarith only [charge j hj,b]

theorem reserve (h : Valid s F M) (ne : s.Nonempty) :
    ∃ i ∈ s, ∃ Z : Finset V,
      Valid (s.erase i) (fun j => avoid (F j) Z) M ∧
      ∀ U : Finset V, U.card ≤ 2 * (s.erase i).card → Disjoint Z U →
        ∃ e ∈ F i, Disjoint U e := by
  by_cases high : ∃ i ∈ s, ∃ x, 2 * (s.erase i).card < (star (F i) x).card
  · obtain ⟨i,hi,x,l⟩ := high
    refine ⟨i,hi,{x},shrink h hi _ ?_,?_⟩
    · intro j hj
      simpa using cost (F j) {x} (fun v _ => (h j (mem_erase.mp hj).2).2.1 v)
    · intro U hU dis
      exact heavy (F i) (h i hi).1 U x
        (fun m => disjoint_left.mp dis (mem_singleton_self _) m) (hU.trans_lt l)
  push Not at high
  obtain ⟨i,hi⟩ := ne
  obtain ⟨p,_,a,b⟩ := h i hi
  have sz : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
  have one : 1 ≤ (s.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  have nz : 0 ≤ (s.card - 1 : ℝ) * M i :=
    mul_nonneg (by linarith) (by linarith)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (F i).card by exact_mod_cast nz.trans_lt b)
  refine ⟨i,hi,e,shrink h hi _ ?_,fun U _ dis => ⟨e,he,dis.symm⟩⟩
  intro j hj
  have jmem := (mem_erase.mp hj).2
  have z (v) (_ : v ∈ e) :
      ((star (F j) v).card : ℝ) ≤ 2 * (s.card - 1 : ℝ) := by
    have w : ((s.erase j).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one jmem
    rw [← w,add_sub_cancel_right]
    exact_mod_cast high j jmem v
  have c := cost (F j) e z
  rw [p e he] at c
  push_cast at c
  linarith only [c,(h j jmem).2.2.1]

/-- A disjoint representative from each family. Colors are allowed to
have identical families. -/
theorem rainbow (h : Valid s F M) :
    ∃ g : I → Finset V, (∀ i ∈ s, g i ∈ F i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (g i) (g j) := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|ne
    · exact ⟨fun _ => ∅,by simp [hs],by simp [hs]⟩
    obtain ⟨i,hi,Z,h',choice⟩ := reserve h ne
    obtain ⟨g,ok,sep⟩ := ih (s.erase i) (erase_ssubset hi) h'
    let U := (s.erase i).biUnion g
    have valid (j) (m : j ∈ s.erase i) : g j ∈ F j ∧ Disjoint Z (g j) :=
      mem_filter.mp (ok j m)
    have small : U.card ≤ 2*(s.erase i).card := by
      have c (j) (m : j ∈ s.erase i) : (g j).card ≤ 2 :=
        ((h j (mem_erase.mp m).2).1 _ (valid j m).1).le
      simpa only [U,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm 2] using
        (card_biUnion_le.trans (sum_le_sum c))
    have free : Disjoint Z U := by
      refine disjoint_left.mpr ?_
      intro x hx hU
      obtain ⟨j,hj,mem⟩ := mem_biUnion.mp hU
      exact disjoint_left.mp (valid j hj).2 hx mem
    obtain ⟨e,he,dis⟩ := choice U small free
    have good (j) (m : j ∈ s.erase i) : Disjoint (g j) e :=
      dis.mono_left fun _ l => mem_biUnion.mpr ⟨j,m,l⟩
    refine ⟨Function.update g i e,?_,?_⟩
    · intro j hj
      by_cases eq : j = i
      · subst j
        rwa [Function.update_self]
      rw [Function.update_of_ne eq]
      exact (valid j (mem_erase.mpr ⟨eq,hj⟩)).1
    intro j hj k hk diff
    by_cases a : j = i
    · subst j
      rw [Function.update_self,Function.update_of_ne diff.symm]
      exact (good k (mem_erase.mpr ⟨diff.symm,hk⟩)).symm
    rw [Function.update_of_ne a]
    by_cases b : k = i
    · subst k
      rw [Function.update_self]
      exact good j (mem_erase.mpr ⟨a,hj⟩)
    rw [Function.update_of_ne b]
    exact sep j (mem_erase.mpr ⟨a,hj⟩) k (mem_erase.mpr ⟨b,hk⟩) diff

end MasterThesis.WalkRainbow
