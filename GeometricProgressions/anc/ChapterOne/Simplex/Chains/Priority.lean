module
public import ChapterOne.Simplex.Chains.LiftLimit
public import ChapterOne.Simplex.Chains.Rounding
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The reward of processing a pair is its immediate gain plus a
nonnegative multiple of the reward of processing the remaining pairs.
The adjacent exchange criterion gives a globally maximizing order. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Across

section Exchange
variable {α : Type} (gain keep : α → ℝ)

def reward : List α → ℝ
  | [] => 0
  | a :: tail => gain a + keep a * reward tail

def priority (a b : α) := gain b * (1-keep a) ≤ gain a * (1-keep b)

theorem swap (a b : α) (l : List α) :
    reward gain keep (b :: a :: l) ≤ reward gain keep (a :: b :: l) ↔
      priority gain keep a b := by
  simp only [reward,priority]
  constructor <;> intro h <;> linarith only [h]

theorem promote (hk : ∀ a, 0 ≤ keep a) (a : α) (l r : List α)
    (h : ∀ b ∈ l, priority gain keep a b) :
    reward gain keep (l ++ a :: r) ≤ reward gain keep (a :: (l ++ r)) := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [List.cons_append,List.cons_append]
    refine le_trans ?_ ((swap gain keep a b (l ++ r)).mpr (h b (by simp)))
    change gain b + keep b * reward gain keep (l ++ a :: r) ≤
      gain b + keep b * reward gain keep (a :: (l ++ r))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ih (fun c hc => h c (by simp [hc]))) (hk b))

theorem optimal (hk : ∀ a, 0 ≤ keep a) {l r : List α}
    (h : l.Pairwise (priority gain keep)) (p : l.Perm r) :
    reward gain keep r ≤ reward gain keep l := by
  induction l generalizing r with
  | nil =>
    have := List.Perm.nil_eq p
    subst r
    exact le_rfl
  | cons a l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    obtain ⟨s,t,rfl⟩ := List.append_of_mem (p.mem_iff.mp List.mem_cons_self)
    have tail : l.Perm (s ++ t) := (p.trans List.perm_middle).cons_inv
    have earlier : ∀ b ∈ s, priority gain keep a b :=
      fun b hb => first b (tail.mem_iff.mpr (List.mem_append_left _ hb))
    refine (promote gain keep hk a s t earlier).trans ?_
    rw [reward,reward]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih rest tail) (hk a))

end Exchange

/-- Unnormalized gain of a pair, with the density of admissible
coefficients factored out. -/
def rawVolume (r : Ratio) (L U j : ℕ) : ℝ :=
  1 / ((L*r.q^j : ℕ) : ℝ) - 1 / ((max (L*r.q^j) (U*r.p^j) : ℕ) : ℝ)

def gain (d T : ℕ) (V : Labels) (r : Ratio) : ℝ :=
  ∑ l ∈ V, ∑ j ∈ range T,
    (rawVolume r (r.q^d*l.1) (r.p^d*l.2) ((d+1)*j) -
    rawVolume r (r.q^d*l.1) (r.p^d*l.2) ((d+1)*j+1))

def keep (d : ℕ) (r : Ratio) : ℝ :=
  (((r.p-1)*(r.q-1) : ℕ) : ℝ) / ((r.p*r.q : ℕ) : ℝ) *
    ∑ z : Exponent d, (1 : ℝ) / (part r z : ℝ)

lemma keep_nonneg (d : ℕ) (r : Ratio) : 0 ≤ keep d r := by
  unfold keep
  positivity

theorem best_order {d T : ℕ} {V : Labels} {l r : List Ratio}
    (h : l.Pairwise (priority (gain d T V) (keep d))) (p : l.Perm r) :
    reward (gain d T V) (keep d) r ≤ reward (gain d T V) (keep d) l :=
  optimal _ _ (keep_nonneg d) h p

end MasterThesis.Simplex.Chains.Lift
