module
public import ChapterTwo.Section2_3.«2_8»
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Fixed
open SimpleGraph Finset Real Filter
open scoped Classical

variable {I J : Type} [DecidableEq I]

/-- Sampling without replacement. Each successive conditional fraction
of allowed choices is at most the initial fraction. -/
lemma choose_bound {a b : ℕ} (hab : a ≤ b) {q : ℝ} (hq : 0 ≤ q)
    (h : (a:ℝ) ≤ q*b) (m : ℕ) :
    (a.choose m : ℝ) ≤ (b.choose m : ℝ) * q^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : a < m+1
    · rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]
      positivity
    have step (n : ℕ) (hn : m ≤ n) :
        (n.choose (m+1) : ℝ) * (m+1:ℝ) = n.choose m * ((n:ℝ)-m) := by
      exact_mod_cast (show (n.choose (m+1) : ℝ) * ((↑(m+1 : ℕ)):ℝ) =
        n.choose m * ((n:ℝ)-m) by
          rw [← Nat.cast_sub hn, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq])
    have ma : (m:ℝ) ≤ a := by exact_mod_cast (show m ≤ a by omega)
    have mb : (m:ℝ) ≤ b := ma.trans (by exact_mod_cast hab)
    have h' : (a:ℝ)-m ≤ q*((b:ℝ)-m) := by
      rcases le_total q 1 with hq'|hq'
      · nlinarith
      · have ab : (a:ℝ) ≤ b := by exact_mod_cast hab
        nlinarith [mul_le_mul_of_nonneg_right hq' (sub_nonneg.mpr mb)]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m+1)
    rw [step a (by omega), mul_right_comm _ (q^(m+1)), step b (by omega)]
    exact (mul_le_mul ih h' (sub_nonneg.mpr ma) (by positivity)).trans_eq (by ring)

lemma avoid (U S : Finset I) (m : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (h : (#(U \ S) : ℝ) ≤ q * #U) :
    (#((U.powersetCard m).filter fun E => Disjoint E S) : ℝ) ≤
      #(U.powersetCard m) * q^m := by
  have sub : ((U.powersetCard m).filter fun E => Disjoint E S) ⊆
      (U \ S).powersetCard m := by
    intro E he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    obtain ⟨hu,hm⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨fun e h' => mem_sdiff.mpr ⟨hu h',disjoint_left.mp hd h'⟩,hm⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rw [card_powersetCard, card_powersetCard]
  exact choose_bound (card_le_card sdiff_subset) hq h _

lemma contain (U S : Finset I) (m : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (h : (m:ℝ) ≤ p * #U) :
    (#((U.powersetCard m).filter fun E => S ⊆ E) : ℝ) ≤
      #(U.powersetCard m) * p^#S := by
  let F := (U.powersetCard m).filter fun E => S ⊆ E
  by_cases hF : F.Nonempty
  · obtain ⟨E,he⟩ := hF
    obtain ⟨hE,hs⟩ := mem_filter.mp he
    obtain ⟨hu,hm⟩ := mem_powersetCard.mp hE
    have hsm : #S ≤ m := hm ▸ card_le_card hs
    have hmu : m ≤ #U := hm ▸ card_le_card hu
    have hin : #F ≤ #((U \ S).powersetCard (m - #S)) := by
      apply card_le_card_of_injOn (fun e => e \ S)
      · intro e he'
        obtain ⟨he',hs'⟩ := mem_filter.mp he'
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp he'
        refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset hs',sz]⟩
        intro a ha
        exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
      · intro a ha b hb eq
        exact (sdiff_union_of_subset (mem_filter.mp ha).2).symm.trans
          ((congrArg (· ∪ S) eq).trans (sdiff_union_of_subset (mem_filter.mp hb).2))
    refine (Nat.cast_le.mpr hin).trans ?_
    rw [card_powersetCard, card_sdiff_of_subset (hs.trans hu), card_powersetCard]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (#U).choose #S by
      exact_mod_cast Nat.choose_pos (hsm.trans hmu))
    rw [← Nat.cast_mul, ← Nat.choose_mul hsm, Nat.cast_mul, ← mul_assoc,
      mul_comm _ ((#U).choose m : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (choose_bound hmu hp h _) (by positivity)
  · change (#F : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hF,card_empty,Nat.cast_zero]
    positivity

omit [DecidableEq I] in
lemma incidences (Ω : Finset I) (F : Finset J) (P : I → J → Prop)
    [∀ i j, Decidable (P i j)] (b : ℝ)
    (h : ∀ j ∈ F, (#(Ω.filter fun i => P i j) : ℝ) ≤ b) :
    ∑ i ∈ Ω, (#(F.filter (P i)) : ℝ) ≤ #F * b := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => b) ?_).trans_eq (by simp)
  intro j hj
  rw [sum_boole]
  exact h j hj

end MasterThesis.LowerBound.Fixed
