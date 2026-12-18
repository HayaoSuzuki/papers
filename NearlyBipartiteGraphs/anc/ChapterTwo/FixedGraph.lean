module
public import ChapterTwo.Colourings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Fixed
open SimpleGraph Finset Real Filter
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

lemma cycle_sum (D : ℝ) (hd : 4 ≤ D) (k : ℕ) :
    ∑ i ∈ range k, D^i ≤ D^k/3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hd (pow_nonneg (by linarith : 0 ≤ D) k)]

lemma short_moment (U : Finset (Sym2 V)) (M k : ℕ) {p D : ℝ}
    (hp : 0 ≤ p) (hm : (M:ℝ) ≤ p * #U) (hd : 4 ≤ D)
    (hD : Fintype.card V * p = D) :
    ∑ E ∈ U.powersetCard M, ∑ i ∈ range k, (#(short E i) : ℝ) ≤
      #(U.powersetCard M) * (D^k / 3) := by
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cycle_sum D hd k) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := incidences (U.powersetCard M) (codes V i) (fun E S => S ⊆ E)
    (#(U.powersetCard M) * p^i) (fun S hs => by
      simpa only [(mem_filter.mp hs).2.1] using contain U S M hp hm)
  have hcard : #(codes V i) ≤ (Fintype.card V)^i := by
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    simp
  refine h.trans ?_
  rw [← hD,mul_pow,← mul_assoc _ ((Fintype.card V:ℝ)^i),mul_comm _ ((Fintype.card V:ℝ)^i),mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

lemma select {Ω : Type} (U : Finset Ω) (hu : U.Nonempty) (A C : Ω → ℕ)
    {B : ℝ} (hb : 0 < B) (ha : ∑ E ∈ U, (A E:ℝ) ≤ #U * (1/2:ℝ))
    (hc : ∑ E ∈ U, (C E:ℝ) ≤ #U * (B/3)) :
    ∃ E ∈ U, A E = 0 ∧ (C E:ℝ) ≤ B := by
  by_contra! bad
  have h : ∑ _ ∈ U, B ≤ ∑ E ∈ U, ((A E:ℝ)*B + C E) := by
    refine sum_le_sum fun E he => ?_
    by_cases hz : A E = 0
    · simpa [hz] using (bad E he hz).le
    · have h1 : (1:ℝ) ≤ A E := by exact_mod_cast (show 1 ≤ A E by omega)
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hb.le h1) (by positivity)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_mul] at h
  have hp : (0:ℝ) < #U := by exact_mod_cast card_pos.mpr hu
  linarith [mul_le_mul_of_nonneg_right ha hb.le,mul_pos hp hb]

set_option maxHeartbeats 400000 in
theorem graph [Nonempty V] (M r k : ℕ) {q D : ℝ}
    (hm : M ≤ (Fintype.card V).choose 2)
    (hq : 0 ≤ q) (hd : 4 ≤ D)
    (havoid : ((Fintype.card V).choose 2 : ℝ) - ((r:ℝ)^2/4 - r/2) ≤
      q * (Fintype.card V).choose 2)
    (hdens : (M:ℝ) * Fintype.card V ≤ D * (Fintype.card V).choose 2)
    (ha : ((Fintype.card V).choose r : ℝ) * 2^r * q^M ≤ 1/2) :
    ∃ F : Finset (Sym2 V), F ⊆ pairs univ ∧ #F ≤ M ∧ Sparse F k ∧
      Hard (fromEdgeSet (F : Set (Sym2 V))) ((Fintype.card V:ℝ) - r - D^k) := by
  let U := pairs (univ : Finset V)
  let Ω := U.powersetCard M
  let A (E : Finset (Sym2 V)) := (assignments V r).filter fun a => Disjoint E (forbidden a)
  have hU : #U = (Fintype.card V).choose 2 := by
    unfold U
    rw [pairs,Sym2.card_image_offDiag,card_univ]
  have hΩ : Ω.Nonempty := card_pos.mp (by
    unfold Ω
    rw [card_powersetCard,hU]
    exact Nat.choose_pos hm)
  have hA : ∑ E ∈ Ω, (#(A E) : ℝ) ≤ #Ω * (1/2:ℝ) := by
    refine (incidences Ω (assignments V r) (fun E a => Disjoint E (forbidden a))
      (#Ω * q^M) ?_).trans ?_
    · intro a h
      exact avoid U _ M hq ((forbidden_bound h).trans (by rw [hU]; exact havoid))
    · rw [count_assignments,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,
        mul_comm _ (#Ω:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hp : 0 < D := by linarith
  have hc := short_moment U M k (p:=D/Fintype.card V) (by positivity)
    (by rw [hU,div_mul_eq_mul_div]; exact (le_div_iff₀ hn).mpr hdens) hd (by field_simp)
  obtain ⟨E,he,hzero,hshort⟩ := select Ω hΩ (fun E => #(A E))
    (fun E => ∑ i ∈ range k, #(short E i)) (by positivity : 0 < D^k) hA
    (by simpa [Ω] using hc)
  obtain ⟨hu,hs⟩ := mem_powersetCard.mp he
  have hnone : ∀ a ∈ assignments V r, ¬ Disjoint E (forbidden a) := by
    intro a ha' he'
    exact (card_pos.mpr (show (A E).Nonempty from ⟨a,mem_filter.mpr ⟨ha',he'⟩⟩)).ne' hzero
  rw [Nat.cast_sum] at hshort
  obtain ⟨F,hf,hsp,hh⟩ := trim hu hnone hshort
  exact ⟨F,hf.trans hu,(card_le_card hf).trans hs.le,hsp,hh⟩

end MasterThesis.LowerBound.Fixed
