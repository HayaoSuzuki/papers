module
public import ChapterOne.Simplex.GeometricTail
public import ChapterOne.Simplex.Numeric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Transfer a finite table and a repeatable list of thresholds to the full grid. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Repeat
open PrimeSet Finset Numeric
open Density (weight)
variable {k c j t : ℕ} {l : List ℕ}

abbrev threshold (k : ℕ) := W (tau 6 k)

theorem of_bound (hk : 3 ≤ k) (hb : Bound k t (j+1)) : threshold k j ≤ t := by
  classical
  have hk' : 0 < k := by omega
  obtain ⟨A,hf,he⟩ := attained 6 t hk'
  let B : Set ℕ := (grid 6 t : Set ℕ) ∩ A
  have free : GPFree B k := by
    intro u r hr h₀ hu
    by_contra! all
    have hs i (hi : i < k) := (grid_mem.mp (show u i ∈ grid 6 t from (all i hi).1)).2
    obtain ⟨i,hi,miss⟩ := hf u r ⟨u 1,u 0,hs 1 (by omega),hs 0 hk',hu 0 (by omega)⟩ hr h₀ hu
    exact miss (all i hi).2
  apply (W_le_iff (by decide : 1 < 6) hk' _ _).mpr
  rw [← he]
  refine (hb B free).trans (card_le_card ?_)
  intro x hx
  obtain ⟨h,miss,_⟩ := mem_missed.mp hx
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at h
  have g : x ∈ grid 6 t := grid_mem.mpr ⟨h.1,12,h.2⟩
  exact mem_filter.mpr ⟨g,fun ha => miss ⟨g,ha⟩⟩

def Certified (k c : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, x::xs => c ≤ x ∧ threshold k i ≤ x ∧ Certified k c (i+1) xs

lemma of_table (hk : 3 ≤ k) (ht : Table k j l) : Certified k 0 j l := by
  induction l generalizing j with
  | nil => trivial
  | cons x xs ih =>
    rw [Table] at ht
    exact ⟨Nat.zero_le _,of_bound hk ht.2.1,ih ht.2.2⟩

lemma lower (hk : 3 ≤ k) (ht : Certified k c j l) :
    mass l ≤ weight 6 * ∑ i ∈ range l.length, 1 / (max (threshold k (i+j)) c : ℝ) := by
  induction l generalizing j with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [Certified] at ht
    rw [mass,List.length_cons,sum_range_succ',add_comm _ (1 / _),mul_add,zero_add]
    apply add_le_add
    · rw [← div_eq_mul_one_div]
      have pos : 0 < threshold k j := W_pos (by decide : 1 < 6) (by omega) _
      apply div_le_div_of_nonneg_left (by unfold weight; positivity)
        (lt_of_lt_of_le (by exact_mod_cast pos) (le_max_left _ _))
      exact max_le (by exact_mod_cast ht.2.1) (by exact_mod_cast ht.1)
    · simpa only [show ∀ i : ℕ, i+1+j = i+(j+1) by intros; omega] using ih ht.2.2

theorem loss {s : List ℕ} {b : ℕ} (hk : 3 ≤ k) (ht : Table k 0 l)
    (face : W (tau 2 k) b ≤ 3*c) (len : s.length = b+1)
    (hs : Certified k c l.length s) :
    mass l + 3/2 * mass s ≤ weight 6 * ∑' i, 1 / (threshold k i : ℝ) := by
  have hk' : 0 < k := by omega
  have hw : 0 ≤ weight 6 := by unfold weight; positivity
  rw [← (summable_reciprocals (by decide : 0 < 6) hk').sum_add_tsum_nat_add l.length,mul_add]
  apply add_le_add
  · simpa using lower hk (of_table hk ht)
  · have h := geometric_tail (by decide : Nat.Prime 3) (by decide : 1 < 2)
      (by decide) hk' face l.length
    have h' := lower hk hs
    rw [len] at h'
    simp only [Nat.cast_ofNat,Nat.cast_max,show 3*2 = (6:ℕ) by decide,show (3:ℝ)-1 = 2 by norm_num] at h
    refine (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hw

end MasterThesis.Simplex.Repeat
