module

public import ChapterTwo.FirstHitGain
public import ChapterTwo.RootExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.ThirdHit

open Finset MasterThesis.IndependentSets MasterThesis.RootExtension
open scoped Classical

def gain (a b c : ℝ) : ℝ := max (-a + |b+c|) (a + |b-c|)

def sign (s : ℝ) : Prop := s = 1 ∨ s = -1

/-- Twice the best saving on three colored layers, relative to fair coins. -/
theorem dominates (a b c : ℝ) {s t : ℝ} (hs : sign s) (ht : sign t) :
    -s*a - t*b - s*t*c ≤ gain a b c := by
  unfold gain
  rcases hs with rfl | rfl
  · apply le_max_of_le_left
    rcases ht with rfl | rfl
    · linarith only [neg_le_abs (b+c)]
    · linarith only [le_abs_self (b+c)]
  · apply le_max_of_le_right
    rcases ht with rfl | rfl
    · linarith only [neg_le_abs (b-c)]
    · linarith only [le_abs_self (b-c)]

theorem attain (a b c : ℝ) :
    ∃ s t : ℝ, sign s ∧ sign t ∧ -s*a - t*b - s*t*c = gain a b c := by
  unfold gain
  rcases le_total (-a + |b+c|) (a + |b-c|) with h | h
  · rw [max_eq_right h]
    rcases le_total 0 (b-c) with p | p
    · exact ⟨-1,-1,.inr rfl,.inr rfl,by rw [abs_of_nonneg p]; ring⟩
    · exact ⟨-1,1,.inr rfl,.inl rfl,by rw [abs_of_nonpos p]; ring⟩
  · rw [max_eq_left h]
    rcases le_total 0 (b+c) with p | p
    · exact ⟨1,-1,.inl rfl,.inr rfl,by rw [abs_of_nonneg p]; ring⟩
    · exact ⟨1,1,.inl rfl,.inl rfl,by rw [abs_of_nonpos p]; ring⟩

theorem first (a b c : ℝ) : |a| ≤ gain a b c := by
  rw [abs_eq_max_neg]
  exact max_le (le_max_of_le_right (le_add_of_nonneg_right (abs_nonneg _)))
    (le_max_of_le_left (le_add_of_nonneg_right (abs_nonneg _)))

theorem last (a b c : ℝ) : |c| ≤ gain a b c := by
  have l : -a + |b+c| ≤ gain a b c := le_max_left _ _
  have r : a + |b-c| ≤ gain a b c := le_max_right _ _
  rw [abs_eq_max_neg]
  exact max_le (by linarith only [l,r,le_abs_self (b+c),neg_le_abs (b-c)])
    (by linarith only [l,r,neg_le_abs (b+c),le_abs_self (b-c)])

theorem repeat_first (b : ℝ) : gain 0 b 0 - |0| = |b| := by
  simp [gain]

variable {E V : Type*}

/-- The weighted saving is zero only when every positive probability outcome ties. -/
theorem no_gain (I : Finset E) (w a b c : E → ℝ)
    (hw : ∀ i ∈ I, 0 < w i)
    (eq : ∑ i ∈ I, w i * (gain (a i) (b i) (c i) - |a i|) = 0) :
    ∀ i ∈ I, gain (a i) (b i) (c i) = |a i| := by
  intro i hi
  have h := (sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (hw j hj).le (sub_nonneg.mpr (first (a j) (b j) (c j))))).mp eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h i hi)).resolve_left (hw i hi).ne')

/-- Inserting an empty second layer detects any nonzero first interaction. -/
theorem zero_interactions (L : E → E → ℝ) (B C : E → E → E → ℝ)
    (same : ∀ p, L p p = 0) (copy : ∀ p r, B p p r = L p r)
    (empty : ∀ p r, C p p r = 0)
    (eq : ∀ p q r, gain (L p q) (B p q r) (C p q r) = |L p q|) :
    (∀ p q, L p q = 0) ∧ (∀ p q r, C p q r = 0) := by
  have h : ∀ p q, L p q = 0 := by
    intro p q
    have e := eq p p q
    rw [same, copy, empty] at e
    exact abs_eq_zero.mp ((repeat_first (L p q)).symm.trans (sub_eq_zero.mpr e))
  refine ⟨h, fun p q r => ?_⟩
  have le := (last _ _ _).trans_eq (eq p q r)
  rw [h, abs_zero] at le
  exact abs_nonpos_iff.mp le

variable (G : SimpleGraph V)

/-- A vertex outside the first layer. -/
def miss (u v i : V) : Prop := ¬ G.Adj u i ∧ ¬ G.Adj v i

/-- The second and third draws share u with the first draw uv.
Both new layers then have only their negative side. -/
def second (u v w i : V) : Prop := miss G u v i ∧ G.Adj w i

def third (u v w z i : V) : Prop := second G u v z i ∧ ¬ G.Adj w i

def interaction [Fintype V] (x : V → ℝ) (u v w z : V) : ℝ :=
  ∑ i, ∑ j, if second G u v w i ∧ third G u v w z j ∧ G.Adj i j then x i*x j else 0

theorem witness [Fintype V] {x : V → ℝ} (hx : ∀ i, 0 < x i)
    (tf : Free G) (fill : Filled G) {u v i j : V}
    (uv : G.Adj u v) (mi : miss G u v i) (mj : miss G u v j) (ij : G.Adj i j) :
    ∃ w z, G.Adj u w ∧ G.Adj u z ∧ 0 < interaction G x u v w z := by
  obtain ⟨w,uw,iw⟩ := fill (show u ≠ i by rintro rfl; exact mi.2 uv.symm) mi.1
  obtain ⟨z,uz,jz⟩ := fill (show u ≠ j by rintro rfl; exact mj.2 uv.symm) mj.1
  have hit : second G u v w i ∧ third G u v w z j ∧ G.Adj i j :=
    ⟨⟨mi,iw.symm⟩,⟨⟨mj,jz.symm⟩,tf iw.symm ij⟩,ij⟩
  refine ⟨w,z,uw,uz,?_⟩
  unfold interaction
  refine sum_pos' (fun a _ => sum_nonneg fun b _ => ?_) ⟨i,mem_univ i,?_⟩
  · split
    · exact (mul_pos (hx _) (hx _)).le
    · exact le_rfl
  · refine sum_pos' (fun b _ => ?_) ⟨j,mem_univ j,?_⟩
    · split
      · exact (mul_pos (hx _) (hx _)).le
      · exact le_rfl
    · rw [ite_eq_left hit]
      exact mul_pos (hx i) (hx j)

/-- Tangent to the reciprocal at 2/19 for the untouched-edge term. -/
theorem tangent {t D p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hd : 2*t ≤ D) :
    p * (D-2*t) * (19/2-361/8*t) ≤ D/2 * (p/t) - p := by
  have tan : 19-361/4*t ≤ 1/t := by
    apply (le_div_iff₀ ht).mpr
    linarith only [sq_nonneg (2-19*t)]
  calc
    _ ≤ p * (D-2*t) * (1/t) / 2 := by
      linarith only [mul_le_mul_of_nonneg_left tan (mul_nonneg hp (sub_nonneg.mpr hd))]
    _ = _ := by field_simp

/-- The nonnegative integral A of the gain dominates the signed test H. -/
theorem saving {D C J A H G : ℝ} (hd : 0 < D) (upper : D ≤ 8/25)
    (nonneg : 0 ≤ A) (signed : H ≤ A)
    (rep : G ≤ D/2*J-C) (verified : 3*D/500 < G + 625/64*H) :
    D/4-J/4-A/(2*D^3) < D/4-C/(2*D)-3/1000 := by
  have h : 625/64*H ≤ A/D^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left signed (by norm_num : (0:ℝ) ≤ 625/64))
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    have sq := mul_self_le_mul_self hd.le upper
    linarith only [mul_le_mul_of_nonneg_left sq nonneg]
  have q : 0 < D/2*J-C + A/D^2-3*D/500 := by linarith only [h,rep,verified]
  apply sub_pos.mp
  have eq : D/4-C/(2*D)-3/1000-(D/4-J/4-A/(2*D^3)) =
      (D/2*J-C + A/D^2-3*D/500)/(2*D) := by field_simp; ring
  rw [eq]
  exact div_pos q (by positivity)

end MasterThesis.ThirdHit
