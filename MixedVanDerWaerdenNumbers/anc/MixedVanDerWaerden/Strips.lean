module
public import MixedVanDerWaerden.Boxes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Rectangular subproblems in the first k rows of an exponent grid.
The upper part of the grid remains available after the estimate. -/
@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset
variable {k n m w t X d : ℕ}

def RectLower (k w t : ℕ) := ∀ s ∈ RectCosts k w, t ≤ s

lemma column_bound (k w : ℕ) : RectLower k w w := by
  rintro s ⟨R,⟨_,_,cols⟩,rfl⟩
  have h : range w ⊆ (range k).biUnion R := by
    intro x hx
    obtain ⟨y,hy,hit⟩ := cols x (mem_range.mp hx)
    exact mem_biUnion.mpr ⟨y,mem_range.mpr hy,hit⟩
  simpa only [card_range] using (card_le_card h).trans card_biUnion_le

lemma RectLower.add {u : ℕ} (left : RectLower k m t) (right : RectLower k n u) :
    RectLower k (m+n) (t+u) := by
  rintro v ⟨R,⟨rows,sub,cols⟩,rfl⟩
  let A := fun y => (R y).filter (· < m)
  let D := fun y => (R y).filter (fun x => ¬ x < m)
  let B := fun y => (D y).image (· - m)
  have ra : Rectangle k m A := by
    refine ⟨fun y hy => (rows y hy).restrict (by omega),fun _ _ _ h => (mem_filter.mp h).2,?_⟩
    intro z hz
    obtain ⟨y,hy,hit⟩ := cols z (by omega)
    exact ⟨y,hy,mem_filter.mpr ⟨hit,hz⟩⟩
  have rb : Rectangle k n B := by
    refine ⟨?_,?_,?_⟩
    · intro y hy a s hs h
      obtain ⟨i,hi,hit⟩ := rows y hy (m+a) s hs (by omega)
      exact ⟨i,hi,mem_image.mpr ⟨_,mem_filter.mpr ⟨hit,by omega⟩,by omega⟩⟩
    · intro y hy z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have := sub y hy x (mem_filter.mp hx).1
      have := (mem_filter.mp hx).2
      omega
    intro z hz
    obtain ⟨y,hy,hit⟩ := cols (m+z) (by omega)
    exact ⟨y,hy,mem_image.mpr ⟨_,mem_filter.mpr ⟨hit,by omega⟩,by omega⟩⟩
  refine (Nat.add_le_add (left _ ⟨A,ra,rfl⟩) (right _ ⟨B,rb,rfl⟩)).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => (Nat.add_le_add_left (show #(B y) ≤ #(D y) from card_image_le)
    _).trans_eq (card_filter_add_card_filter_not _)

/-- Substitute as many copies of a rectangle as fit, then count each remaining column. -/
lemma RectLower.repeat (h : RectLower k w (w+t)) (q : ℕ) (fit : q*w ≤ m) :
    RectLower k m (m+q*t) := by
  induction q generalizing m with
  | zero => simpa using column_bound k m
  | succ q ih =>
    rw [Nat.succ_mul] at fit
    have r := h.add (ih (m := m-w) (by omega))
    rw [show w+(m-w) = m by omega,show w+t+(m-w+q*t) = m+(q+1)*t by rw [Nat.succ_mul]; omega] at r
    exact r

/-- Row y of the weighted simplex consists of the x with 2^x 3^y ≤ X.
Only the first d+1 rows and the columns crossing them are required. -/
structure Strip (d X : ℕ) (R : ℕ → Finset ℕ) : Prop where
  rows : ∀ y ≤ d, ∀ a s : ℕ, 0 < s → 2^(a+s*d)*3^y ≤ X →
    ∃ i ≤ d, a+s*i ∈ R y
  columns : ∀ x, 2^x*3^d ≤ X → ∃ y ≤ d, x ∈ R y

def rightRows (d X m : ℕ) :=
  #((range (d+1)).filter (fun y => 2^(m+d)*3^y ≤ X))

theorem strip_lower {R : ℕ → Finset ℕ} (cov : Strip d X R)
    (width : ∀ x < m, 2^x*3^d ≤ X) (h : RectLower (d+1) m t) :
    t + rightRows d X m ≤ ∑ y ∈ range (d+1), #(R y) := by
  let A := fun y => (R y).filter (· < m)
  have rect : Rectangle (d+1) m A := by
    refine ⟨?_,fun _ _ _ hz => (mem_filter.mp hz).2,?_⟩
    · intro y hy a s hs he
      rw [Nat.add_sub_cancel] at he
      obtain ⟨i,hi,hit⟩ := cov.rows y (by omega) a s hs
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (show y ≤ d by omega))).trans
          (width _ he))
      have := Nat.mul_le_mul_left s hi
      exact ⟨i,by omega,mem_filter.mpr ⟨hit,by omega⟩⟩
    intro x hx
    obtain ⟨y,hy,hit⟩ := cov.columns x (width x hx)
    exact ⟨y,by omega,mem_filter.mpr ⟨hit,hx⟩⟩
  refine (Nat.add_le_add_right (h _ ⟨A,rect,rfl⟩) _).trans ?_
  rw [rightRows,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  have val := card_filter_add_card_filter_not (s := R y) (· < m)
  change #(A y) + _ = _ at val
  refine le_trans (Nat.add_le_add_left ?_ _) val.le
  split
  · rename_i ok
    obtain ⟨i,_,hit⟩ := cov.rows y (by have := mem_range.mp hy; omega) m 1 (by decide)
      (by rw [one_mul]; exact ok)
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hit,by omega⟩⟩
  exact Nat.zero_le _

end MixedVanDerWaerden
