module
public import ChapterOne.Section1_3.«1_4».Cover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.Exponents
open Finset

variable {k n a b x y l r : ℕ} {C : Finset ℕ}

/-- The zero-based form of w₂(k;l+1). The fallback only concerns k < 3. -/
def mixed (k l : ℕ) : ℕ := by
  classical
  exact if hk : 3 ≤ k then
    Nat.find (show ∃ e, ∀ C, Covers k (e+1) C → l < #C from
      ⟨cutoff k l, fun _ => cutoff_lower hk l⟩)
  else cutoff k l

theorem mixed_lower (hk : 3 ≤ k) (l : ℕ) (h : Covers k (mixed k l + 1) C) : l < #C := by
  classical
  unfold mixed at h
  rw [dite_eq_left hk] at h
  exact Nat.find_spec (show ∃ e, ∀ C, Covers k (e+1) C → l < #C from
    ⟨cutoff k l, fun _ => cutoff_lower hk l⟩) C h

lemma mixed_le (hk : 3 ≤ k) (h : ∀ C, Covers k (n+1) C → l < #C) : mixed k l ≤ n := by
  classical
  unfold mixed
  rw [dite_eq_left hk]
  exact Nat.find_min' _ h

lemma mixed_le_cutoff (hk : 3 ≤ k) (l : ℕ) : mixed k l ≤ cutoff k l :=
  mixed_le hk (fun _ => cutoff_lower hk l)

lemma mixed_ge (k l : ℕ) : k-1 ≤ mixed k l := by
  by_cases hk : 3 ≤ k
  · by_contra! h
    have hc : Covers k (mixed k l + 1) ∅ := by
      intro u s hs he
      have := Nat.le_mul_of_pos_left (k-1) hs
      omega
    simpa using (mixed_lower hk l hc)
  · simpa only [mixed, dite_eq_right hk] using cutoff_ge k l

lemma index_le_mixed (hk : 3 ≤ k) (l : ℕ) : l ≤ mixed k l := by
  have hc : Covers k (mixed k l + 1) (range (mixed k l + 1)) := by
    intro u s hs he
    exact ⟨0,by omega,mem_range.mpr (by rw [mul_zero]; omega)⟩
  have h := mixed_lower hk l hc
  rw [card_range] at h
  omega

def before (C : Finset ℕ) (a : ℕ) := #(C.filter (· < a))

lemma before_le (C : Finset ℕ) (a : ℕ) : before C a ≤ #C := card_filter_le _ _

lemma before_mono (C : Finset ℕ) (h : a ≤ b) : before C a ≤ before C b :=
  card_le_card (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le h⟩)

lemma before_hit (hx : x ∈ C) : before C x < before C (x+1) := by
  apply card_lt_card
  refine ⟨fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,by have := (mem_filter.mp hi).2; omega⟩,?_⟩
  exact fun sub => (lt_irrefl x) (mem_filter.mp (sub (mem_filter.mpr ⟨hx,by omega⟩))).2

lemma before_add (C : Finset ℕ) (hab : a ≤ b) :
    before C a + #(C.filter (fun z => a ≤ z ∧ z < b)) = before C b := by
  have h := card_filter_add_card_filter_not (s := C.filter (· < b)) (· < a)
  rw [filter_filter, filter_filter] at h
  simpa only [before, show (fun z => z < b ∧ z < a) = (· < a) from
      funext fun z => propext (by omega),
    show (fun z => z < b ∧ ¬z < a) = (fun z => a ≤ z ∧ z < b) from
      funext fun z => propext (by omega)] using h

lemma Covers.jump (h : Covers k n C) (hk : 0 < k) (hu : a + r*k ≤ n) :
    before C a + r ≤ before C (a+r*k) :=
  (Nat.add_le_add_left (h.blocks hk hu) _).trans_eq (before_add C (Nat.le_add_right _ _))

lemma Covers.window (h : Covers k n C) (hu : a + b ≤ n)
    (force : ∀ D, Covers k b D → r ≤ #D) : before C a + r ≤ before C (a+b) := by
  let S := C.filter (fun z => a ≤ z ∧ z < a+b)
  have hc : Covers k b (S.image (· - a)) := by
    intro u s hs he
    obtain ⟨i,hi,hit⟩ := h (a+u) s hs (by omega)
    have := Nat.mul_le_mul_left s (show i ≤ k-1 by omega)
    exact ⟨i,hi,mem_image.mpr ⟨_,mem_filter.mpr ⟨hit,by omega⟩,by omega⟩⟩
  exact (Nat.add_le_add_left ((force _ hc).trans card_image_le) _).trans_eq
    (before_add C (Nat.le_add_right _ _))

theorem mixed_add (hk : 3 ≤ k) (a b : ℕ) :
    mixed k (a+b+1) ≤ mixed k a + 1 + mixed k b := by
  apply mixed_le hk
  intro C h
  have hl := mixed_lower hk a (h.restrict (by omega : mixed k a + 1 ≤ _))
  have hr := h.window (a := mixed k a + 1) (b := mixed k b + 1) (r := b+1)
    (by omega) (fun _ => mixed_lower hk b)
  have := hr.trans (before_le C _)
  change a < before C (mixed k a + 1) at hl
  omega

theorem twice_lt (hk : 3 ≤ k) :
    mixed k (k.minFac-1 + (k.minFac-1) + 1) <
      cutoff k (k.minFac-1 + (k.minFac-1) + 1) := by
  let b := k.minFac-1
  have h := mixed_add hk b b
  have u := mixed_le_cutoff hk b
  have eq := threshold_eq hk
  have := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  change mixed k (b+b+1) < cutoff k (b+b+1)
  rw [cutoff, ite_eq_right (show ¬ b+b+1 < k.minFac-1 by unfold b; omega),
      show b+b+1-(k.minFac-1) = k.minFac by unfold b; omega]
  rw [cutoff, ite_eq_right (lt_irrefl b)] at u
  simp only [b, Nat.sub_self, zero_mul, add_zero] at u
  change mixed k b ≤ k.minFac*(k-1) at u
  unfold threshold at eq
  omega

end MasterThesis.Exponents
