module
public import ChapterOne.Third.Slots
import Mathlib.Tactic.Positivity

/-! The five directions that can occur below the cutoff. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

def Five (d X : ℕ) (C : Finset (ℕ × ℕ)) : Prop :=
  Axes d X C ∧ Diag d X C ∧
  ∀ i j, 2^(2*d+i)*3^j ≤ X →
    (∃ t ≤ d, (i+2*t,j) ∈ C) ∧ (∃ t ≤ d, (i+2*(d-t),j+t) ∈ C)

namespace Band
variable (w : Band d X a n b r c J) (p : Layout d X a)
local notation "C" => cover p r b c J
include w

lemma horizontal (fit : 2^(d+i)*3^j ≤ X) : ∃ t ≤ d, (i+t,j) ∈ C := by
  have dims := w.dims
  suffices ok : ∃ u, i ≤ u ∧ u ≤ d+i ∧ (u,j) ∈ C by
    obtain ⟨u,lo,hi,h⟩ := ok
    exact ⟨u-i,by omega,by rwa [Nat.add_sub_cancel' lo]⟩
  by_cases far : b ≤ j
  · obtain ⟨u,le,h⟩ := last_exists fit
    have := w.middle h
    exact ⟨u,le,by omega,w.last p h (by omega)⟩
  have small : i < d+a := by
    by_contra! h
    exact w.top.not_ge ((Nat.pow_le_pow_right (by decide)
      (show 2*d+a ≤ d+i by omega)).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans fit))
  by_cases first : j < r
  · have := w.left_bounds first
    obtain ⟨hl,hr⟩ := w.both p first
    by_cases e : i ≤ left d X a j
    · exact ⟨_,e,by omega,hl⟩
    exact ⟨right d X a j,by unfold right; omega,by unfold right; omega,hr⟩
  have le : i ≤ d := by
    by_contra! h
    exact first ((w.rows _).mpr ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : 2*d+(d+1)%2 ≤ d+i))).trans fit))
  have normal' := w.normal p (by omega : r ≤ j) (by omega : j < b)
  rcases p.horizontal j with he|⟨jl,_,_,h|⟨u,hu,eq,hx,hy⟩⟩
  · exact ⟨_,by omega,by omega,normal'⟩
  · have e : i+j ≤ d := by
      by_contra! bad
      apply w.top.not_ge
      refine le_trans ?_ fit
      rw [show 2*d+a = d+i+(d+a-i) by omega,pow_add]
      exact Nat.mul_le_mul_left _ (pow23 (by omega))
    exact ⟨_,by omega,by omega,normal'⟩
  · by_cases test : i ≤ u
    · have e := vert p (by omega : u < c) (r := r) (b := b) (J := J)
      rw [eq] at e
      exact ⟨_,test,by omega,e⟩
    exact ⟨_,by omega,by omega,normal'⟩

lemma diagonal (fit : 2^i*3^(d+l) ≤ X) : ∃ t ≤ d, (i+(d-t),l+t) ∈ C := by
  have dims := w.dims
  have sn := w.max_col fit
  suffices ok : ∃ x j, l ≤ j ∧ j ≤ d ∧ x+j = d+(i+l) ∧ (x,j) ∈ C by
    obtain ⟨x,j,lo,hi,eq,h⟩ := ok
    exact ⟨j-l,by omega,by rwa [show i+(d-(j-l)) = x by omega,Nat.add_sub_cancel' lo]⟩
  by_cases low : i+l < a
  · obtain ⟨j,hj,hu,e⟩ := p.low _ low
    exact ⟨_,j,by omega,by omega,e,w.normal p (by omega) (by omega)⟩
  by_cases high : 369*a-1 ≤ i+l
  · obtain ⟨j,hj,hu,e⟩ := p.high _ high (by omega)
    have jl : l ≤ j := by
      by_contra! bad
      have hn := (start_lt w.width fit).2
      have he : 2^n ≤ 2^i*3^l := calc
        _ ≤ 2^(i+(n-i)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (pow23 (by omega))
      exact hn.not_ge he
    exact ⟨_,j,jl,by omega,e,w.normal p (by omega) (by omega)⟩
  rcases p.horizontal (i+l) with h|h
  · exact ⟨_,i+l,by omega,by omega,by omega,w.normal p (by omega) (by omega)⟩
  exact ⟨i+l,_,by omega,by omega,by omega,vert p (by omega)⟩

lemma long (fit : 2^(2*d+i)*3^j ≤ X) : ∃ t ≤ d, (i+2*t,j) ∈ C := by
  have := w.dims
  have := small_exp w.top fit
  by_cases h : j < r
  · have := w.left_bounds h
    have hits := w.both p h
    by_cases parity : (left d X a j-i)%2 = 0
    · exact ⟨(left d X a j-i)/2,by omega,by
        rw [show i+2*((left d X a j-i)/2)=left d X a j by omega]; exact hits.1⟩
    exact ⟨(right d X a j-i)/2,by unfold right; omega,by
      rw [show i+2*((right d X a j-i)/2)=right d X a j by unfold right; omega]; exact hits.2⟩
  have e : i < (d+1)%2 := by
    by_contra! bad
    exact h ((w.rows j).mpr ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left bad _))).trans fit))
  have eq : p.row j = d := (p.horizontal j).resolve_right (by rintro ⟨_,_⟩; omega)
  exact ⟨d/2,by omega,by
    rw [show i+2*(d/2) = p.row j by omega]; exact w.normal p (by omega) (by omega)⟩

lemma steep (fit : 2^(2*d+i)*3^j ≤ X) : ∃ t ≤ d, (i+2*(d-t),j+t) ∈ C := by
  have := w.dims
  have := small_exp w.top fit
  obtain ⟨u,hl,hu,eq⟩ := p.fourth (i+2*j) (by omega)
  exact ⟨u-j,by omega,by
    rw [show i+2*(d-(u-j))=p.row u by omega,show j+(u-j)=u by omega]
    exact w.normal p (by omega) (by omega)⟩

theorem five : Five d X C :=
  ⟨⟨fun _ _ => w.horizontal p,fun _ _ => w.vertical p⟩,fun _ _ => w.diagonal p,
    fun _ _ h => ⟨w.long p h,w.steep p h⟩⟩

end Band
end MasterThesis.Simplex.Third
