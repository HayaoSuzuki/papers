module

public import ChapterOne.Simplex.Packing
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.Simplex
open Finset

/-- The two-prime simplex. Both coordinates are already strictly below X. -/
def grid (X : ℕ) : Finset (ℕ × ℕ) :=
  (range X ×ˢ range X).filter fun p => 2^p.1 * 3^p.2 ≤ X

lemma mem_grid {X : ℕ} {p : ℕ × ℕ} : p ∈ grid X ↔ 2^p.1 * 3^p.2 ≤ X := by
  rw [grid, mem_filter]
  refine ⟨And.right, fun h => ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩,h⟩⟩
  · exact Nat.lt_two_pow_self.trans_le
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans h)
  · exact (Nat.lt_pow_self (by decide : 1 < 3)).trans_le
      ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans h)

/-- A lattice progression. Both coordinates of its common difference can be negative. -/
def IsGridAP (d X : ℕ) (p : ℕ → ℕ × ℕ) : Prop :=
  (∀ t ≤ d, p t ∈ grid X) ∧
  ∃ v w : ℤ, (v ≠ 0 ∨ w ≠ 0) ∧ ∀ t ≤ d,
    ((p t).1 : ℤ) = (p 0).1 + t*v ∧ ((p t).2 : ℤ) = (p 0).2 + t*w

def GridCover (d X : ℕ) (C : Finset (ℕ × ℕ)) : Prop :=
  ∀ p, IsGridAP d X p → ∃ t ≤ d, p t ∈ C

variable {d X : ℕ} {C : Finset (ℕ × ℕ)}

theorem GridCover.axes_diag (h : GridCover d X C) : Axes d X C ∧ Diag d X C := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j he
    apply h (fun t => (i+t,j))
    refine ⟨?_,1,0,by decide,by simp⟩
    intro t ht
    exact mem_grid.mpr ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : i+t ≤ d+i))).trans he)
  · intro i j he
    apply h (fun t => (i,j+t))
    refine ⟨?_,0,1,by decide,by simp⟩
    intro t ht
    exact mem_grid.mpr ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega : j+t ≤ d+j))).trans he)
  · intro i j he
    apply h (fun t => (i+(d-t),j+t))
    refine ⟨?_, -1,1,by decide,?_⟩
    · intro t ht
      apply mem_grid.mpr
      change 2^(i+(d-t)) * 3^(j+t) ≤ X
      rw [Nat.pow_add]
      calc
        _ ≤ 2^i * 3^(d-t) * 3^(j+t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
        _ = 2^i * 3^(d+j) := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show d-t+(j+t) = d+j by omega]
        _ ≤ X := he
    · intro t ht
      simp
      omega

private lemma grid_sum_lt (hX : X < 4^d) {p : ℕ × ℕ} (hp : p ∈ grid X) :
    p.1 + p.2 < 2*d := by
  apply Nat.lt_of_not_ge
  intro h
  apply hX.not_ge
  calc
    4^d = 2^(2*d) := by rw [Nat.pow_mul]
    _ ≤ 2^(p.1+p.2) := Nat.pow_le_pow_right (by decide) h
    _ ≤ 2^p.1 * 3^p.2 := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ X := mem_grid.mp hp

private lemma step_bound {a b : ℕ} {v : ℤ} (ha : a < 2*d) (hb : b < 2*d)
    (he : (b : ℤ) = a + d*v) : -1 ≤ v ∧ v ≤ 1 := by
  constructor
  · by_contra! h
    have le := Int.mul_le_mul_of_nonneg_left (show v ≤ -2 by omega) (Int.natCast_nonneg d)
    omega
  · by_contra! h
    have le := Int.mul_le_mul_of_nonneg_left (show 2 ≤ v by omega) (Int.natCast_nonneg d)
    omega

private lemma oriented_hit (hX : X < 4^d) (hc : Axes d X C) (hg : Diag d X C)
    (p : ℕ → ℕ × ℕ) (hp : ∀ t ≤ d, p t ∈ grid X)
    (v w : ℤ) (hv : 0 < w ∨ (w = 0 ∧ 0 < v))
    (hs : ∀ t ≤ d, ((p t).1 : ℤ) = (p 0).1 + t*v ∧ ((p t).2 : ℤ) = (p 0).2 + t*w) :
    ∃ t ≤ d, p t ∈ C := by
  have h0 := grid_sum_lt hX (hp 0 (by omega))
  have hd := grid_sum_lt hX (hp d le_rfl)
  obtain ⟨hx,hy⟩ := hs d le_rfl
  have bx := step_bound (by omega) (by omega) hx
  have by' := step_bound (by omega) (by omega) hy
  have hlast := mem_grid.mp (hp d le_rfl)
  have dirs : (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 1) ∨ (v = -1 ∧ w = 1) := by
    by_contra! hn
    have he : v = 1 ∧ w = 1 := by omega
    rw [he.1, mul_one] at hx
    rw [he.2, mul_one] at hy
    omega
  rcases dirs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [mul_one, mul_zero, add_zero] at hx hy hs
    rw [show (p d).1 = d + (p 0).1 by omega, show (p d).2 = (p 0).2 by omega] at hlast
    obtain ⟨t,ht,hm⟩ := hc.1 _ _ hlast
    have := hs t ht
    exact ⟨t,ht,by rwa [show p t = ((p 0).1+t,(p 0).2) by ext <;> omega]⟩
  · simp only [mul_one, mul_zero, add_zero] at hx hy hs
    rw [show (p d).1 = (p 0).1 by omega, show (p d).2 = d + (p 0).2 by omega] at hlast
    obtain ⟨t,ht,hm⟩ := hc.2 _ _ hlast
    have := hs t ht
    exact ⟨t,ht,by rwa [show p t = ((p 0).1,(p 0).2+t) by ext <;> omega]⟩
  · simp only [mul_one, mul_neg] at hx hy hs
    rw [show (p d).2 = d + (p 0).2 by omega] at hlast
    obtain ⟨t,ht,hm⟩ := hg _ _ hlast
    have := hs t ht
    exact ⟨t,ht,by rwa [show p t = ((p d).1+(d-t),(p 0).2+t) by ext <;> omega]⟩

/-- Below 4^d all lattice progressions are covered by the three listed directions.
A decreasing progression is handled by reversing it. -/
theorem gridCover_iff (hX : X < 4^d) : GridCover d X C ↔ Axes d X C ∧ Diag d X C := by
  refine ⟨GridCover.axes_diag, ?_⟩
  rintro ⟨hc,hg⟩ p ⟨hp,v,w,hne,hs⟩
  by_cases hv : 0 < w ∨ (w = 0 ∧ 0 < v)
  · exact oriented_hit hX hc hg p hp v w hv hs
  obtain ⟨t,ht,hm⟩ := oriented_hit hX hc hg (fun t => p (d-t))
    (fun t _ => hp _ (Nat.sub_le _ _)) (-v) (-w) (by omega) (by
      intro t ht
      obtain ⟨hx,hy⟩ := hs (d-t) (Nat.sub_le _ _)
      obtain ⟨hx',hy'⟩ := hs d le_rfl
      simp only [Nat.sub_zero, hx, hy, hx', hy', Nat.cast_sub ht]
      constructor <;> ring)
  exact ⟨d-t,Nat.sub_le _ _,hm⟩

section Mixed
variable {α : Type*}

/-- The first r colors are indexed by Fin r. The last color is none. -/
def MixedForces (V : Finset α) (E : (ℕ → α) → Prop) (d r : ℕ) : Prop :=
  ∀ χ : α → Option (Fin r),
    (∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ ∃ i, χ x = some i ∧ χ y = some i) ∨
    ∃ p, E p ∧ ∀ t ≤ d, χ (p t) = none

/-- The coloring characterization applies to an arbitrary finite vertex set
and arbitrary family of (d+1)-term sequences, including any prime simplex. -/
theorem mixedForces_iff {V : Finset α} {E : (ℕ → α) → Prop}
    (hV : ∀ p, E p → ∀ t ≤ d, p t ∈ V) (r : ℕ) :
    MixedForces V E d r ↔
      ∀ C : Finset α, (∀ p, E p → ∃ t ≤ d, p t ∈ C) → r < #C := by
  classical
  constructor
  · intro h C hc
    by_contra! hcard
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥C ≤ Fintype.card (Fin r) by simpa)
    let χ : α → Option (Fin r) := fun x => if hx : x ∈ C then some (f ⟨x,hx⟩) else none
    rcases h χ with ⟨x,_,y,_,hne,i,hx,hy⟩ | ⟨p,hp,hχ⟩
    · have hx' : x ∈ C := by by_contra ht; simp [χ,ht] at hx
      have hy' : y ∈ C := by by_contra ht; simp [χ,ht] at hy
      simp only [χ, dite_eq_left hx', dite_eq_left hy', Option.some.injEq] at hx hy
      exact hne (congrArg Subtype.val (f.injective (hx.trans hy.symm)))
    · obtain ⟨t,ht,hm⟩ := hc p hp
      simpa [χ,hm] using hχ t ht
  · intro h χ
    by_contra! bad
    let C := V.filter (fun x => ∃ i, χ x = some i)
    have hc : ∀ p, E p → ∃ t ≤ d, p t ∈ C := by
      intro p hp
      obtain ⟨t,ht,hn⟩ := bad.2 p hp
      refine ⟨t,ht,mem_filter.mpr ⟨hV p hp t ht,?_⟩⟩
      cases e : χ (p t) with
      | none => contradiction
      | some i => exact ⟨i,rfl⟩
    have pick (x : ↥C) : ∃ i, χ x.val = some i := (mem_filter.mp x.property).2
    choose f hf using pick
    have inj : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      by_contra hn
      exact bad.1 _ (mem_filter.mp a.property).1 _ (mem_filter.mp b.property).1 hn
        (f b) (by rw [hf,he]) (hf b)
    exact (h C hc).not_ge (by simpa using Fintype.card_le_of_injective f inj)

theorem mixed_grid_iff (d X r : ℕ) :
    MixedForces (grid X) (IsGridAP d X) d r ↔
    ∀ C : Finset (ℕ × ℕ), GridCover d X C → r < #C :=
  mixedForces_iff (fun _ hp => hp.1) r

theorem grid_lower {B : ℕ} (hd : 2 ≤ d) (lo : 2^d * 3^B ≤ 3^d)
    (hi : 3^d < 2^d * 3^(B+1)) (h : GridCover d X C) : F d B X ≤ #C := by
  obtain ⟨n,b,hw⟩ := width_exists d X
  rw [count_eq hd lo hi hw]
  exact axes_lower hw h.axes_diag.1

end Mixed
end MasterThesis.Simplex
