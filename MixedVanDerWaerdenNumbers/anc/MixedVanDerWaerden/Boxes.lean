module
public import MixedVanDerWaerden.Cover
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact reduction of axis-parallel covers of n × k × k^d boxes to rectangles.
The extra axes have length k, so each line in such an axis is a single progression. -/
@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset

variable {k n d t : ℕ}

def Rectangle (k n : ℕ) (R : ℕ → Finset ℕ) : Prop :=
  (∀ y < k, Covers k n (R y)) ∧ (∀ y < k, ∀ z ∈ R y, z < n) ∧
  (∀ z < n, ∃ y < k, z ∈ R y)

def RectCosts (k n : ℕ) : Set ℕ :=
  {t | ∃ R, Rectangle k n R ∧ (∑ y ∈ range k, #(R y)) = t}

/-- Fixing the d extra coordinates gives a rectangle. Varying any one
of them must also meet the cover. -/
def BoxCosts (k n d : ℕ) : Set ℕ :=
  {t | ∃ B : (Fin d → Fin k) → ℕ → Finset ℕ, (∀ a, Rectangle k n (B a)) ∧
    (∀ a y, y < k → ∀ z < n, ∀ i : Fin d, ∃ u, z ∈ B (Function.update a i u) y) ∧
    (∑ a, ∑ y ∈ range k, #(B a y)) = t}

theorem box_lower (d : ℕ) (lower : ∀ s ∈ RectCosts k n, t ≤ s) :
    ∀ v ∈ BoxCosts k n d, k^d*t ≤ v := by
  rintro v ⟨B,rect,_,rfl⟩
  have h := sum_le_sum (s := univ) (fun a _ => lower _ ⟨B a,rect a,rfl⟩)
  simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using h

/-- The sum of the short coordinates modulo k indexes a row of R. -/
theorem box_lift [NeZero k] (d : ℕ) (cost : t ∈ RectCosts k n) :
    k^d*t ∈ BoxCosts k n d := by
  obtain ⟨R,⟨rows,sub,cols⟩,rfl⟩ := cost
  let B := fun (a : Fin d → Fin k) (y : ℕ) => R ((Fin.ofNat k y) + ∑ i, a i).val
  have cast (u : Fin k) : Fin.ofNat k u.val = u := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt u.isLt
  refine ⟨B,?_,?_,?_⟩
  · intro a
    refine ⟨fun _ _ => rows _ (Fin.isLt _), fun _ _ => sub _ (Fin.isLt _), ?_⟩
    intro z hz
    obtain ⟨j,hj,hit⟩ := cols z hz
    let u : Fin k := ⟨j,hj⟩ - (∑ i, a i : Fin k)
    refine ⟨u.val,u.isLt,?_⟩
    unfold B
    rw [cast,show u + ∑ i, a i = (⟨j,hj⟩ : Fin k) from sub_add_cancel _ _]
    exact hit
  · intro a y _ z hz i
    obtain ⟨j,hj,hit⟩ := cols z hz
    let v := ∑ l ∈ univ \ {i}, a l
    refine ⟨(⟨j,hj⟩ : Fin k) - Fin.ofNat k y - v,?_⟩
    unfold B
    rw [sum_update_of_mem (mem_univ i),sub_add_cancel,add_sub_cancel]
    exact hit
  · have slice (a : Fin d → Fin k) :
        ∑ y ∈ range k, #(B a y) = ∑ y ∈ range k, #(R y) := by
      rw [← Fin.sum_univ_eq_sum_range (fun y => #(B a y)),
          ← Fin.sum_univ_eq_sum_range (fun y => #(R y))]
      simp only [B,cast]
      exact Equiv.sum_comp (Equiv.addRight (∑ i, a i)) (fun y : Fin k => #(R y.val))
    simp only [slice,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem box_minimum [NeZero k] (d : ℕ) (h : IsLeast (RectCosts k n) t) :
    IsLeast (BoxCosts k n d) (k^d*t) :=
  ⟨box_lift d h.1, fun _ hv => box_lower d (fun _ hs => h.2 hs) _ hv⟩

theorem rectangle_minimum_exists [NeZero k] (n : ℕ) : ∃ t, IsLeast (RectCosts k n) t := by
  classical
  have ex : ∃ s, s ∈ RectCosts k n := by
    refine ⟨_,fun _ => range n,⟨?_,fun _ _ _ hz => mem_range.mp hz,?_⟩,rfl⟩
    · intro y hy a s hs fit
      exact ⟨0,Nat.pos_of_ne_zero (NeZero.ne k),mem_range.mpr (by rw [mul_zero]; omega)⟩
    · exact fun z hz => ⟨0,Nat.pos_of_ne_zero (NeZero.ne k),mem_range.mpr hz⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

end MixedVanDerWaerden
