module

public import ChapterTwo.PentagonGrid
import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace MasterThesis.PentagonPalette

open PentagonGrid

def first : Index → Fin 3
  | 0 => 2
  | 1 | 3 => 0
  | _ => 1

def second : Index → Fin 3
  | 0 | 3 => 0
  | 1 => 1
  | _ => 2

/-- Entries in the ten holes will never be used. -/
def joint : Index → Index → Fin 3
  | 0, _ => 2
  | 2, 2 => 2
  | 2, _ => 1
  | 3, 2 | 3, 4 => 2
  | 4, _ => 1
  | _, _ => 0

def paint : Option Index → Option Index → Fin 3
  | none, none => 0
  | some i, none => first i
  | none, some j => second j
  | some i, some j => joint i j

def allowed : Option Index → Option Index → Prop
  | some i, some j => (i,j) ∉ holes
  | _, _ => True

def misses (x y : Option Index) : Prop := x = none ∨ y = none

def compatible : Option Index → Option Index → Prop
  | some i, some j => Near i j
  | _, _ => True

theorem turn_near : ∀ a s i j, Near i j → Near (turn a s i) (turn a s j) := by decide

theorem shift_near : ∀ a i j : Index, Near (a+i) (a+j) ↔ Near i j := by decide

theorem first_ok : ∀ i j, Near i j → first i ≠ first j := by decide

theorem second_ok : ∀ i j, Near i j → second i ≠ second j := by decide

theorem first_joint : ∀ i j k, Near i j → (j,k) ∉ holes → first i ≠ joint j k := by
  decide

theorem second_joint : ∀ i j k, Near i k → (j,k) ∉ holes → second i ≠ joint j k := by
  decide

theorem joint_ok : ∀ i j k l, Near i k → Near j l →
    (i,j) ∉ holes → (k,l) ∉ holes → joint i j ≠ joint k l := by
  decide

theorem reverse_near {i j} (h : Near i j) : Near j i := h.symm

theorem proper {i j k l : Option Index} (hi : allowed i j) (hk : allowed k l)
    (hx : compatible i k) (hy : compatible j l)
    (edge : ¬(misses i k ∧ misses j l)) : paint i j ≠ paint k l := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [misses, reduceCtorEq, or_true, true_or, and_true, true_and, not_true_eq_false,
      paint, allowed, compatible, false_or, not_false_eq_true] at *
  · exact second_ok _ _ hy
  · exact second_joint _ _ _ hy hk
  · exact first_ok _ _ hx
  · exact first_joint _ _ _ hx hk
  · exact (second_joint _ _ _ (reverse_near hy) hi).symm
  · exact (first_joint _ _ _ (reverse_near hx) hi).symm
  · exact joint_ok _ _ _ _ hx hy hi hk

end MasterThesis.PentagonPalette
