module
public import MixedVanDerWaerden.FaceTrace
import Mathlib.Tactic.FinCases

/-! Consequences of the two possible types of projection triple.
The letters of a reflection pair have adjacent codes 2a and 2a+1.
The tests below only use points with at most two reflection pairs. -/

@[expose] public section
namespace MixedVanDerWaerden.Eight

def entry (a b c d i : ℕ) := if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def moving (a b c d : ℕ) : Bool :=
  decide (a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧ (8 ≤ a ∨ 8 ≤ b ∨ 8 ≤ c ∨ 8 ≤ d))

def skip (j i : ℕ) := if i < j then i else i+1

/-- Cell membership, the two letters in each coordinate, and the
three possible witnesses on a line after removing a fixed coordinate.
The removed entry in the line description is always coded by zero. -/
structure StarData where
  cell : ℕ → Prop
  tag : ℕ → ℕ → ℕ → Prop
  onLine : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop

def StarData.wit (D : StarData) (a b c d j r : ℕ) :=
  D.onLine (if j = 0 then 0 else a) (if j = 1 then 0 else b)
    (if j = 2 then 0 else c) (if j = 3 then 0 else d) j r

def change (star : Bool) (r i : ℕ) := if star then (if i = r then 1 else 0) else r
def pick (star : Bool) (j i : ℕ) := if star then skip j i else i

def Hit (P : ℕ → Prop) (L : ℕ → ℕ) := ∃ t : Fin 8, P (L t)

structure RowRules (star : Bool) (D : StarData) : Prop where
  total : ∀ r i, Hit (D.tag r i) id
  single : ∀ r i u v, decide (u < v ∧ v < 8) = true → D.tag r i u → D.tag r i v → False
  distinct : ∀ i u, star = true → D.tag 0 i u → D.tag 1 i u → False
  even : ∀ i u, star = true → decide (u % 2 = 1) = true → D.tag 0 i u → False
  cover : ∀ a b c d, moving a b c d = true → Hit D.cell (line a b c d)
  block : ∀ j u a, decide (j < 4 ∧ u < 8 ∧ a < 4) = true →
    ¬D.tag 0 j u → ¬D.tag 1 j u → ¬D.tag (if star then 1 else 2) j u → Hit D.cell (corner j u a)
  collision : ∀ a b c d j x y, (moving a b c d && decide (j < 4 ∧
    entry a b c d j < 8 ∧ x < y ∧ y < 8)) = true →
    D.cell (line a b c d x) → D.cell (line a b c d y) →
    ¬D.wit a b c d j (pick star j 0) → ¬D.wit a b c d j (pick star j 1) →
    ¬D.wit a b c d j (pick star j 2) → False
  fixed : ∀ a b c d j r i, decide (i < 4 ∧ i ≠ j ∧ entry a b c d i < 8) = true →
    D.onLine a b c d j r → ¬D.tag (change star r i) i (entry a b c d i) → False
  parallel : ∀ a b c d j r i l t u, decide (i < 4 ∧ l < 4 ∧ i ≠ j ∧ l ≠ j ∧
    8 ≤ entry a b c d i ∧ 8 ≤ entry a b c d l ∧ t < 8 ∧
    u = (if entry a b c d i = entry a b c d l then t else t ^^^ 1)) = true →
    D.onLine a b c d j r → D.tag (change star r i) i t → ¬D.tag (change star r l) l u → False

def NoHit (P : ℕ → Prop) (L : ℕ → ℕ) : Prop :=
    ¬P (L 0) → ¬P (L 1) → ¬P (L 2) → ¬P (L 3) →
    ¬P (L 4) → ¬P (L 5) → ¬P (L 6) → ¬P (L 7) → False

theorem hit_clause (P L) (hit : Hit P L) : NoHit P L := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  obtain ⟨i,hi⟩ := hit
  fin_cases i
  · exact h0 hi
  · exact h1 hi
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi
  · exact h6 hi
  · exact h7 hi

theorem total_clause (star) (D) (h : RowRules star D) (r i : ℕ) : NoHit (D.tag r i) id :=
  hit_clause _ _ (h.total r i)

theorem line_clause (star) (D) (h : RowRules star D) (a b c d : ℕ) (ok : moving a b c d = true) :
    NoHit D.cell (line a b c d) :=
  hit_clause _ _ (h.cover a b c d ok)

theorem block_clause (D) (h : RowRules true D) (j u a : ℕ)
    (ok : decide (j < 4 ∧ u < 8 ∧ a < 4) = true) (n : ¬D.tag 0 j u) (m : ¬D.tag 1 j u) :
    NoHit D.cell (corner j u a) :=
  hit_clause _ _ (h.block j u a ok n m m)

theorem lift_block_clause (D) (h : RowRules false D) (j u a : ℕ)
    (ok : decide (j < 4 ∧ u < 8 ∧ a < 4) = true)
    (n : ¬D.tag 0 j u) (m : ¬D.tag 1 j u) (l : ¬D.tag 2 j u) :
    NoHit D.cell (corner j u a) :=
  hit_clause _ _ (h.block j u a ok n m l)

/-- The two surviving hits disagree on the first d coordinates.
The rows witnessing them are ordered by the omitted coordinate. -/
structure Aligned (D : StarData) (d : ℕ) : Prop where
  zero : D.cell 0
  other : D.cell (if d = 1 then 1 else 9)
  agree : ∀ j k, decide (d ≤ j ∧ j < 4 ∧ d ≤ k ∧ k < 4 ∧ k ≠ j) = true →
    D.tag (j-d) k 0
  odd : ∀ j t, decide (d ≤ j ∧ j < 4 ∧ t % 2 = 0) = true →
    D.tag (j-d) j t → False
  equal : ∀ j t, decide (d = 2 ∧ d ≤ j ∧ j < 4) = true →
    D.tag (j-d) 0 t → ¬D.tag (j-d) 1 t → False
  unmarked : ∀ m t b, decide (d = 2 ∧ b < 2 ∧ m % 2 = t % 2) = true →
    D.tag 2 2 m → D.tag 2 3 t →
    ¬D.tag 2 0 b → ¬D.tag 2 0 (b+2) → ¬D.tag 2 0 (b+4) → ¬D.tag 2 0 (b+6) →
    ¬D.tag 2 1 b → ¬D.tag 2 1 (b+2) → ¬D.tag 2 1 (b+4) → ¬D.tag 2 1 (b+6) → False

end MixedVanDerWaerden.Eight
end
