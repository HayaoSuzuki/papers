module
public import MixedVanDerWaerden.Defect
import Mathlib.Tactic.FinCases

/-! Two finite obstructions for covers of the faces at side eight.

A block contains exactly one hit. A row is either a proper geometric
line or one fixed letter and three independent signs of a common pair.
The files Eight1.rup and Eight3.rup give hints for building proof terms.
All initial clauses are applications of the block rules below or of
one of the two hypotheses. The kernel checks the resulting terms. -/

@[expose] public section
namespace MixedVanDerWaerden.Eight

def pack (a b c d : ℕ) := a + 8*b + 64*c + 512*d

def slot (w t : ℕ) : ℕ := if w < 8 then w else if w = 8 then t else t ^^^ 1

def line (a b c d t : ℕ) :=
  pack (slot a t) (slot b t) (slot c t) (slot d t)

def valid (a b c d : ℕ) : Bool :=
  decide (a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10) &&
    decide (a < 8 ∨ b < 8 ∨ c < 8 ∨ d < 8) &&
    decide (8 ≤ a ∨ 8 ≤ b ∨ 8 ≤ c ∨ 8 ≤ d)

def corner (j u a t : ℕ) : ℕ :=
  let x := 2*a + t/4%2
  let y := 2*a + t/2%2
  let z := 2*a + t%2
  match j with
  | 0 => pack u x y z
  | 1 => pack x u y z
  | 2 => pack x y u z
  | _ => pack x y z u

def OneHit (P : ℕ → Prop) (L : ℕ → ℕ) : Prop :=
  (∃ i : Fin 8, P (L i)) ∧ ∀ i j : Fin 8, P (L i) → P (L j) → i = j

structure Rules (P : ℕ → Prop) : Prop where
  face : ∀ a b c d, valid a b c d = true → OneHit P (line a b c d)
  pair : ∀ j u a, decide (j < 4 ∧ u < 8 ∧ a < 4) = true → OneHit P (corner j u a)

theorem present (P L) (hit : OneHit P L) :
    ¬P (L 0) → ¬P (L 1) → ¬P (L 2) → ¬P (L 3) →
    ¬P (L 4) → ¬P (L 5) → ¬P (L 6) → ¬P (L 7) → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  obtain ⟨i,hi⟩ := hit.1
  fin_cases i
  · exact h0 hi
  · exact h1 hi
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi
  · exact h6 hi
  · exact h7 hi

theorem exclusive (P L) (hit : OneHit P L) (i j : ℕ)
    (valid : decide (i < j ∧ j < 8) = true) : P (L i) → P (L j) → False := by
  have h := of_decide_eq_true valid
  intro a b
  exact h.1.ne (congrArg Fin.val (hit.2 ⟨i,h.1.trans h.2⟩ ⟨j,h.2⟩ a b))

end MixedVanDerWaerden.Eight
end
