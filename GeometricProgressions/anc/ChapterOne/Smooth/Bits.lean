module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Bit-sliced certificates. Bit i of each natural number describes row i.
All definitions used to check data reduce in the kernel. -/
@[expose] public section
namespace MasterThesis.SmoothProof

variable {α : Type}

def onBit (m i : ℕ) : Prop := m.testBit i = true

@[simp] theorem off_zero (i : ℕ) : ¬ onBit 0 i := by
  simp [onBit]

@[simp] theorem on_and (x y i : ℕ) : onBit (x &&& y) i ↔ onBit x i ∧ onBit y i := by
  simp [onBit, Nat.testBit_and]

@[simp] theorem on_or (x y i : ℕ) : onBit (x ||| y) i ↔ onBit x i ∨ onBit y i := by
  simp [onBit, Nat.testBit_or]

def removeBits (x y : ℕ) := x ^^^ (x &&& y)

@[simp] theorem on_remove (x y i : ℕ) :
    onBit (removeBits x y) i ↔ onBit x i ∧ ¬onBit y i := by
  unfold removeBits onBit
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

def inside (x y : ℕ) := x &&& y == x

theorem inside.elim {x y i : ℕ} (h : inside x y = true) (hi : onBit x i) : onBit y i := by
  have he : x &&& y = x := by simpa [inside] using h
  exact ((on_and _ _ _).mp (show onBit (x &&& y) i by rw [he]; exact hi)).2

def merge (l : List ℕ) := l.foldr (· ||| ·) 0

@[simp] theorem on_merge (l : List α) (f : α → ℕ) (i : ℕ) :
    onBit (merge (l.map f)) i ↔ ∃ x ∈ l, onBit (f x) i := by
  induction l with
  | nil => simp [merge]
  | cons x l ih => simp [merge] at *; rw [ih]

def bit (i m : ℕ) := (m.testBit i).toNat

lemma bit_iff {i m : ℕ} : bit i m = 1 ↔ onBit m i := by
  simp [bit, onBit]

lemma bit_zero {i m : ℕ} : bit i m = 0 ↔ ¬ onBit m i := by
  simp [bit, onBit]

def votes (i : ℕ) (l : List ℕ) := (l.map (bit i)).sum

@[simp] lemma votes_nil (i : ℕ) : votes i [] = 0 := rfl

@[simp] lemma votes_cons (i x : ℕ) (l : List ℕ) :
    votes i (x::l) = bit i x + votes i l := by simp [votes]

lemma votes_of_mem {i x : ℕ} {l : List ℕ} (h : x ∈ l) (hx : onBit x i) :
    1 ≤ votes i l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [votes_cons]
    rcases List.mem_cons.mp h with rfl|hm
    · rw [bit_iff.mpr hx]; omega
    · exact (ih hm).trans (Nat.le_add_left _ _)

/-- Bit-sliced increment of binary counters, one counter per row. -/
def push (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::l => (x ^^^ y) :: if x &&& y == 0 then l else push (x &&& y) l

def value (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::l => bit i x + 2 * value i l

lemma value_push (i x : ℕ) (l : List ℕ) :
    value i (push x l) = bit i x + value i l := by
  induction l generalizing x with
  | nil => simp [push, value]
  | cons y l ih =>
    have e : bit i (x ^^^ y) + 2*bit i (x &&& y) = bit i x + bit i y := by
      simp only [bit, Nat.testBit_xor, Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> decide
    rw [push, value, value]
    split
    · rename_i hz
      rw [beq_iff_eq.mp hz, bit_zero.mpr (off_zero _)] at e
      omega
    · rw [ih]; omega

def counters (l : List ℕ) := l.foldr push []

theorem count_eq (i : ℕ) (l : List ℕ) : value i (counters l) = votes i l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change value i (push x (counters l)) = _
    rw [value_push, ih, votes_cons]

/-- Compare every row with m, starting with the low bit. -/
def equalMask (rows m : ℕ) : List ℕ → ℕ
  | [] => if m == 0 then rows else 0
  | x::l => (if m % 2 == 1 then x else removeBits rows x) &&& equalMask rows (m/2) l

theorem equalMask_sound {rows i m : ℕ} {l : List ℕ} (h : onBit (equalMask rows m l) i) :
    value i l = m := by
  induction l generalizing m with
  | nil =>
    rw [equalMask] at h
    split at h
    · rename_i e; exact (beq_iff_eq.mp e).symm
    · exact (off_zero _ h).elim
  | cons x l ih =>
    rw [equalMask, on_and] at h
    rw [value, ih h.2]
    have hx := h.1
    split at hx
    · rename_i e; rw [bit_iff.mpr hx]; have := beq_iff_eq.mp e; omega
    · rename_i e
      rw [bit_zero.mpr ((on_remove _ _ _).mp hx).2]
      have : m % 2 ≠ 1 := by simpa using e
      omega

def uniqueMask (l : List ℕ) := merge (counters l).tail

theorem unique_sound {i : ℕ} {l : List ℕ} (h : ¬ onBit (uniqueMask l) i) : votes i l ≤ 1 := by
  have aux (t : List ℕ) (ht : ¬onBit (merge t) i) : value i t = 0 := by
    induction t with
    | nil => rfl
    | cons x t ih =>
      change ¬ onBit (x ||| merge t) i at ht
      rw [on_or, not_or] at ht
      rw [value, bit_zero.mpr ht.1, ih ht.2]
  rw [← count_eq]
  unfold uniqueMask at h
  generalize counters l = c at h ⊢
  cases c with
  | nil => exact Nat.zero_le _
  | cons x t =>
    rw [value, aux t h]
    simp only [bit, Nat.mul_zero, Nat.add_zero]
    cases x.testBit i <;> decide

end MasterThesis.SmoothProof
