module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace MasterThesis.Simplex
open Finset

/-- The last horizontal row available when the first vertical column fits. -/
def index (d : ℕ) := Nat.log 3 (3^d / 2^d)

theorem index_spec (d : ℕ) :
    2^d*3^(index d) ≤ 3^d ∧ 3^d < 2^d*3^(index d+1) := by
  unfold index
  have h : 0 < 2^d := Nat.pow_pos (by decide)
  have hpos : 0 < 3^d / 2^d :=
    Nat.div_pos (Nat.pow_le_pow_left (by decide) _) h
  constructor
  · rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le h]
    exact Nat.pow_log_le_self _ hpos.ne'
  · rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul h]
    exact Nat.lt_pow_succ_log_self (by decide) _

theorem exists_B (d : ℕ) : ∃ B : ℕ, 2^d * 3^B ≤ 3^d ∧ 3^d < 2^d * 3^(B+1) :=
  ⟨index d,index_spec d⟩

def T (d B : ℕ) := max (3^d) (2^(d+1)*3^B)

def F (d B X : ℕ) :=
  #((range (B+1)).filter fun j => 2^d*3^j ≤ X) +
  #((range X).filter fun i => 2^i*T d B ≤ X)

def Width (d X n b : ℕ) : Prop :=
  (∀ i : ℕ, i < n ↔ 2^i*3^d ≤ X) ∧
  (∀ j : ℕ, j < b ↔ 2^(d+n)*3^j ≤ X)

def Axes (d X : ℕ) (C : Finset (ℕ × ℕ)) : Prop :=
  (∀ i j : ℕ, 2^(d+i)*3^j ≤ X → ∃ t ≤ d, (i+t,j) ∈ C) ∧
  (∀ i j : ℕ, 2^i*3^(d+j) ≤ X → ∃ t ≤ d, (i,j+t) ∈ C)

def Diag (d X : ℕ) (C : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j : ℕ, 2^i*3^(d+j) ≤ X → ∃ t ≤ d, (i+(d-t),j+t) ∈ C

end MasterThesis.Simplex
