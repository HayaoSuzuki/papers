module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace MasterThesis.Simplex
open Finset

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
