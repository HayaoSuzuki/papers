module
public import ChapterOne.Simplex.TwoFaces

/-! Branch on an arithmetic progression avoided by all the previously
chosen cover points. An incomplete list of progressions is safe. -/
@[expose] public section
namespace MasterThesis.Simplex.Propagation.Scan
open Finset Exponents

def edges (k n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n/(k-1))).flatMap fun j =>
    (List.range (n-(j+1)*(k-1))).map fun a => (a,j+1)

def scan (k n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => false
  | (a,s)::es, used, b =>
    if 0 < s ∧ a+s*(k-1) < n ∧
        (List.range k).all (fun i => !(used.testBit (a+s*i))) = true then
      b == 0 || (List.range k).all fun i => scan k n es (used ||| 2^(a+s*i)) (b-1)
    else scan k n es used b

variable {k n b used : ℕ} {C : Finset ℕ}

lemma sound (hc : Covers k n C) (es : List (ℕ × ℕ)) (h : scan k n es used b = true) :
    b < #(C.filter fun x => used.testBit x = false) := by
  induction es generalizing used b with
  | nil => simp [scan] at h
  | cons e es ih =>
    obtain ⟨a,s⟩ := e
    rw [scan] at h
    split at h
    · rename_i ok
      obtain ⟨i,hi,hit⟩ := hc a s ok.1 ok.2.1
      have mem := List.mem_range.mpr hi
      have free : used.testBit (a+s*i) = false := by simpa using List.all_eq_true.mp ok.2.2 i mem
      have point : a+s*i ∈ C.filter (fun x => used.testBit x = false) :=
        mem_filter.mpr ⟨hit,free⟩
      rw [Bool.or_eq_true] at h
      rcases h with h|h
      · rw [beq_iff_eq.mp h]
        exact card_pos.mpr ⟨_,point⟩
      have less := ih (List.all_eq_true.mp h i mem)
      have strict : #(C.filter fun x => (used ||| 2^(a+s*i)).testBit x = false) <
          #(C.filter fun x => used.testBit x = false) := by
        apply card_lt_card
        constructor
        · intro y hy
          simp only [mem_filter,Nat.testBit_or,Bool.or_eq_false_iff] at hy
          exact mem_filter.mpr ⟨hy.1,hy.2.1⟩
        · intro bad
          have := (mem_filter.mp (bad point)).2
          simp [Nat.testBit_or] at this
      omega
    · exact ih h

theorem bound (hk : 3 ≤ k) (h : scan k (n+1) (edges k (n+1)) 0 b = true) :
    mixed k b ≤ n := by
  apply mixed_le hk
  intro C hc
  exact (sound hc _ h).trans_le (card_filter_le _ _)

theorem three_five : mixed 3 4 ≤ 9 := bound (by decide) (by decide +kernel)
theorem six_three : mixed 6 2 ≤ 15 := bound (by decide) (by decide +kernel)

theorem three_six : mixed 3 5 ≤ 11 := bound (by decide) (by decide +kernel)
theorem four_five : mixed 4 4 ≤ 13 := bound (by decide) (by decide +kernel)
theorem six_four : mixed 6 3 ≤ 20 := bound (by decide) (by decide +kernel)

theorem four_six : mixed 4 5 ≤ 15 := bound (by decide) (by decide +kernel)

theorem four_seven : mixed 4 6 ≤ 17 := bound (by decide) (by decide +kernel)

end MasterThesis.Simplex.Propagation.Scan
