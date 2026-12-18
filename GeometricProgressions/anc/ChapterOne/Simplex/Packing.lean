module

public import ChapterOne.Simplex.Basic
import Mathlib.Data.Nat.Find

@[expose] public section
namespace MasterThesis.Simplex
open Finset

private lemma initial_segment (X : ℕ) (f : ℕ → ℕ)
    (hm : Monotone f) (hx : X < f X) : ∃ n, ∀ i, i < n ↔ f i ≤ X := by
  have h : ∃ i, X < f i := ⟨X, hx⟩
  refine ⟨Nat.find h, fun i => ⟨fun hi => le_of_not_gt (Nat.find_min h hi), ?_⟩⟩
  intro hi
  exact lt_of_not_ge fun hge => (Nat.find_spec h).not_ge ((hm hge).trans hi)

/-- Both families of admissible indices are finite initial segments, including for X = 0. -/
theorem width_exists (d X : ℕ) : ∃ n b, Width d X n b := by
  obtain ⟨n, hn⟩ := initial_segment X (fun i => 2^i * 3^d)
    (fun _ _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
    (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  obtain ⟨b, hb⟩ := initial_segment X (fun j => 2^(d+n) * 3^j)
    (fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
    ((Nat.lt_pow_self (by decide : 1 < 3)).trans_le
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
  exact ⟨n,b,hn,hb⟩

variable {d B X n b : ℕ}

/-- The vertical edges beginning at row 0 occupy columns strictly below n.
The b horizontal edges can all start at column n, so these two packings are disjoint. -/
theorem axes_lower {C : Finset (ℕ × ℕ)} (hw : Width d X n b) (hc : Axes d X C) :
    b + n ≤ #C := by
  let left := fun p : ℕ × ℕ => p.1 < n
  have hv : range n ⊆ (C.filter left).image Prod.fst := by
    intro i hi
    have hin := mem_range.mp hi
    obtain ⟨t, _, ht⟩ := hc.2 i 0 ((hw.1 i).mp hin)
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨ht,hin⟩, rfl⟩
  have hh : range b ⊆ (C.filter (fun p => ¬ left p)).image Prod.snd := by
    intro j hj
    obtain ⟨t, _, ht⟩ := hc.1 n j ((hw.2 j).mp (mem_range.mp hj))
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨ht, not_lt.mpr (Nat.le_add_right n t)⟩, rfl⟩
  rw [Nat.add_comm, ← card_filter_add_card_filter_not (s := C) left]
  simpa only [card_range] using Nat.add_le_add ((card_le_card hv).trans card_image_le)
    ((card_le_card hh).trans card_image_le)

private lemma tail_weight (d i j : ℕ) :
    2^i * (2^(d+1) * 3^j) = 2^(d+(i+1)) * 3^j := by
  rw [← Nat.mul_assoc, ← Nat.pow_add, show i + (d+1) = d + (i+1) by omega]

/-- The two tests in the maximum defining T. -/
lemma tail_le_iff (hw : Width d X n b) (i : ℕ) :
    2^i * T d B ≤ X ↔ i < n ∧ 2^(d+(i+1)) * 3^B ≤ X := by
  rw [hw.1, ← tail_weight]
  unfold T
  rcases le_total (3^d) (2^(d+1) * 3^B) with h | h
  · rw [max_eq_right h]
    exact ⟨fun h' => ⟨(Nat.mul_le_mul_left _ h).trans h', h'⟩, And.right⟩
  · rw [max_eq_left h]
    exact ⟨fun h' => ⟨h', (Nat.mul_le_mul_left _ h).trans h'⟩, And.left⟩

private lemma row_bound (hi : 3^d < 2^d * 3^(B+1)) (hw : Width d X n b) :
    b ≤ B+1 := by
  have hx := mt (hw.1 n).mpr (Nat.lt_irrefl n)
  apply le_of_not_gt
  intro h
  apply hx
  calc
    2^n * 3^d ≤ 2^n * (2^d * 3^(B+1)) := Nat.mul_le_mul_left _ hi.le
    _ = 2^(d+n) * 3^(B+1) := by rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm n d]
    _ ≤ X := (hw.2 _).mp h

lemma Width.B_le_b {m : ℕ} (hw : Width d X (m+1) b) (lo : 2^d * 3^B ≤ 3^d) :
    B ≤ b := by
  apply le_of_not_gt
  intro h
  have hle : 2^(d+1) * 3^b ≤ 3^d := by
    calc
      2^(d+1) * 3^b = 2^d * (3^b * 2) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]
      _ ≤ 2^d * (3^b * 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))
      _ ≤ 2^d * 3^B := by
        rw [← Nat.pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
      _ ≤ 3^d := lo
  apply Nat.lt_irrefl b
  rw [hw.2, ← tail_weight]
  exact (Nat.mul_le_mul_left _ hle).trans ((hw.1 m).mp (Nat.lt_succ_self _))

private lemma tail_indices {m : ℕ} (lo : 2^d * 3^B ≤ 3^d)
    (hw : Width d X (m+1) b) :
    ((range X).filter fun i => 2^i * T d B ≤ X) =
      range (if B < b then m+1 else m) := by
  have hmx : m < X := Nat.lt_two_pow_self.trans_le
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
      ((hw.1 m).mp (Nat.lt_succ_self _)))
  ext i
  rw [mem_filter, mem_range, mem_range, tail_le_iff hw]
  by_cases him : i < m
  · have hi : 2^(d+(i+1)) * 3^B ≤ X := by
      calc
        2^(d+(i+1)) * 3^B = 2^(i+1) * (2^d * 3^B) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (i+1) d]
        _ ≤ 2^(i+1) * 3^d := Nat.mul_le_mul_left _ lo
        _ ≤ X := (hw.1 (i+1)).mp (by omega)
    split <;> omega
  · by_cases he : i = m
    · subst i
      rw [← hw.2]
      split <;> omega
    · split <;> omega

/-- The number of disjoint axis-parallel edges is the count of terms in (2)
up to X. The last potential term in the second block is present precisely
when the first block has an extra horizontal row at index B. -/
theorem count_eq (_hd : 2 ≤ d) (lo : 2^d * 3^B ≤ 3^d)
    (hi : 3^d < 2^d * 3^(B+1)) (hw : Width d X n b) : F d B X = b+n := by
  have hb := row_bound hi hw
  unfold F
  cases n with
  | zero =>
    have hhead : ((range (B+1)).filter fun j => 2^d * 3^j ≤ X) = range b := by
      ext j
      rw [mem_filter, mem_range, mem_range]
      have hj := hw.2 j
      simp only [Nat.add_zero] at hj
      omega
    have htail : ((range X).filter fun i => 2^i * T d B ≤ X) = ∅ := by
      ext i
      simp [tail_le_iff hw]
    rw [hhead, htail, card_range, card_empty]
  | succ m =>
    have hhead : ((range (B+1)).filter fun j => 2^d * 3^j ≤ X) = range (B+1) := by
      apply filter_true_of_mem
      intro j hj
      have hX := (hw.1 0).mp (Nat.zero_lt_succ m)
      rw [Nat.pow_zero, Nat.one_mul] at hX
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_lt_succ (mem_range.mp hj)))).trans (lo.trans hX)
    rw [hhead, tail_indices lo hw, card_range, card_range]
    have hmin := hw.B_le_b lo
    split <;> omega

end MasterThesis.Simplex
