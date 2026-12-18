module
public import ChapterOne.Simplex.CheckRange
public section
namespace MasterThesis.Simplex
open CheckRange

/-- Fifteen batches cover the 465 remaining lengths. -/
private lemma batches (i : ℕ) (h : i < 15) : block (35 + 32*i) 32 = true := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem exact_35 {d X B : ℕ} (hd : 35 ≤ d) (lo : 2^d*3^B ≤ 3^d)
    (hi : 3^d < 2^d*3^(B+1)) (hx : X < 4^d) : Exact d X (F d B X) := by
  by_cases big : 500 ≤ d
  · exact exact_large big lo hi hx
  have test := batches ((d-35)/32) (by omega)
  rw [block,List.all_eq_true] at test
  have ht := test ((d-35)%32) (List.mem_range.mpr (by omega))
  rw [show 35+32*((d-35)/32)+(d-35)%32 = d by omega] at ht
  obtain ⟨n,b,hw⟩ := width_exists d X
  apply exact_of_cover (by omega) lo hi hx
  rw [count_eq (by omega) lo hi hw]
  exact via_sweep hd hw hx ht

end MasterThesis.Simplex
