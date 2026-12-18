module
public import ChapterOne.Simplex.Exchange
public import ChapterOne.Simplex.Packing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.Simplex
open Finset
variable {d X n b B : ℕ}

def cutoff (d : ℕ) : ℕ := 2^(2*d+d/1000)

lemma cutoff_small (d : ℕ) : cutoff d ≤ 2^d*3^d := by
  unfold cutoff
  rw [show 2*d+d/1000 = d+(d+d/1000) by omega,pow_add]
  exact Nat.mul_le_mul_left _ (pow23 (by omega))

set_option exponentiation.threshold 1600 in
lemma width_ratio (hw : Width d X n b) (hn : 0 < n) :
    369*d ≤ 631 + 1000*b := by
  have low := (hw.1 (n-1)).mp (by omega)
  have hi : X < 2^(d+n)*3^b := lt_of_not_ge fun he => (lt_irrefl b) ((hw.2 b).mpr he)
  have h : 3^d ≤ 2^(d+1)*3^b := by
    have e : 2^(d+n)*3^b = 2^(n-1)*(2^(d+1)*3^b) := by
      rw [← mul_assoc,← pow_add,show n-1+(d+1)=d+n by omega]
    rw [e] at hi
    exact (Nat.lt_of_mul_lt_mul_left (low.trans_lt hi)).le
  have hp : 3^(d*1000) ≤ 3^(631*(d+1)+b*1000) := calc
    _ ≤ (2^(d+1)*3^b)^1000 := by rw [pow_mul]; exact Nat.pow_le_pow_left h _
    _ = (2^1000)^(d+1)*3^(b*1000) := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm (d+1),pow_mul 2 1000,pow_mul 3]
    _ ≤ _ := by
      rw [pow_add 3,pow_mul 3 631]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide +kernel : 2^1000 ≤ 3^631) _)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hp
  omega

set_option exponentiation.threshold 1600 in
lemma width_top (hw : Width d X n b) (hn : 0 < n) (hx : X < cutoff d) :
    1000*(n-1) < 417*d := by
  have low := (hw.1 (n-1)).mp (by omega)
  have hp : 2^((n-1)*1000+1584*d) < 2^((2*d+d/1000)*1000) := calc
    _ ≤ (2^(n-1)*3^d)^1000 := by
      rw [pow_add,mul_pow,← pow_mul,← pow_mul,mul_comm d,pow_mul 2 1584,pow_mul 3]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel : 2^1584 ≤ 3^1000) _)
    _ < _ := by rw [pow_mul]; exact Nat.pow_lt_pow_left (low.trans_lt hx) (by decide)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

theorem big_cover (hd : 500 ≤ d) (lo : 2^d*3^B ≤ 3^d)
    (hi : 3^d < 2^d*3^(B+1)) (hx : X < cutoff d) :
    ∃ C, #C ≤ F d B X ∧ Truncated d X C := by
  obtain ⟨n,b,hw⟩ := width_exists d X
  rw [count_eq (by omega) lo hi hw]
  apply cover_of_pairs hw (hx.trans_le (cutoff_small d))
  by_cases hn : n ≤ b
  · exact easy_pairs hn
  have := width_ratio hw (by omega)
  have := width_top hw (by omega) hx
  exact wide_pairs (by omega)

/-- Equality means there is a cover of this size and no smaller one. -/
def Exact (d X k : ℕ) :=
  (∃ C, #C = k ∧ Axes d X C ∧ Diag d X C) ∧
  ∀ C, Axes d X C → k ≤ #C

lemma exact_of_cover (hd : 2 ≤ d) (lo : 2^d*3^B ≤ 3^d)
    (hi : 3^d < 2^d*3^(B+1)) (hx : X < 4^d)
    (h : ∃ C, #C ≤ F d B X ∧ Truncated d X C) : Exact d X (F d B X) := by
  obtain ⟨n,b,hw⟩ := width_exists d X
  have lower (C) (hc : Axes d X C) : F d B X ≤ #C := by
    rw [count_eq hd lo hi hw]
    exact axes_lower hw hc
  obtain ⟨C,hc,ht⟩ := h
  obtain ⟨ha,hg⟩ := full_of_truncated hx ht
  exact ⟨⟨C,le_antisymm hc (lower C ha),ha,hg⟩,lower⟩

lemma four_le (d : ℕ) : 4^d ≤ cutoff d := by
  rw [show 4^d = 2^(2*d) by rw [pow_mul]; rfl]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem exact_large (hd : 500 ≤ d) (lo : 2^d*3^B ≤ 3^d)
    (hi : 3^d < 2^d*3^(B+1)) (hx : X < 4^d) : Exact d X (F d B X) :=
  exact_of_cover (by omega) lo hi hx (big_cover hd lo hi (hx.trans_le (four_le d)))

theorem exact_initial (hd : 2 ≤ d) (lo : 2^d*3^B ≤ 3^d)
    (hi : 3^d < 2^d*3^(B+1)) (hx : X < 4^d) (hz : X < 2^B*3^d) :
    Exact d X (F d B X) := by
  apply exact_of_cover hd lo hi hx
  obtain ⟨n,b,hw⟩ := width_exists d X
  rw [count_eq hd lo hi hw]
  apply cover_of_pairs hw ((hx.trans_le (four_le d)).trans_le (cutoff_small d))
  apply easy_pairs
  have hB : n ≤ B := le_of_not_gt fun he => hz.not_ge ((hw.1 _).mp he)
  cases n with
  | zero => omega
  | succ m => exact hB.trans (hw.B_le_b lo)

end MasterThesis.Simplex
