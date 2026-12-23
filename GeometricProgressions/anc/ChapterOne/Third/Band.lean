module
public import ChapterOne.Smooth.SharpScale
import Mathlib.Tactic.Positivity

/-! Rows whose dyadic interval needs two points, and the columns
whose last vertical start is on one of those rows. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

structure Band (d X a n b r c J : ℕ) : Prop where
  scale : a = d/1000
  large : 1000 ≤ a
  lo : 2^(2*d) ≤ X
  hi : X < cutoff d
  width : Width d X n b
  rows : ∀ j, j < r ↔ second d * 3^j ≤ X
  cols : ∀ i, i < c ↔ 2^i * 3^(d+r) ≤ X
  mid : ∀ j, j < J ↔ 2^(d+c) * 3^j ≤ X
  reduced : Width d (X/3^r) c (J-r)

lemma band_exists (hd : 1000000 ≤ d) (lo : 4^d ≤ X) (hi : X < cutoff d) :
    ∃ a n b r c J, Band d X a n b r c J := by
  rw [show (4:ℕ)^d = 2^(2*d) by rw [pow_mul]; rfl] at lo
  obtain ⟨n,b,hw⟩ := width_exists d X
  have hp : 0 < second d := by unfold second; positivity
  let r := if second d ≤ X then Nat.log 3 (X/second d)+1 else 0
  have rows (j) : j < r ↔ second d * 3^j ≤ X := by
    rw [mul_comm,← Nat.le_div_iff_mul_le hp]
    unfold r
    split
    · rw [Nat.lt_succ_iff]
      exact Nat.le_log_iff_pow_le (by decide : 1 < 3) (Nat.div_pos (by assumption : second d ≤ X) hp).ne'
    · rw [Nat.div_eq_of_lt (by omega)]
      exact iff_of_false (by omega) (Nat.pow_pos (by decide : 0 < 3)).not_ge
  obtain ⟨c,m,hc⟩ := width_exists d (X/3^r)
  obtain ⟨J,hJ⟩ : ∃ J, ∀ j, j < J ↔ 2^(d+c)*3^j ≤ X := by
    let k := 2^(d+c)
    have hk : 0 < k := by unfold k; positivity
    refine ⟨if k ≤ X then Nat.log 3 (X/k)+1 else 0,?_⟩
    intro j
    change _ ↔ k * 3^j ≤ X
    rw [mul_comm,← Nat.le_div_iff_mul_le hk]
    split
    · rw [Nat.lt_succ_iff]
      exact Nat.le_log_iff_pow_le (by decide : 1 < 3) (Nat.div_pos (by assumption : k ≤ X) hk).ne'
    · rw [Nat.div_eq_of_lt (by omega)]
      exact iff_of_false (by omega) (Nat.pow_pos (by decide : 0 < 3)).not_ge
  have eq (j) : j < m ↔ j+r < J := by
    rw [hc.2,hJ,Nat.le_div_iff_mul_le (by positivity),pow_add 3,mul_assoc]
  have := eq m
  have := eq (J-r)
  refine ⟨d/1000,n,b,r,c,J,rfl,by omega,lo,hi,hw,rows,?_,hJ,by rwa [show J-r=m by omega]⟩
  intro i
  rw [hc.1,Nat.le_div_iff_mul_le (by positivity),pow_add 3,mul_assoc]

lemma small_exp (h : X < 2^(2*d+a)) (fit : 2^(2*d+i)*3^j ≤ X) :
    2*i+3*j < 2*a := by
  by_contra! e
  have : 2^(2*d+a) ≤ 2^(2*d+i)*3^j := by
    by_cases le : i ≤ a
    · rw [show 2*d+a = 2*d+i+(a-i) by omega,pow_add]
      exact Nat.mul_le_mul_left _ (pow23 (by omega))
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2*d+a ≤ 2*d+i)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact h.not_ge (this.trans fit)

namespace Band
variable (w : Band d X a n b r c J)
include w

lemma top : X < 2^(2*d+a) := by rw [w.scale]; exact w.hi

lemma dims : 1000 ≤ a ∧ 1000*a ≤ d ∧ d < 1000*a+1000 ∧
    r ≤ a ∧ 380*a ≤ c ∧ c ≤ n ∧ n < 418*a ∧ 369*a-1 ≤ b ∧ b ≤ J := by
  have sc := w.scale
  have ha := w.large
  have hr : r ≤ a := by
    by_contra! lt
    have := small_exp w.top ((w.rows a).mp lt)
    omega
  have hc : 380*a ≤ c := by
    have h : 3^(d+r) ≤ 2^(1620*a) := by
      have cmp : (3^(d+r))^5 ≤ ((2:ℕ)^(1620*a))^5 := by
        rw [← pow_mul, mul_comm (d+r),pow_mul 3,← pow_mul 2]
        exact (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) (d+r)).trans
          (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8*(d+r) ≤ 1620*a*5))
      exact le_of_not_gt fun gt => cmp.not_gt (Nat.pow_lt_pow_left gt (by decide : 5 ≠ 0))
    have le := (w.cols (380*a)).mpr ((Nat.mul_le_mul_left _ h).trans
      (by rw [← pow_add]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans w.lo))
    omega
  have cn : c ≤ n := by
    by_contra! h
    exact (lt_irrefl n) ((w.width.1 n).mpr ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))).trans ((w.cols n).mp h)))
  have bj : b ≤ J := by
    by_contra! h
    exact (lt_irrefl J) ((w.mid J).mpr ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left cn _))).trans ((w.width.2 J).mp h)))
  have := width_ratio w.width (by omega)
  have := width_top w.width (by omega) w.hi
  omega

lemma max_col (h : 2^i * 3^(d+l) ≤ X) : i+l < n :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((start_lt w.width h).1.trans_lt (start_lt w.width h).2)

lemma last_row (h : Last d X i j) : j < d := by
  by_contra! he
  exact (w.hi.trans_le (cutoff_small d)).not_ge ((Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    (Nat.pow_le_pow_right (by decide) he)).trans h.1)

lemma middle (h : Last d X i j) : (i < n ↔ b ≤ j) ∧ (i < c ↔ J ≤ j) := by
  have test (u : ℕ) : u ≤ i ↔ 2^(d+u)*3^j ≤ X := by
    constructor
    · exact fun e => (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega : d+u ≤ d+i))).trans h.1
    · intro e
      by_contra! lt
      exact h.2.not_ge ((Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega : d+i+1 ≤ d+u))).trans e)
  have e := (test n).trans (w.width.2 j).symm
  have f := (test c).trans (w.mid j).symm
  omega

end Band
end MasterThesis.Simplex.Third
