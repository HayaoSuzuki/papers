module
public import ChapterOne.Third.Cover
import Mathlib.Tactic.Positivity

/-! Peel off each two-hit row. This gives a lower bound even for
integer ratios alone and is attainable for all five directions. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

open Density Propagation

lemma posZ (d : ℕ) : 0 < second d := by unfold second; positivity

def G (d x : ℕ) : ℕ :=
  if h : second d ≤ x then 2 + G d (x/3) else F d (index d) x
termination_by x
decreasing_by exact Nat.div_lt_self ((posZ d).trans_le h) (by decide)

lemma G_zero (d : ℕ) : G d 0 = 0 := by
  rw [G,dite_eq_right (posZ d).not_ge]
  by_contra! bad
  have h := (level_le_iff d (index d) 0 0).mpr (Nat.pos_of_ne_zero bad)
  rw [level,ite_eq_left (Nat.zero_le _)] at h
  exact (Nat.mul_pos (by positivity) (by positivity)).not_ge h

lemma G_rows (hr : ∀ j, j < r ↔ second d * 3^j ≤ X) :
    G d X = 2*r + F d (index d) (X/3^r) := by
  induction r generalizing X with
  | zero =>
    have h := hr 0
    simp only [pow_zero,mul_one] at h
    rw [G,dite_eq_right (by omega)]
    simp
  | succ r ih =>
    have h := (hr 0).mp (Nat.succ_pos _)
    simp only [pow_zero,mul_one] at h
    rw [G,dite_eq_left h,ih, Nat.div_div_eq_div_mul,pow_succ',Nat.mul_succ]
    · omega
    intro j
    rw [Nat.le_div_iff_mul_le (by decide),mul_assoc,← pow_succ,← hr]
    omega

lemma G_base (hd : 2 ≤ d) (x : ℕ) : F d (index d) x ≤ G d x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [G]
    split
    · rename_i h
      have := ih (x/3) (Nat.div_lt_self ((posZ d).trans_le h) (by decide))
      have := grid_growth d (index d) x
      have := grid_growth d (index d) (x/2)
      have := (grid_lower_cost hd).mono (show x/2/2 ≤ x/3 by omega)
      omega
    exact le_rfl

lemma G_lower (hd : 2 ≤ d) : Lower 6 (d+1) (G d) := by
  constructor
  · intro x y le
    induction x using Nat.strong_induction_on generalizing y with
    | ind x ih =>
      rw [G]
      split
      · rename_i h
        conv_rhs => rw [G,dite_eq_left (h.trans le)]
        exact Nat.add_le_add_left (ih (x/3) (Nat.div_lt_self ((posZ d).trans_le h) (by decide))
          (Nat.div_le_div_right le)) _
      exact ((grid_lower_cost hd).mono le).trans (G_base hd y)
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [G]
    split
    · rename_i h
      have := ih (x/3) (Nat.div_lt_self ((posZ d).trans_le h) (by decide))
      have := (PrimeSet.W_le_iff (by decide : 1 < 2) (Nat.succ_pos d) 1 x).mp
        ((second_eq hd).le.trans h)
      have split := PrimeSet.split_cost Nat.prime_three (by decide : Nat.Coprime 3 2)
        (Nat.succ_pos d) x
      rw [Nat.succ_eq_add_one] at this
      norm_num at split
      omega
    exact (grid_lower_cost hd).le x

theorem G_gaps {A : Set ℕ} (hd : 2 ≤ d) (hf : IntFree A d) (N u : ℕ) (hu : 0 < u) :
    G d (N/u) ≤ #(gaps A N u) := by
  suffices aux : ∀ x u : ℕ, 0 < u → N/u = x → G d x ≤ #(gaps A N u) from aux _ u hu rfl
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro v hv e
    rw [G]
    split
    · rename_i h
      have next := ih (x/3) (Nat.div_lt_self ((posZ d).trans_le h) (by decide))
        (v*3) (by positivity) (by rw [← e,Nat.div_div_eq_div_mul])
      have := split_gaps (A := A) (N := N) hv
      have := row_two hd hf hv (N := N) (e.symm ▸ h)
      omega
    rw [← e]
    exact baseline hd hf hv N

theorem attain (hd : 1000000 ≤ d) (hx : X < cutoff d) :
    ∃ C, #C ≤ G d X ∧ Five d X C := by
  by_cases lt : X < 4^d
  · obtain ⟨C,h,hc⟩ := big_cover (by omega) (index_spec d).1 (index_spec d).2 hx
    obtain ⟨e,f⟩ := full_of_truncated lt hc
    refine ⟨C,h.trans (G_base (by omega) _),e,f,?_⟩
    intro i j he
    rw [show (4:ℕ)^d=2^(2*d) by rw [pow_mul]; rfl] at lt
    exact absurd ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right (2*d) i)).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans he)) lt.not_ge
  obtain ⟨a,n,b,r,c,J,w⟩ := band_exists hd (by omega) hx
  have := w.dims
  obtain ⟨p⟩ := layout_exists (by omega : 1000 ≤ a) (by omega : 1000*a ≤ d) (by omega) X
  rw [G_rows w.rows]
  exact ⟨_,w.card_cover p,w.five p⟩

end MasterThesis.Simplex.Third
