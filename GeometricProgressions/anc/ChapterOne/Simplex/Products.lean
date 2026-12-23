module
public import ChapterOne.Smooth.RowWindow
import Mathlib.Tactic.NormNum

/-! Extrude a certified face at a new prime. The number of copies
multiplies the omission count, while the cutoff scales by a prime power. -/
@[expose] public section
namespace MasterThesis.Simplex.PrimeSet
variable {k p M X r : ℕ}

theorem product_cost (hp : p.Prime) (hc : p.Coprime M) (hk : 0 < k)
    (base : r ≤ tau M k X) (j : ℕ) :
    (j+1)*r ≤ tau (p*M) k (p^j*X) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul,zero_add,one_mul]
    exact base.trans ((Nat.le_add_left _ _).trans (split_cost hp hc hk X))
  | succ j ih =>
    have h := split_cost hp hc hk (p^(j+1)*X)
    rw [pow_succ',mul_assoc,Nat.mul_div_cancel_left _ hp.pos] at h
    rw [Nat.succ_mul, pow_succ',mul_assoc]
    exact (Nat.add_le_add ih (base.trans (tau_mono _ hk
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos j))
        (Nat.le_mul_of_pos_left _ hp.pos))))).trans h

theorem box_eight : 720 ≤ tau 210 8 (210^7) := by
  have h : 2 ≤ tau 2 8 (2^14) := by
    apply (W_le_iff (by decide : 1 < 2) (by decide : 0 < 8) 1 _).mp
    exact (Strips.second_eq (d := 7) (by decide)).le
  have a := product_cost Nat.prime_three (by decide : Nat.Coprime 3 2) (by decide) h 9
  have b := product_cost (by decide : Nat.Prime 5) (by decide) (by decide) a 5
  have c := product_cost (by decide : Nat.Prime 7) (by decide) (by decide) b 5
  exact c.trans (tau_mono _ (by decide) (by decide))

end MasterThesis.Simplex.PrimeSet
