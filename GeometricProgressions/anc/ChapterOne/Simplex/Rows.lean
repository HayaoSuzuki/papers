module
public import ChapterOne.Simplex.Basic
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.Simplex
open Finset
variable {d X n b i j l r s : ℕ}

/-- The rightmost possible starting column in row j is i. -/
def Last (d X i j : ℕ) : Prop :=
  2^(d+i)*3^j ≤ X ∧ X < 2^(d+i+1)*3^j

def Busy (d X i : ℕ) := ∃ j, Last d X i j

lemma last_exists (h : 2^(d+i)*3^j ≤ X) : ∃ a, i ≤ a ∧ Last d X a j := by
  have le := Nat.le_div_iff_mul_le (by positivity : 0 < 3^j) |>.mpr h
  let k := Nat.log 2 (X / 3^j)
  have hk : d+i ≤ k := Nat.le_log_of_pow_le (by decide) le
  refine ⟨k-d, by omega, ?_, ?_⟩
  · rw [show d+(k-d)=k by omega, ← Nat.le_div_iff_mul_le (by positivity)]
    exact Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) le))
  · rw [show d+(k-d)=k by omega, ← Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.lt_pow_succ_log_self (by decide) _

lemma Last.sep (a : Last d X i j) (c : Last d X r l) (h : j < l) : r < i := by
  by_contra! hr
  have e : 2^(d+i+1)*3^j ≤ 2^(d+r)*3^l := calc
    _ ≤ 2^(d+i)*3^(j+1) := by rw [pow_succ,pow_succ]; ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) h)
  exact a.2.not_ge (e.trans c.1)

lemma Last.unique (a : Last d X i j) (c : Last d X i l) : j = l := by
  rcases lt_trichotomy j l with h|h|h
  · exact absurd (a.sep c h) (lt_irrefl _)
  · exact h
  · exact absurd (c.sep a h) (lt_irrefl _)

lemma Last.skip (a : Last d X i j) (c : Last d X r l) (h : j+2 ≤ l) :
    r+3 ≤ i := by
  by_contra! hr
  have e : 2^(d+i+1)*3^j ≤ 2^(d+r)*3^l := calc
    _ ≤ 2^(d+r+3)*3^j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 2^(d+r)*3^(j+2) := by rw [pow_add _ _ 3,pow_add _ j]; ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  exact a.2.not_ge (e.trans c.1)

lemma gap (d X i : ℕ) : ∃ a, i ≤ a ∧ a < i+3 ∧ ¬Busy d X a := by
  by_contra! h
  obtain ⟨x,hx⟩ := h i (by omega) (by omega)
  obtain ⟨y,hy⟩ := h (i+1) (by omega) (by omega)
  obtain ⟨z,hz⟩ := h (i+2) (by omega) (by omega)
  have earlier {u v a c : ℕ} (f : Last d X u a) (g : Last d X v c) (lt : u < v) : c < a := by
    rcases lt_trichotomy a c with l|l|l
    · have := f.sep g l; omega
    · subst c
      exact False.elim (f.2.not_ge ((Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (show d+u+1 ≤ d+v by omega))).trans g.1))
    · exact l
  have := earlier hx hy (by omega)
  have := earlier hy hz (by omega)
  have := hz.skip hx (by omega)
  omega

lemma start_lt (hw : Width d X n b) (h : 2^i*3^(d+l) ≤ X) :
    2^(i+l) ≤ 2^i*3^l ∧ 2^i*3^l < 2^n := by
  have hn : X < 2^n*3^d := lt_of_not_ge (fun he => lt_irrefl n ((hw.1 n).mpr he))
  rw [pow_add, Nat.mul_comm (3^d), ← mul_assoc] at h
  exact ⟨by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _),
    Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h hn)⟩

lemma pow23 {a c : ℕ} (h : 2*a ≤ 3*c) : 2^a ≤ 3^c := by
  have e : (2^a)^2 ≤ (3^c)^2 := calc
    _ = 2^(2*a) := by rw [← pow_mul,mul_comm a]
    _ ≤ 2^(3*c) := Nat.pow_le_pow_right (by decide) h
    _ ≤ _ := by rw [pow_mul,← pow_mul 3, mul_comm c, pow_mul 3]; exact Nat.pow_le_pow_left (by decide) _
  exact le_of_not_gt fun l => e.not_gt (Nat.pow_lt_pow_left l (by decide))

lemma vertical_start (h : 2^i*3^(d+l) ≤ X) (e : Last d X i j) : l ≤ j := by
  by_contra! hj
  have p : 2^(d+i+1)*3^j ≤ 2^i*3^(d+l) := calc
    _ = 2^i*(2^(d+1)*3^j) := by rw [show d+i+1=i+(d+1) by omega,pow_add _ i,mul_assoc]
    _ ≤ 2^i*(3^(d+1)*3^j) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    _ ≤ _ := by rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact e.2.not_ge (p.trans h)

end MasterThesis.Simplex
