module
public import ChapterOne.Simplex.Chains.Schedule
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-! Sharp isolation cutoffs. For smooth multipliers it suffices to enumerate
the divisors of M^(d-1), even if the input exponent is unbounded. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains
open Across

variable {M d v h B : ℕ} {V : Labels}

theorem candidate (hm : 0 < M) (hv : 0 < v) (hs : ∃ e : ℕ, v ∣ M^e)
    (hq : Quiet d v h) (lt : v < h) : v ∣ M^(d-1) := by
  obtain ⟨e,he⟩ := hs
  refine (Nat.factorization_le_iff_dvd hv.ne' (pow_pos hm _).ne').mp ?_
  intro p
  have le := (Nat.factorization_le_iff_dvd hv.ne' (pow_pos hm e).ne').mpr he p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at le ⊢
  by_cases hp : p.Prime
  · by_cases pos : 0 < M.factorization p
    · suffices v.factorization p < d from
        (show v.factorization p ≤ d-1 by omega).trans (Nat.le_mul_of_pos_right _ pos)
      by_contra! bad
      obtain ⟨a,ea⟩ := (hp.pow_dvd_iff_le_factorization hv.ne').mpr bad
      have pa : 0 < a := Nat.pos_of_ne_zero (by intro z; simp [z] at ea; omega)
      have q := hq a 1 p d pa (by decide) hp.one_lt le_rfl
        (by simp [ea,mul_comm])
      rw [mul_comm,← ea] at q
      omega
    · simp [show M.factorization p = 0 by omega] at le
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- An actual occurrence at the cutoff gives the opposite inequality to Quiet. -/
def hit (d v h B : ℕ) : Bool :=
  (List.range (B+1)).any fun r => (List.range r).any fun q =>
    decide (0 < q) && (List.range (d+1)).any fun i =>
      let t := q^(d-i)*r^i
      (v % t == 0) && (v/t*r^d == h)

theorem sharp (hv : 0 < v) (hh : hit d v h B = true) {x : ℕ} (hx : Quiet d v x) : x ≤ h := by
  simp only [hit,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at hh
  obtain ⟨r,_,q,qr,hq,i,hi,dv,eq⟩ := hh
  have he := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero dv)
  have hp : 0 < v/(q^(d-i)*r^i) := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at he; omega)
  exact (hx _ q r i hp hq qr (by omega) he).trans_eq eq

/-- No positive-gain multiplier or better cutoff can be added to this list. -/
def Complete (M d : ℕ) (V : Labels) :=
  ∀ v h, 0 < v → (∃ e : ℕ, v ∣ M^e) → Quiet d v h → v < h →
    ∃ l ∈ V, l.1 = v ∧ h ≤ l.2

theorem complete_of_tests (hm : 0 < M)
    (hc : ∀ i : Fin (M^(d-1)+1), 0 < i.val → i.val ∣ M^(d-1) → ∃ l ∈ V, l.1 = i.val)
    (hh : ∀ l ∈ V, hit d l.1 l.2 B = true) : Complete M d V := by
  intro v h hv hs hq lt
  have dv := candidate hm hv hs hq lt
  obtain ⟨l,hl,eq⟩ := hc ⟨v,Nat.lt_succ_of_le (Nat.le_of_dvd (pow_pos hm _) dv)⟩ hv dv
  change l.1 = v at eq
  subst v
  exact ⟨l,hl,rfl,sharp hv (hh l hl) hq⟩

end MasterThesis.Simplex.Chains
