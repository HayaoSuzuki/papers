module

public import ChapterOne.Section1_3.«1_4».Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
A finite certificate gives a lower bound on the number of omissions among
the divisors of 6^12 up to t. The checker branches on one vertex or charges
one omission to a progression. Charged progressions may intersect only at
vertices already known to be present.
-/
@[expose] public section
namespace MasterThesis.Simplex.Numeric
open Finset

def eligible (t x : ℕ) : Bool :=
  decide (0 < x) && decide (x ≤ t) && (6^12 % x == 0)

noncomputable def missed (B : Set ℕ) (t used : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 t).filter fun x => x ∣ 6^12 ∧ x ∉ B ∧ used.testBit x = false

def Bound (k t m : ℕ) := ∀ B, GPFree B k → m ≤ #(missed B t 0)

def term (k x p q i : ℕ) := x * p^i * q^(k-1-i)

def mark (k x p q : ℕ) :=
  (List.range k).foldr (fun i mask => 2^(term k x p q i) ||| mask) 0

def canCharge (k t yes used x p q : ℕ) : Bool :=
  decide (0 < q) && decide (q < p) && decide (0 < x) &&
  (List.range k).all (fun i =>
    let v := term k x p q i
    eligible t v && (!used.testBit v || yes.testBit v))

/-- Each instruction is a 32-bit word. Its low 12 bits give the base or
the branching vertex. A nonzero 6-bit denominator encodes a progression.
For branches the remaining high bits give the size of the left subtree. -/
def verify (k t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, m, _ => m == 0
  | fuel+1, yes, used, m, code =>
    if m == 0 then true else
    let x := code % 4096
    let q := (code >>> 12) % 64
    let p := (code >>> 18) % 16384
    let tail := code >>> 32
    if q == 0 then
      eligible t x && !used.testBit x &&
      verify k t fuel (yes ||| 2^x) used m tail &&
      verify k t fuel yes (used ||| 2^x) (m-1) (tail >>> (32*p))
    else
      canCharge k t yes used x p q &&
      verify k t fuel yes (used ||| mark k x p q) (m-1) tail

variable {B : Set ℕ} {k t m yes used x p q : ℕ}

lemma mem_missed : x ∈ missed B t used ↔
    eligible t x = true ∧ x ∉ B ∧ used.testBit x = false := by
  classical
  simp only [missed, mem_filter, mem_Ioc, eligible, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Nat.dvd_iff_mod_eq_zero, and_assoc]

lemma charge {mask : ℕ} (hx : x ∈ missed B t used) (hm : mask.testBit x = true) :
    #(missed B t (used ||| mask)) < #(missed B t used) := by
  apply card_lt_card
  constructor
  · intro y hy
    simp only [mem_missed, Nat.testBit_or, Bool.or_eq_false_iff] at hy
    exact mem_missed.mpr ⟨hy.1,hy.2.1,hy.2.2.1⟩
  · intro h
    have he := (mem_missed.mp (h hx)).2.2
    simp [Nat.testBit_or, hm] at he

lemma marked {i : ℕ} (hi : i < k) : (mark k x p q).testBit (term k x p q i) = true := by
  suffices ∀ l : List ℕ, i ∈ l →
      (l.foldr (fun j mask => 2^(term k x p q j) ||| mask) 0 : ℕ).testBit
        (term k x p q i) = true from this _ (List.mem_range.mpr hi)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro h
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · left; simp
    · exact Or.inr (ih h)

def Agrees (B : Set ℕ) (yes : ℕ) := ∀ i, yes.testBit i = true → i ∈ B

lemma charge_progression (hf : GPFree B k) (ha : Agrees B yes)
    (ok : canCharge k t yes used x p q = true) :
    #(missed B t (used ||| mark k x p q)) < #(missed B t used) := by
  simp only [canCharge, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨hq,hpq⟩,hx⟩,ok⟩ := ok
  obtain ⟨i,hi,miss⟩ := hf (term k x p q) ((p:ℝ)/q)
    ((one_lt_div (by positivity)).mpr (by exact_mod_cast hpq))
    (by unfold term; positivity) (by
      intro j hj
      have he : term k x p q (j+1) * q = p * term k x p q j := by
        unfold term
        rw [Nat.mul_assoc, ← Nat.pow_succ, show (k-1-(j+1)).succ = k-1-j by omega, pow_succ]
        ac_rfl
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      exact_mod_cast he)
  exact charge (mem_missed.mpr ⟨(ok i hi).1,miss,
    (ok i hi).2.resolve_right (fun h => miss (ha _ h))⟩) (marked hi)

lemma verify_sound (hf : GPFree B k) {fuel code : ℕ} (ha : Agrees B yes)
    (h : verify k t fuel yes used m code = true) : m ≤ #(missed B t used) := by
  induction fuel generalizing yes used m code with
  | zero =>
    simp only [verify, beq_iff_eq] at h
    omega
  | succ fuel ih =>
    rw [verify] at h
    split at h
    · rename_i h0; rw [beq_iff_eq.mp h0]; omega
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hx,hu⟩,hl⟩,hr⟩ := h
      by_cases hB : code % 4096 ∈ B
      · apply ih _ hl
        intro i hi
        simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
        rcases hi with hi|rfl
        · exact ha i hi
        · exact hB
      · exact le_trans (Nat.le_succ_of_pred_le (ih ha hr)) (charge
          (mem_missed.mpr ⟨hx,hB,hu⟩) (by simp))
    · simp only [Bool.and_eq_true] at h
      obtain ⟨hc,hr⟩ := h
      exact le_trans (Nat.le_succ_of_pred_le (ih ha hr)) (charge_progression hf ha hc)

theorem checked {fuel code : ℕ} (h : verify k t fuel 0 0 m code = true) : Bound k t m := by
  intro B hf
  exact verify_sound hf (by simp [Agrees]) h

end MasterThesis.Simplex.Numeric
