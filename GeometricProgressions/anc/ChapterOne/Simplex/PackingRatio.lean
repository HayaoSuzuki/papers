module

public import ChapterOne.Simplex.PackingTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace MasterThesis.Simplex

/-- Write an increasing integral progression with real ratio c in terms of
the reduced ratio r/q. In particular the first term is divisible by q^d. -/
theorem ratio_form {d : ℕ} (hd : 1 ≤ d) {u : ℕ → ℕ} {c : ℝ}
    (hc : 1 < c) (hu : 0 < u 0)
    (step : ∀ i, i+1 < d+1 → (u (i+1) : ℝ) = c * u i) :
    ∃ a q r : ℕ, 0 < a ∧ 0 < q ∧ q < r ∧ q.Coprime r ∧
      ∀ i ≤ d, u i = a * (q^(d-i) * r^i) := by
  obtain ⟨g,q,r,hg,hcop,hq,hr⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (u 1) hu)
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun e => by simp [e] at hq; omega
  have first := step 0 (by omega)
  change (u 1 : ℝ) = c * u 0 at first
  rw [hq,hr] at first
  push_cast at first
  rw [← mul_assoc] at first
  have ratio : (r : ℝ) = c * q :=
    mul_right_cancel₀ (by positivity : (g : ℝ) ≠ 0) first
  have hqr : q < r := by
    have h : (q : ℝ) < r := by
      rw [ratio]
      simpa using mul_lt_mul_of_pos_right hc (by positivity : (0 : ℝ) < q)
    exact_mod_cast h
  have recu (i : ℕ) (hi : i+1 ≤ d) : q * u (i+1) = r * u i := by
    have h : (q : ℝ) * u (i+1) = (r : ℝ) * u i := by
      rw [step i (by omega), ratio]
      ring
    exact_mod_cast h
  have pow_eq (i : ℕ) (hi : i ≤ d) : q^i * u i = u 0 * r^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, recu i hi,
        Nat.mul_comm r (u i), ← Nat.mul_assoc, ih (by omega), Nat.mul_assoc]
  have hdvd : q^d ∣ u 0 := by
    apply ((hcop.pow_left d).pow_right d).dvd_of_dvd_mul_right
    exact ⟨u d, (pow_eq d le_rfl).symm⟩
  obtain ⟨a,ha⟩ := hdvd
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at ha; omega
  refine ⟨a,q,r,ha0,hq0,hqr,hcop,fun i hi => ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq0 : 0 < q^i)
  rw [pow_eq i hi, ha, show q^d = q^i * q^(d-i) from
    (Nat.pow_add q i (d-i) ▸ by rw [Nat.add_sub_of_le hi])]
  ring

theorem free_of_ratio {d : ℕ} (hd : 2 ≤ d) {A : Set ℕ}
    (h : ∀ a q r : ℕ, 0 < a → 0 < q → q < r → ∃ t ≤ d, a * (q^(d-t) * r^t) ∉ A) :
    GPFree A (d+1) := by
  intro u c hc hu hs
  obtain ⟨a,q,r,ha,hq,hr,_,he⟩ := ratio_form (by omega : 1 ≤ d) hc hu hs
  obtain ⟨t,ht,hm⟩ := h a q r ha hq hr
  exact ⟨t, Nat.lt_succ_of_le ht, by rwa [he t ht]⟩

theorem exists_B (d : ℕ) : ∃ B : ℕ, 2^d * 3^B ≤ 3^d ∧ 3^d < 2^d * 3^(B+1) := by
  have h : 0 < 2^d := Nat.pow_pos (by decide)
  have hpos : 0 < 3^d / 2^d :=
    Nat.div_pos (Nat.pow_le_pow_left (by decide) _) h
  refine ⟨Nat.log 3 (3^d / 2^d), ?_, ?_⟩
  · rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le h]
    exact Nat.pow_log_le_self _ hpos.ne'
  · rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul h]
    exact Nat.lt_pow_succ_log_self (by decide) _

theorem B_floor {d B : ℕ} (lo : 2^d * 3^B ≤ 3^d) (hi : 3^d < 2^d * 3^(B+1)) :
    B = ⌊(d : ℝ) * Real.log (3/2) / Real.log 3⌋₊ := by
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have h32 := Real.log_pos (by norm_num : (1 : ℝ) < 3/2)
  have hlo := Real.log_le_log (by positivity)
    (show (2 : ℝ)^d * 3^B ≤ 3^d by exact_mod_cast lo)
  have hhi := Real.log_lt_log (by positivity)
    (show (3 : ℝ)^d < 2^d * 3^(B+1) by exact_mod_cast hi)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlo hhi
  push_cast at hhi
  symm
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ h3, div_lt_iff₀ h3,
    Real.log_div (by norm_num) (by norm_num)]
  constructor <;> linarith

end MasterThesis.Simplex
