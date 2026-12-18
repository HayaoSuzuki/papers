module
public import ChapterTwo.Section2_2.«2_6»
public import ChapterTwo.Section2_3.FirstMoment
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound
open Real Finset

def degree (γ : ℝ) := 2 / γ * (1 + log (1 / γ))
def coefficient (γ : ℝ) := 2 * (1 - 2*γ) / (degree γ * log (degree γ))

-- Compare logarithms using exact rational powers and log t ≤ t-1.
private lemma lowerLog (x b r : ℝ) (n : ℕ) (hx : 0 < x) (hb : 0 < b)
    (hr : 0 < r) (h : b ≤ x * r^n) :
    log b - n*(r-1) ≤ log x := by
  have l := log_le_log hb h
  rw [log_mul hx.ne' (by positivity), log_pow] at l
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- The printed lower coefficient rounds up at the specified parameter. -/
theorem coefficient_at_thesis_point : coefficient 0.33695 < 0.020909 := by
  have a := lowerLog (1 / 0.33695) 3 1.00067471 16 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at a
  have b : 12.3924 < degree 0.33695 := by
    unfold degree
    linarith [log_three_gt_d9]
  have c := lowerLog 12.3924 12 0.99949737 64 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at c
  have h12 : log 12 = log 3 + 2 * log 2 := by
    rw [show (12:ℝ) = 3*(2*2) by norm_num,log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    ring
  have d : 2.51707 < log (degree 0.33695) := by
    linarith [log_lt_log (by norm_num) b, log_three_gt_d9, log_two_gt_d9]
  have h := mul_lt_mul_of_pos_right b (by norm_num : (0:ℝ) < 2.51707)
  have h' := mul_lt_mul_of_pos_left d (by linarith : 0 < degree 0.33695)
  exact (div_lt_iff₀ (by linarith : 0 < degree 0.33695 * log (degree 0.33695))).mpr
    (by linarith)

/-- The cost of rounding m down and destroying all short cycles. -/
theorem after_cycle_deletions (ε κ L : ℝ) (k m : ℕ)
    (hp : 0 < ε) (hk : 0 < κ) (hl : 0 < L) (hL : L = log (κ/ε))
    (hsmall : ε + 1200*κ ≤ 0.0001*L)
    (hu : (k:ℝ) ≤ 0.4*L + 1) (hm : 0.0221*(L/ε) ≤ m + (1:ℝ)) :
    0.022*(L/ε) ≤ (m:ℝ) - 100*12^k := by
  have hlog : 0.4 * log 12 < 1 := by
    rw [show (12:ℝ) = 3*(2*2) by norm_num,log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith [log_three_lt_d9, log_two_lt_d9]
  have hpow : (12:ℝ)^k ≤ 12*(κ/ε) := by
    calc
      _ = exp (↑k * log 12) := by rw [exp_nat_mul, exp_log (by norm_num)]
      _ ≤ exp (L + log 12) := by
        apply exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_right hu (log_pos (by norm_num : (1:ℝ) < 12)).le,
          mul_lt_mul_of_pos_right hlog hl]
      _ = 12*(κ/ε) := by rw [exp_add,hL,exp_log (by positivity),exp_log (by norm_num)]; ring
  have h : 1 + 1200*(κ/ε) ≤ 0.0001*(L/ε) := by
    field_simp
    linarith
  linarith

/-- Subdivision fits into n vertices, including the possible extra
edge needed to make the path length odd. -/
theorem subdivision_order (ε L n m k s : ℝ) (hn : 0 < n) (hm : 0 ≤ m)
    (hk : 0 < k) (h₁ : ε*m ≤ 0.0221*L) (h₂ : 0.4*L ≤ k)
    (h₃ : (s-2)*k ≤ ε*n) (h₄ : 10000*m ≤ n) :
    3*m + 18.05*m*(s-1) ≤ 0.9993675*n ∧ 0.9993675*n < n := by
  have h : m*(s-2) ≤ 0.05525*n := by
    apply le_of_mul_le_mul_right _ hk
    linarith [mul_le_mul_of_nonneg_left h₃ hm, mul_le_mul_of_nonneg_right h₁ hn.le,
      mul_le_mul_of_nonneg_left h₂ hn.le]
  constructor <;> linarith

open SimpleGraph
variable {V W : Type*} {G : SimpleGraph W}

private lemma pathParity (S : Finset W) (c : W → Fin 2)
    (hc : ∀ a b, G.Adj a b → a ∉ S → b ∉ S → c a ≠ c b)
    {u v : W} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∉ S) :
    (c u = c v ↔ p.length % 2 = 0) := by
  induction p with
  | nil => simp
  | @cons a b d e q ih =>
    have ht : ∀ x ∈ q.support, x ∉ S := fun x hx => hp x (by simp [hx])
    have h := hc a b e (hp a (by simp)) (ht b (by simp))
    have hh := ih ht
    rw [Walk.length_cons]
    omega

/-- Map internal vertices to one of the two original endpoints.
A deletion set in the subdivision pulls back with no increase in size. -/
theorem odd_subdivision (H : SimpleGraph V) (ι : V → W) (r : W → V)
    (paths : ∀ a b, H.Adj a b → ∃ p : G.Walk (ι a) (ι b),
      Odd p.length ∧ ∀ x ∈ p.support, r x = a ∨ r x = b)
    (S : Finset W) (c : W → Fin 2)
    (hc : ∀ a b, G.Adj a b → a ∉ S → b ∉ S → c a ≠ c b) :
    ∃ T : Finset V, #T ≤ #S ∧ ∀ a b, H.Adj a b → a ∉ T → b ∉ T → c (ι a) ≠ c (ι b) := by
  classical
  refine ⟨S.image r, card_image_le, ?_⟩
  intro a b e ha hb he
  obtain ⟨p, ho, hr⟩ := paths a b e
  have hp : ∀ x ∈ p.support, x ∉ S := by
    intro x hx hs
    rcases hr x hx with h | h
    · exact ha (mem_image.mpr ⟨x,hs,h⟩)
    · exact hb (mem_image.mpr ⟨x,hs,h⟩)
  have := (pathParity S c hc p hp).mp he
  rw [Nat.odd_iff] at ho
  omega

end MasterThesis.LowerBound
