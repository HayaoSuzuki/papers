module
public import ChapterTwo.FixedGraph
public import ChapterTwo.Section2_3.«2_5»
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Fixed
open SimpleGraph Finset Real Filter
open scoped Classical

/-- A block has r retained vertices, s deletions and b edges. -/
def ratio (r s b : ℕ) (q : ℝ) : ℝ :=
  ((r+s:ℝ)^(r+s) * 2^r * q^b) / ((r:ℝ)^r * (s:ℝ)^s)

lemma moment_bound (r s b m : ℕ) (hr : 0 < r) (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q) :
    (((r+s)*m).choose (r*m) : ℝ) * 2^(r*m) * q^(b*m) ≤ (ratio r s b q)^m := by
  have h : (r:ℝ)^(r*m) * (s:ℝ)^((r+s)*m-r*m) * ((r+s)*m).choose (r*m) ≤
      (r+s:ℝ)^((r+s)*m) := by
    rw [add_pow]
    exact single_le_sum (f := fun i => (r:ℝ)^i * (s:ℝ)^((r+s)*m-i) * ((r+s)*m).choose i)
      (fun _ _ => by positivity) (mem_range.mpr (by rw [add_mul]; omega))
  rw [show (r+s)*m-r*m = s*m by rw [add_mul]; omega] at h
  unfold ratio
  rw [div_pow,le_div_iff₀ (by positivity)]
  simp only [mul_pow,← pow_mul]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(r*m)*q^(b*m))]

structure Plan where
  r : ℕ
  s : ℕ
  b : ℕ
  q : ℝ
  D : ℝ
  β : ℝ
  u : ℝ
  c : ℝ
  hr : 0 < r
  hs : 0 < s
  hq : 0 ≤ q
  hd : 4 ≤ D
  ht : 0 < β
  hu : 0 < u
  decay : ratio r s b q < 1
  growth : β * log D < 1
  fit : u * (((r:ℝ)+s+b)/221 + b/β) ≤ 1
  gain : c < s*u
  finiteSize : ∀ m : ℕ, 1000 ≤ m →
    b*m ≤ ((r+s)*m).choose 2 ∧
    (((r+s)*m).choose 2 : ℝ) - (((r*m:ℝ))^2/4 - r*m/2) ≤
      q * ((r+s)*m).choose 2 ∧
    (b:ℝ)*m*((r+s:ℝ)*m) ≤ D * ((r+s)*m).choose 2

namespace Plan

variable (P : Plan)

lemma eventually_small : ∀ᶠ m : ℕ in atTop, 1000 ≤ m ∧
    ((((P.r+P.s)*m).choose (P.r*m) : ℝ) * 2^(P.r*m) * P.q^(P.b*m) ≤ 1/2) := by
  have hn : 0 ≤ ratio P.r P.s P.b P.q := by
    have := P.hq
    unfold ratio
    positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hn P.decay
  filter_upwards [eventually_ge_atTop 1000,ht.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm he
  exact ⟨hm,(moment_bound _ _ _ _ P.hr P.hs P.hq).trans he⟩

lemma order (ε L n m k d : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hk : 0 < k) (h₁ : m*ε ≤ P.u*L) (h₂ : P.β*L ≤ k)
    (h₃ : (d-1)*k ≤ ε*n) (h₄ : 221*m ≤ P.u*n) :
    (P.r+P.s:ℝ)*m + P.b*m*d ≤ n := by
  have ht := P.ht
  have hu := P.hu
  have h : m*(d-1) ≤ P.u*n/P.β := by
    apply (le_div_iff₀ ht).mpr
    apply le_of_mul_le_mul_right _ hk
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hm) ht.le,
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hn ht.le),
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hu.le hn)]
  have hf := mul_le_mul_of_nonneg_right P.fit hn
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P.b : (0:ℝ) ≤ P.b)
  have hs := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (P.r+P.s:ℝ)+P.b)
  field_simp at hf hh
  apply le_of_mul_le_mul_right _ ht
  linarith only [hf,hh,mul_le_mul_of_nonneg_right hs ht.le]

lemma losses (ε κ L : ℝ) (k m : ℕ) (hp : 0 < ε) (hκ : 0 < κ)
    (hl : 0 < L) (hL : L = log (κ/ε))
    (hsmall : P.s*ε + P.D*κ ≤ (P.s*P.u-P.c)*L)
    (hu : (k:ℝ) ≤ P.β*L + 1) (hm : P.u*(L/ε) ≤ m + (1:ℝ)) :
    P.c*(L/ε) ≤ P.s*(m:ℝ) - P.D^k := by
  have hd : 1 < P.D := by linarith [P.hd]
  have hd' : 0 < P.D := by linarith
  have hpow : P.D^k ≤ P.D*(κ/ε) := by
    calc
      _ = exp (↑k * log P.D) := by rw [exp_nat_mul,exp_log hd']
      _ ≤ exp (L + log P.D) := by
        apply exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_right hu (log_pos hd).le,
          mul_lt_mul_of_pos_right P.growth hl]
      _ = P.D*(κ/ε) := by rw [exp_add,hL,exp_log (by positivity),exp_log hd']; ring
  have h : (P.s:ℝ) + P.D*(κ/ε) ≤ (P.s*P.u-P.c)*(L/ε) := by
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg P.s : (0:ℝ) ≤ P.s)]

end Plan
end MasterThesis.LowerBound.Fixed
