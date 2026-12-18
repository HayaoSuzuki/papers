module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound
open Real Finset

-- Take N = 3m and p = 12/N. The term of index m in (1+2)^(3m)
-- bounds the number of independent-set candidates more tightly than (3e)^m.
theorem chooseThird (m : ℕ) : ((3*m).choose m : ℝ) ≤ (27/4 : ℝ)^m := by
  have h : (1:ℝ)^m * 2^(3*m-m) * (3*m).choose m ≤ (1+2:ℝ)^(3*m) := by
    rw [add_pow]
    exact single_le_sum (f := fun i => (1:ℝ)^i * 2^(3*m-i) * (3*m).choose i)
      (fun _ _ => by positivity) (mem_range.mpr (by omega))
  rw [one_pow,one_mul,show 3*m-m=2*m by omega,pow_mul,pow_mul] at h
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  norm_num at h ⊢
  exact h

def expected (m : ℕ) : ℝ :=
  ((3*m).choose m : ℝ) * (1 - 4/(m:ℝ))^(m.choose 2)

/-- First moment for independent m-sets in G(3m,4/m). -/
theorem firstMoment (m : ℕ) (hm : 4 ≤ m) :
    expected m ≤ exp 2 * ((27/4 : ℝ) / exp 2)^m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnn : 0 ≤ 1 - 4/(m:ℝ) :=
    sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hm))
  have hpow := pow_le_pow_left₀ hnn (show 1 - 4/(m:ℝ) ≤ exp (-(4/m)) by
    linarith [add_one_le_exp (-(4/(m:ℝ)))]) (m.choose 2)
  have hchoose : 2 * (m.choose 2 : ℝ) = (m:ℝ)*(m-1) := by
    have hc : 2 * m.choose 2 = m*(m-1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
    have hh := congrArg (fun k : ℕ => (k:ℝ)) hc
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at hh
    exact hh
  rw [← exp_nat_mul, show (m.choose 2 : ℝ) * -(4 / (m:ℝ)) = 2 - (m:ℝ)*2 by
    field_simp; nlinarith, exp_sub, exp_nat_mul] at hpow
  exact (mul_le_mul (chooseThird m) hpow (pow_nonneg hnn _) (by positivity)).trans_eq
    (by rw [div_pow (27/4 : ℝ) (exp 2) m]; ring)

open Filter Topology in
theorem firstMoment_limit : Tendsto expected atTop (𝓝 0) := by
  have h : (27/4 : ℝ) < exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one (exp_pos _)).mpr h)).const_mul (exp 2)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with m hm
    have hh : 0 ≤ 1 - 4/(m:ℝ) :=
      sub_nonneg.mpr ((div_le_one (by positivity : 0 < (m:ℝ))).mpr (by exact_mod_cast hm))
    unfold expected
    positivity
  · filter_upwards [eventually_ge_atTop 4] with m hm using firstMoment m hm

/-- For a finite distribution, the three bounds hold simultaneously.
The cost is the sum of the three counts divided by their thresholds. -/
theorem good_sample {Ω : Type*} [Fintype Ω] (w A D C : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hn : ∀ x, 0 ≤ A x ∧ 0 ≤ D x ∧ 0 ≤ C x)
    (hA : ∑ x, w x * A x ≤ 1/1000)
    (hD : ∑ x, w x * D x ≤ 360/361)
    (hC : ∑ x, w x * C x ≤ 1/1100) :
    ∃ x, A x < 1 ∧ D x ≤ 1 ∧ C x ≤ 1 := by
  by_contra! h
  have hsum : ∑ x, w x ≤ ∑ x, (w x * A x + w x * D x + w x * C x) := by
    refine sum_le_sum fun x _ => ?_
    obtain ⟨ha, hd, hc⟩ := hn x
    rw [← mul_add, ← mul_add]
    apply le_mul_of_one_le_right (hw x)
    by_cases h₁ : A x < 1
    · by_cases h₂ : D x ≤ 1
      · linarith [h x h₁ h₂]
      · linarith
    · linarith
  rw [sum_add_distrib, sum_add_distrib] at hsum
  linarith

end MasterThesis.LowerBound
