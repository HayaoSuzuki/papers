module
public import ChapterOne.Smooth.Bonus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.SmoothProof
open Finset Filter Topology

def loss (l : List ℕ) := (l.map fun t : ℕ => Density.weight 210 / (t : ℝ)).sum

def price (z : Label) :=
  Density.mass (modulus z.1) 1 (lower z.1 z.2) (upper z.1 z.2)

lemma total_limit (l : List ℕ) (hl : ∀ t ∈ l, 0 < t) :
    Tendsto (fun n : ℕ => (total n l : ℝ) / n) atTop (𝓝 (loss l)) := by
  induction l with
  | nil => simp [total, loss]
  | cons t l ih =>
    have h := (Density.initialLimit 210 t (by decide) (hl t (by simp))).add
      (ih fun x hx => hl x (by simp [hx]))
    simpa only [total, loss, List.map_cons, List.sum_cons, Nat.cast_add, add_div] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem positive_steps : ∀ t ∈ seven, 0 < t := by
  have h : seven.all (fun t => decide (0 < t)) = true := by decide +kernel
  simpa using List.all_eq_true.mp h

theorem density_bound {A : Set ℕ} (hf : GPFree A 3) :
    Density.upperDensity A ≤ 1 - (loss seven + ∑ z ∈ labels, price z) := by
  have hx := total_limit seven positive_steps
  have hy : Tendsto (fun n : ℕ => ∑ z ∈ labels, (#(starts n z) : ℝ) / n)
      atTop (𝓝 (∑ z ∈ labels, price z)) := by
    apply tendsto_finsetSum
    intro z hz
    have h₁ := (intervalFacts z.1 z.2).1
    have h₂ := (mem_filter.mp hz).2
    have hm := (pairFacts z.1).2.2.2.2.2.2.2
    simpa only [starts, price, pow_one] using
      Density.massLimit (modulus z.1) 1 _ _ hm h₁ h₂.le
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hx.add hy)
  rw [← h.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) h.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  rw [le_sub_iff_add_le, ← add_div, ← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast finite hf n positive_steps

def scale : ℕ := 10^14

lemma scale_pos : (0 : ℝ) < scale := by norm_num [scale]

def units (l : List ℕ) := (l.map fun t => scale / t).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem units_seven : units seven = 99451299586354 := by decide +kernel

lemma phi210 : Nat.totient 210 = 48 := by
  rw [show 210 = 70*3 by decide, Nat.totient_mul (by decide : Nat.Coprime 70 3)]
  decide

lemma rounded_loss (l : List ℕ) (hl : ∀ t ∈ l, 0 < t) :
    (units l : ℝ) / scale * (8/35) ≤ loss l := by
  induction l with
  | nil => simp [loss, units]
  | cons t l ih =>
    have ht := hl t (by simp)
    have hs := scale_pos
    have h : (↑(scale / t) : ℝ) * t ≤ scale := by
      exact_mod_cast Nat.div_mul_le_self scale t
    have hw : Density.weight 210 = 8/35 := by norm_num [Density.weight, phi210]
    rw [show units (t::l) = scale / t + units l by simp [units],
      show loss (t::l) = Density.weight 210 / t + loss l by simp [loss],
      Nat.cast_add, add_div, add_mul, hw]
    apply add_le_add _ (ih (fun x hx => hl x (by simp [hx])))
    field_simp
    nlinarith

def phi (i : PairId) : ℕ := [480,92160,36495360,30656102400,44144787456000].get i

lemma phi_eq (i : PairId) : (modulus i).totient = phi i := by
  have h₀ : Nat.totient 2310 = 480 := by
    rw [show 2310 = 210*11 by decide, Nat.totient_mul (by decide : Nat.Coprime 210 11),
      phi210, Nat.totient_prime (by decide : Nat.Prime 11)]
  have h₁ : Nat.totient 510510 = 92160 := by
    rw [show 510510 = 2310*13*17 by decide,
      Nat.totient_mul (by decide : Nat.Coprime (2310*13) 17),
      Nat.totient_mul (by decide : Nat.Coprime 2310 13), h₀,
      Nat.totient_prime (by decide : Nat.Prime 13), Nat.totient_prime (by decide : Nat.Prime 17)]
  have h₂ : Nat.totient 223092870 = 36495360 := by
    rw [show 223092870 = 510510*19*23 by decide,
      Nat.totient_mul (by decide : Nat.Coprime (510510*19) 23),
      Nat.totient_mul (by decide : Nat.Coprime 510510 19), h₁,
      Nat.totient_prime (by decide : Nat.Prime 19), Nat.totient_prime (by decide : Nat.Prime 23)]
  have h₃ : Nat.totient 200560490130 = 30656102400 := by
    rw [show 200560490130 = 223092870*29*31 by decide,
      Nat.totient_mul (by decide : Nat.Coprime (223092870*29) 31),
      Nat.totient_mul (by decide : Nat.Coprime 223092870 29), h₂,
      Nat.totient_prime (by decide : Nat.Prime 29), Nat.totient_prime (by decide : Nat.Prime 31)]
  have h₄ : Nat.totient 304250263527210 = 44144787456000 := by
    rw [show 304250263527210 = 200560490130*37*41 by decide,
      Nat.totient_mul (by decide : Nat.Coprime (200560490130*37) 41),
      Nat.totient_mul (by decide : Nat.Coprime 200560490130 37), h₃,
      Nat.totient_prime (by decide : Nat.Prime 37), Nat.totient_prime (by decide : Nat.Prime 41)]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

def tick (z : Label) : ℕ :=
  let l := lower z.1 z.2
  let u := upper z.1 z.2
  phi z.1 * (u-l) * scale / (modulus z.1 * l * u)

set_option maxHeartbeats 2000000 in
theorem ticks : (∑ z ∈ labels, tick z) = 280009363170 := by decide +kernel

lemma tick_le (z : Label) (hz : z ∈ labels) : (tick z : ℝ) / scale ≤ price z := by
  obtain ⟨hl,hu⟩ := intervalFacts z.1 z.2
  have hlu := (mem_filter.mp hz).2
  have hm := (pairFacts z.1).2.2.2.2.2.2.2
  have hs := scale_pos
  have h : (tick z : ℝ) * (modulus z.1 * (lower z.1 z.2 : ℝ) * upper z.1 z.2) ≤
      (phi z.1 : ℝ) * (↑(upper z.1 z.2) - ↑(lower z.1 z.2)) * scale := by
    rw [← Nat.cast_sub hlu.le]
    exact_mod_cast Nat.div_mul_le_self (phi z.1 * (upper z.1 z.2 - lower z.1 z.2) * scale)
      (modulus z.1 * lower z.1 z.2 * upper z.1 z.2)
  rw [price, Density.mass, Density.weight, phi_eq, pow_one, pow_one]
  field_simp
  linarith

theorem certified_bound {A : Set ℕ} (hf : GPFree A 3) :
    Density.upperDensity A ≤ 1 - (99451299586354 / 10^14 * (8/35) + 280009363170 / 10^14) := by
  have hb := rounded_loss seven positive_steps
  have he := Finset.sum_le_sum (s := labels) tick_le
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ticks] at he
  rw [← div_eq_mul_inv] at he
  rw [units_seven] at hb
  apply (density_bound hf).trans
  apply sub_le_sub_left
  simpa only [scale, Nat.cast_pow, Nat.cast_ofNat] using add_le_add hb he

theorem triples {A : Set ℕ} (hf : GPFree A 3) :
    Density.upperDensity A < 0.769882651 := by
  apply (certified_bound hf).trans_lt
  norm_num

end MasterThesis.SmoothProof
