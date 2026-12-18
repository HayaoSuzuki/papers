module
public import ChapterOne.Section1_3.«1_4».Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Density
open Finset Filter Topology

lemma dyadicSum (d : ℕ) : HasSum (dyadic d) (1 / ((2:ℝ)^(d+1)-1)) := by
  let r := (2:ℝ)^(d+1)
  have hr : 1 < r := one_lt_pow₀ (by norm_num) (by omega)
  have hp : 0 < r := by linarith
  have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ r⁻¹)
    (inv_lt_one_of_one_lt₀ hr)).mul_left (r⁻¹)
  have eq : dyadic d = fun l => r⁻¹ * (r⁻¹)^l := by
    funext l
    unfold dyadic weight r
    rw [Nat.totient_two, Nat.mul_comm l, pow_add, pow_mul]
    push_cast
    rw [inv_pow, pow_succ]
    field_simp
  rw [eq, show (1:ℝ) / (2^(d+1)-1) = r⁻¹ * (1 - r⁻¹)⁻¹ by
    change 1 / (r-1) = _
    rw [← one_div, ← div_eq_mul_inv, one_sub_div hp.ne']
    field_simp]
  exact h

lemma mixedValue (k l : ℕ) : mixedDyadic k l = 1 / (2:ℝ)^(Exponents.mixed k l + 1) := by
  unfold mixedDyadic weight
  rw [Nat.totient_two, pow_succ]
  push_cast
  field_simp

lemma mixedSummable {k : ℕ} (hk : 3 ≤ k) : Summable (mixedDyadic k) := by
  refine Summable.of_nonneg_of_le ?_ ?_
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num))
  · intro l
    rw [mixedValue]
    positivity
  · intro l
    rw [mixedValue, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ_of_le (Exponents.index_le_mixed hk l)))

/-- One hit in each of l+1 disjoint intervals gives w_(l+1) ≤ (l+1)k. -/
lemma dyadic_le_mixed {d : ℕ} (hd : 2 ≤ d) (l : ℕ) :
    dyadic d l ≤ mixedDyadic (d+1) l := by
  have h : Exponents.mixed (d+1) l ≤ l*(d+1)+d := by
    apply Exponents.mixed_le (by omega)
    intro C hc
    have b := hc.basic (Nat.succ_pos d)
    rw [Nat.add_assoc, ← Nat.succ_mul, Nat.mul_div_cancel _ (Nat.succ_pos d)] at b
    exact b
  exact div_le_div_of_nonneg_left (by unfold weight; positivity) (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h)

lemma row0 (d : ℕ) : row d 0 = 2/5 * (1/(5:ℝ)^d - 1/(6:ℝ)^d) := by
  have h : Nat.totient 10 = 4 := by decide
  norm_num [row, mass, modulus, stop, weight, h, p0, p1]

lemma second_row (d : ℕ) : row d 1 = 4/15 * (1/(7:ℝ)^d - 1/(10:ℝ)^d) := by
  norm_num [row, mass, modulus, stop, p1, p2, weight,
    show primorial 5 = 30 by decide, show Nat.totient 30 = 8 by decide]

lemma extendWeight (m : ℕ) :
    weight (primorial (p m) * p (m+1)) =
      weight (primorial (p m)) * (1 - 1 / (p (m+1) : ℝ)) := by
  have hp := prime (m+1)
  have hn : ¬ p (m+1) ∣ primorial (p m) :=
    fun h => (inc (Nat.lt_succ_self m)).not_ge (hp.dvd_primorial_iff.mp h)
  unfold weight
  rw [mul_comm (primorial _), Nat.totient_mul_of_prime_of_not_dvd hp hn,
    Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_mul]
  have := hp.pos
  have := primorial_pos (p m)
  field_simp

/-- The contribution H_m for m = i + 5. The index of p j in the paper is j+2. -/
lemma row_formula (d i : ℕ) :
    row d (i+2) = weight (primorial (p (i+2))) *
      (1/(p (i+3) : ℝ)^d - 1/(p (i+4) : ℝ)^d +
        (1/(p (i+4) : ℝ)^d - 1/(2*(p (i+2) : ℝ))^d) / (p (i+3) : ℝ)) := by
  simp [row, mass, modulus, stop, extendWeight]
  ring

lemma extra_pos {d : ℕ} (hd : 0 < d) : 0 < extra d := by
  refine mul_pos (by norm_num : (0:ℝ) < 12/35) (sub_pos.mpr ?_)
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))

lemma row_nonneg (d m : ℕ) : 0 ≤ row d m :=
  ge_of_tendsto' (rowLimit d m) fun n => by positivity

/-- Disjointness already bounds every partial sum. -/
lemma row_summable {d : ℕ} (hd : 2 ≤ d) : Summable (row d) := by
  have empty : GPFree ∅ (d+1) := fun _ _ _ _ _ => ⟨0, Nat.succ_pos _, by simp⟩
  apply summable_of_sum_le (c := 1 - upperDensity ∅ - extra d) (row_nonneg d)
  intro s
  obtain ⟨m, hm⟩ := s.exists_nat_subset_range
  refine (sum_le_sum_of_subset_of_nonneg hm (fun i _ _ => row_nonneg d i)).trans ?_
  have hb := finiteBound empty hd 0 m
  rw [range_zero, sum_empty, zero_add] at hb
  exact le_sub_iff_add_le.mpr (le_sub_comm.mp hb)

end MasterThesis.Density

namespace MasterThesis
open Density Filter Topology Finset

/-- Pass to the limit with a uniform upper bound on the partial counts. -/
theorem density_limit {x : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (h : ∀ m, x ≤ 1 - ((∑ l ∈ range m, mixedDyadic (d+1) l) +
      ((∑ i ∈ range m, row d i) + extra d))) :
    x ≤ 1 - ((∑' l, mixedDyadic (d+1) l) + ((∑' i, row d i) + extra d)) := by
  have hx := (mixedSummable (show 3 ≤ d+1 by omega)).hasSum.tendsto_sum_nat
  have hy := (row_summable hd).hasSum.tendsto_sum_nat
  exact ge_of_tendsto' ((tendsto_const_nhds (x := (1:ℝ))).sub (hx.add (hy.add_const (extra d)))) h

theorem density_direct {A : Set ℕ} {d : ℕ} (hd : 2 ≤ d) (hf : GPFree A (d+1)) :
    upperDensity A ≤ 1 - ((∑' l, mixedDyadic (d+1) l) + ((∑' m, row d m) + extra d)) :=
  density_limit hd (fun m => finiteBound hf hd m m)

end MasterThesis
