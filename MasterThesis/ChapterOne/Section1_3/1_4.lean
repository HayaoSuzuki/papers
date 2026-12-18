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

lemma euler (b : ℕ) : weight (primorial b) =
    ∏ q ∈ Nat.primesLE b, (1 - 1 / (q : ℝ)) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors (primorial b))
  rw [primeFactors_primorial] at h
  push_cast at h
  unfold weight
  rw [div_eq_iff (by exact_mod_cast (primorial_pos b).ne'), mul_comm]
  simpa [one_div] using h

/-- The common summand with lower endpoint n/(2b)^d and upper endpoint n/q^d. -/
def term (d b q : ℕ) : ℝ :=
  (∏ t ∈ Nat.primesLE b, (1 - 1 / (t : ℝ))) *
    (1 / (q : ℝ)^d - 1 / (2*(b : ℝ))^d)

-- p i is prime number i+2 in the one-based notation of the thesis.
/-- The first series starts with m = 4, using b = 5 and q = 7. -/
def mainTerm (d i : ℕ) := term d (p (i+1)) (p (i+2))
/-- The correction starts with m = 5, using b = 7 and q = 13. -/
def overlapTerm (d i : ℕ) := term d (p (i+2)) (p (i+4))

lemma series {d : ℕ} (hd : 1 < d) (b q : ℕ → ℕ) (hq : StrictMono q)
    (h : ∀ i, 0 < q i ∧ q i ≤ 2*b i) :
    Summable (fun i => term d (b i) (q i)) := by
  have s := (Real.summable_one_div_nat_pow.mpr hd).comp_injective hq.injective
  apply Summable.of_nonneg_of_le _ _ s
  · intro i
    obtain ⟨pos,up⟩ := h i
    unfold term
    rw [← euler]
    apply mul_nonneg (by unfold weight; positivity)
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast up) d)
  · intro i
    unfold term
    rw [← euler]
    have hw : weight (primorial (b i)) ≤ 1 :=
      (div_le_one (by exact_mod_cast primorial_pos (b i))).mpr
        (by exact_mod_cast Nat.totient_le _)
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
      (by unfold weight; positivity)).trans (mul_le_of_le_one_left (by positivity) hw)

lemma row0 (d : ℕ) : row d 0 = 2/5 * (1/(5:ℝ)^d - 1/(6:ℝ)^d) := by
  have h : Nat.totient 10 = 4 := by decide
  simp [row, modulus, stop, weight, h, p1]
  ring

lemma row1 (d : ℕ) : row d 1 = mainTerm d 0 := by
  unfold mainTerm term
  rw [← euler]
  simp [row, modulus, stop, p1, p2]
  ring

-- Instead of counting overlapping seeds twice, shorten the interval for S_m
-- from below at n / p_{m+1}^d for m ≥ 5. This identity restores the
-- difference of the two series in the thesis, including the same weight.
lemma rowNext (d i : ℕ) : row d (i+2) = mainTerm d (i+1) - overlapTerm d i := by
  unfold mainTerm overlapTerm term
  rw [← euler]
  simp [row, modulus, stop]
  ring

lemma sums {d : ℕ} (hd : 1 < d) :
    Summable (mainTerm d) ∧ Summable (overlapTerm d) := by
  constructor
  · refine series hd (fun i => p (i+1)) (fun i => p (i+2))
      (fun _ _ h => inc (by omega)) (fun i => ⟨(prime _).pos,?_⟩)
    exact (stops (i+1)).1.le.trans (stops (i+1)).2.1
  · refine series hd (fun i => p (i+2)) (fun i => p (i+4))
      (fun _ _ h => inc (by omega)) (fun i => ⟨(prime _).pos,?_⟩)
    exact (stops (i+2)).2.1

lemma rowsSum {d : ℕ} (hd : 1 < d) :
    HasSum (row d) (2/5 * (1/(5:ℝ)^d - 1/(6:ℝ)^d) +
      (∑' i, mainTerm d i) - ∑' i, overlapTerm d i) := by
  obtain ⟨hm,ho⟩ := sums hd
  have ht := (summable_nat_add_iff 1).mpr hm
  have he : (fun i => row d (i+2)) = fun i => mainTerm d (i+1) - overlapTerm d i :=
    funext (rowNext d)
  have hs : Summable (row d) := (summable_nat_add_iff 2).mp (by rw [he]; exact ht.sub ho)
  convert hs.hasSum using 1
  rw [← hs.sum_add_tsum_nat_add 2, he, ht.tsum_sub ho, hm.tsum_eq_zero_add,
    sum_range_succ, sum_range_one, row0, row1]
  ring

end MasterThesis.Density

namespace MasterThesis
open Density Filter Topology

/-- Theorem 1.4 (pp. 2, 6–10). In the two sums i = 0 represents m = 4
and m = 5 respectively. Both series converge by Density.sums. -/
theorem theorem_1_4 (A : Set ℕ) (k : ℕ) (hk : 3 ≤ k) (hf : GPFree A k) :
    upperDensity A ≤ 1 - 1 / ((2:ℝ)^k - 1)
      - 2/5 * (1/(5:ℝ)^(k-1) - 1/(6:ℝ)^(k-1))
      - (∑' i, mainTerm (k-1) i) + ∑' i, overlapTerm (k-1) i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hx := (dyadicSum d).tendsto_sum_nat
  have hy := (rowsSum (show 1 < d by omega)).tendsto_sum_nat
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hx.add hy)
  have hlim := ge_of_tendsto' h (fun m => finiteBound hf (by omega) m m)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  linarith only [hlim]

end MasterThesis
