module
public import ChapterOne.Simplex.DensityGlue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Filter Topology Density

/-- Least scale where at least `i+1` omissions are necessary. A missing
threshold has value zero so its reciprocal contributes zero. -/
def W (τ : ℕ → ℕ) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ x, i < τ x then Nat.find h else 0

variable {τ : ℕ → ℕ} {r : ℕ}

theorem W_iff (hτ : Monotone τ) (h₀ : τ 0 = 0) (i x : ℕ) :
    0 < W τ i ∧ W τ i ≤ x ↔ i < τ x := by
  classical
  unfold W
  split
  next h =>
    have he := Nat.find_spec h
    constructor
    · exact fun hw => he.trans_le (hτ hw.2)
    · intro hi
      refine ⟨Nat.pos_of_ne_zero (fun hz => ?_), Nat.find_min' h hi⟩
      rw [hz, h₀] at he
      omega
  next h => simp [show ¬ i < τ x from fun h' => h ⟨x, h'⟩]

private lemma one_threshold (hτ : Monotone τ) (h₀ : τ 0 = 0) (n i : ℕ) :
    #(seeds r 0 (n/W τ i)) =
      #((seeds r 0 n).filter fun u => i < τ (n/u)) := by
  by_cases h : 0 < W τ i
  · rw [← threshold_count r n _ h]
    apply congrArg Finset.card
    ext u
    simp [← W_iff hτ h₀, h]
  · have e : W τ i = 0 := by omega
    simp [← W_iff hτ h₀, e, seeds]

private lemma count_thresholds (hτ : Monotone τ) (h₀ : τ 0 = 0) (n : ℕ) :
    (∑ i ∈ range (τ n), #(seeds r 0 (n/W τ i))) =
      ∑ u ∈ seeds r 0 n, τ (n/u) := by
  simp_rw [one_threshold hτ h₀, card_filter (fun u => _ < τ (n/u))]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← card_filter, show ((range (τ n)).filter fun i => i < τ (n/u)) = range (τ (n/u)) by
    ext i
    simp [and_iff_right_of_imp (fun h : i < τ (n/u) => h.trans_le (hτ (Nat.div_le_self _ _)))],
    card_range]

private def term (r : ℕ) (τ : ℕ → ℕ) (n i : ℕ) : ℝ :=
  (#(seeds r 0 (n/W τ i)) : ℝ) / n

private lemma term_zero (hτ : Monotone τ) (h₀ : τ 0 = 0) {n i : ℕ}
    (hi : i ∉ range (τ n)) : term r τ n i = 0 := by
  have he (u : ℕ) : ¬ i < τ (n/u) := fun h =>
    hi (mem_range.mpr (h.trans_le (hτ (Nat.div_le_self _ _))))
  simp [term, one_threshold hτ h₀, he]

private lemma term_sum (hτ : Monotone τ) (h₀ : τ 0 = 0) (n : ℕ) :
    ∑' i, term r τ n i = (↑(∑ u ∈ seeds r 0 n, τ (n/u)) : ℝ) / n := by
  rw [tsum_eq_sum (s := range (τ n)) (fun _ h => term_zero hτ h₀ h),
    ← count_thresholds hτ h₀, Nat.cast_sum]
  simp only [term, div_eq_mul_inv, ← sum_mul]

private lemma term_limit (hr : 0 < r) (i : ℕ) :
    Tendsto (fun n => term r τ n i) atTop (𝓝 (weight r / W τ i)) := by
  by_cases hi : 0 < W τ i
  · exact initialLimit r _ hr hi
  · simp [term, show W τ i = 0 by omega, seeds]
/-- Every finite subsum is bounded using the finite omission count. -/
theorem summable_thresholds (hr : 0 < r) (hτ : Monotone τ) (h₀ : τ 0 = 0)
    (hle : ∀ n, ∑ u ∈ seeds r 0 n, τ (n/u) ≤ n) :
    Summable (fun i => 1 / (W τ i : ℝ)) := by
  have hp : 0 < weight r := by
    have := Nat.totient_pos.mpr hr
    unfold weight
    positivity
  apply summable_of_sum_le (c := 1 / weight r) (fun i => by simp)
  intro s
  rw [le_div_iff₀ hp, mul_comm, mul_sum]
  simp only [mul_one_div]
  apply le_of_tendsto (tendsto_finsetSum s (fun i _ => term_limit (τ := τ) hr i))
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc
    ∑ i ∈ s, term r τ n i ≤ ∑' i, term r τ n i := by
      refine Summable.sum_le_tsum _ (fun i _ => ?_) ?_
      · unfold term; positivity
      · exact summable_of_ne_finset_zero (s := range (τ n)) (fun _ hi => term_zero hτ h₀ hi)
    _ ≤ 1 := by
      rw [term_sum hτ h₀, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hle n

/-- The normalized sum of the finite costs tends to the threshold series. -/
theorem threshold_limit (hr : 0 < r) (hτ : Monotone τ) (h₀ : τ 0 = 0)
    (hle : ∀ n, ∑ u ∈ seeds r 0 n, τ (n/u) ≤ n) :
    Tendsto (fun n : ℕ => (↑(∑ u ∈ seeds r 0 n, τ (n/u)) : ℝ) / n)
      atTop (𝓝 (weight r * ∑' i, 1 / (W τ i : ℝ))) := by
  simp_rw [← term_sum hτ h₀, ← tsum_mul_left, mul_one_div]
  refine tendsto_tsum_of_dominated_convergence
    (summable_thresholds hr hτ h₀ hle) (term_limit hr) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro i
  unfold term
  rw [Real.norm_of_nonneg (by positivity)]
  have hcard : #(seeds r 0 (n/W τ i)) ≤ n/W τ i :=
    (card_filter_le _ _).trans (by simp)
  have hu : (↑(n/W τ i) : ℝ) ≤ n / (W τ i : ℝ) := Nat.cast_div_le
  rw [div_le_iff₀ (by positivity), one_div, inv_mul_eq_div]
  exact le_trans (by exact_mod_cast hcard) hu

theorem weight_product (hr : 0 < r) :
    weight r = ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors r)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at h
  rw [weight, h]
  simp only [one_div]
  field_simp
/-- Exact optimization over the fibres gives a formula for the infinite supremum. -/
theorem density_of_cost {P : ℝ → Prop} {k : ℕ} (hk : 3 ≤ k) (hr : 0 < r)
    (hτ : Monotone τ) (h₀ : τ 0 = 0)
    (hupper : ∀ n A, FreeFor P A k → countA A n + ∑ u ∈ seeds r 0 n, τ (n/u) ≤ n)
    (hlower : ∀ n, ∃ A, FreeFor P A k ∧ countA A n + ∑ u ∈ seeds r 0 n, τ (n/u) = n) :
    1 - alphaFor P k = (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))) *
      ∑' i, 1 / (W τ i : ℝ) := by
  have hle (n : ℕ) : ∑ u ∈ seeds r 0 n, τ (n/u) ≤ n := by
    obtain ⟨_, _, he⟩ := hlower n
    omega
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (threshold_limit hr hτ h₀ hle)
  rw [← weight_product hr, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, eq_comm]
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · obtain ⟨A, ha, _⟩ := hlower 1
      exact ⟨_, A, ha, rfl⟩
    · rintro _ ⟨A, ha, rfl⟩
      rw [← hlim.limsup_eq]
      apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
        _ (Eventually.of_forall fun n => by positivity)) hlim.isBoundedUnder_le
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hupper n A ha
  · apply le_of_forall_lt_imp_le_of_dense
    intro b hb
    apply glue_frequently_for hk
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (lt_mem_nhds hb)] with n hn h
    obtain ⟨A, ha, he⟩ := hlower n
    refine ⟨A, ha, (le_of_lt h).trans ?_⟩
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast he.ge

end MasterThesis.Simplex
