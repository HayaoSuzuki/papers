module
public import ChapterOne.Simplex.DensityGeneralFibres
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.PrimeSet
open Finset Density Filter Topology

variable {r k x : ℕ}

/-- Divisibility by a power is precisely support on the chosen primes. -/
theorem smooth_iff (hr : 0 < r) :
    Smooth r x ↔ 0 < x ∧ x.primeFactors ⊆ r.primeFactors := by
  constructor
  · rintro ⟨e, hd⟩
    refine ⟨Nat.pos_of_dvd_of_pos hd (pow_pos hr _), ?_⟩
    intro p hp
    obtain ⟨hp, hpx, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow (hpx.trans hd), hr.ne'⟩
  · induction x using Nat.strong_induction_on with
    | ind x ih =>
      rintro ⟨hx, hs⟩
      by_cases h : x = 1
      · subst x; exact ⟨0, one_dvd _⟩
      obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd h
      have hpr := (Nat.mem_primeFactors.mp
        (hs (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx.ne'⟩))).2.1
      have hsub : (x/p).primeFactors ⊆ r.primeFactors := by
        intro q hq
        obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        exact hs (Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Nat.div_dvd_of_dvd hpx), hx.ne'⟩)
      obtain ⟨e, he⟩ := ih (x/p) (Nat.div_lt_self hx hp.one_lt)
        ⟨Nat.div_pos (Nat.le_of_dvd hx hpx) hp.pos, hsub⟩
      exact ⟨e+1, by rw [pow_succ]; simpa [Nat.div_mul_cancel hpx] using
        Nat.mul_dvd_mul he hpr⟩

/-- The powers with exponents `k*j, …, k*j+k-1` are disjoint progressions.
Consequently every omission threshold exists for a nonempty prime set. -/
theorem tau_unbounded (hr : 1 < r) (hk : 0 < k) (i : ℕ) :
    i < tau r k (r^(k*(i+1))) := by
  classical
  obtain ⟨A, ha, he⟩ := attained r (r^(k*(i+1))) hk
  have hpos : 0 < r := by omega
  have hq : Allowed r r := ⟨r, 1, ⟨1, by simp⟩, ⟨0, one_dvd _⟩, by simp⟩
  have miss (j : ℕ) : ∃ b < k, r^(k*j+b) ∉ A := by
    exact ha (fun b => r^(k*j+b)) r hq (by exact_mod_cast hr)
      (by positivity) (by
        intro b _
        rw [← Nat.add_assoc, pow_succ, Nat.cast_mul, mul_comm])
  choose b hb hm using miss
  rw [← he]
  change i+1 ≤ cost _ _ _
  calc
    i+1 = #(range (i+1)) := (card_range _).symm
    _ ≤ _ := by
      unfold cost
      apply card_le_card_of_injOn (fun j => r^(k*j+b j))
      · intro j hj
        have hji : j < i+1 := mem_range.mp hj
        have hle : k*j+b j ≤ k*(i+1) := by
          apply le_trans _ (Nat.mul_le_mul_left k hji)
          rw [Nat.mul_succ]
          exact Nat.add_le_add_left (hb j).le _
        exact mem_filter.mpr ⟨grid_mem.mpr ⟨⟨by positivity,
          Nat.pow_le_pow_right hpos hle⟩, ⟨_, dvd_refl _⟩⟩, hm j⟩
      · intro j _ l _ h
        have h' := congrArg (· / k) ((Nat.pow_right_inj hr).mp h)
        simpa [Nat.mul_add_div hk, Nat.div_eq_of_lt (hb j), Nat.div_eq_of_lt (hb l)] using h'

theorem W_pos (hr : 1 < r) (hk : 0 < k) (i : ℕ) : 0 < W (tau r k) i :=
  ((W_iff (tau_mono r hk) (tau_zero r hk) i _).mpr (tau_unbounded hr hk i)).1

theorem W_le_iff (hr : 1 < r) (hk : 0 < k) (i X : ℕ) :
    W (tau r k) i ≤ X ↔ i < tau r k X := by
  rw [← W_iff (tau_mono r hk) (tau_zero r hk), and_iff_right (W_pos hr hk i)]

private lemma prime_product {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < ∏ p ∈ P, p ∧ (∏ p ∈ P, p).primeFactors = P := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have h₁ := hp p (mem_insert_self _ _)
    obtain ⟨h₂, h₃⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq))
    rw [prod_insert h, Nat.primeFactors_mul h₁.ne_zero h₂.ne', h₁.primeFactors, h₃]
    exact ⟨Nat.mul_pos h₁.pos h₂, by simp⟩

/-- Formula (1) with an arbitrary finite set of primes supplied explicitly. -/
theorem finite_prime_formula {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hk : 3 ≤ k) :
    1 - alphaFor (Allowed (∏ p ∈ P, p)) k = (∏ p ∈ P, (1 - 1 / (p : ℝ))) *
      ∑' i, 1 / (W (tau (∏ p ∈ P, p) k) i : ℝ) := by
  obtain ⟨hpos, he⟩ := prime_product hp
  rw [density_formula hpos hk, he]
/-- A single new multiplier can increase the optimum by at most one,
and an increase requires that the new multiplier be smooth. -/
theorem tau_step (r : ℕ) (hk : 0 < k) (n : ℕ) :
    tau r k (n+1) ≤ tau r k n + 1 ∧
      (tau r k n < tau r k (n+1) → Smooth r (n+1)) := by
  classical
  obtain ⟨A, free, he⟩ := attained r n hk
  let holesAt (x : ℕ) := (grid r x).filter (fun u => u ∉ A)
  have new : ∀ u ∈ holesAt (n+1), u ∉ holesAt n → u = n+1 ∧ Smooth r (n+1) := by
    intro u hu hn
    obtain ⟨hg, hm⟩ := mem_filter.mp hu
    obtain ⟨⟨hp, hu⟩, hs⟩ := grid_mem.mp hg
    have he : u = n+1 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨grid_mem.mpr ⟨⟨hp, by omega⟩, hs⟩, hm⟩)
    exact ⟨he, he ▸ hs⟩
  rw [← he]
  have hu : tau r k (n+1) ≤ #(holesAt (n+1)) := tau_le hk free
  constructor
  · have hsub : holesAt (n+1) ⊆ insert (n+1) (holesAt n) := by
      intro u hu
      exact mem_insert.mpr (or_iff_not_imp_right.mpr fun h => (new u hu h).1)
    exact hu.trans ((card_le_card hsub).trans (card_insert_le _ _))
  · intro h
    by_contra hn
    apply h.not_ge
    refine hu.trans (card_le_card ?_)
    intro u hu
    exact Classical.byContradiction fun h => hn (new u hu h).2

theorem W_smooth (hr : 1 < r) (hk : 0 < k) (i : ℕ) :
    Smooth r (W (tau r k) i) := by
  have hp := W_pos hr hk i
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h₁ := (W_le_iff hr hk i (n+1)).mp he.le
  have h₂ := not_lt.mp (mt (W_le_iff hr hk i n).mpr (by omega))
  rw [he]
  exact (tau_step r hk n).2 (h₂.trans_lt h₁)

theorem W_strictMono (hr : 1 < r) (hk : 0 < k) :
    StrictMono (W (tau r k)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (W_pos hr hk (i+1)).ne'
  have h₁ := (W_le_iff hr hk (i+1) (n+1)).mp he.le
  have h₂ := (tau_step r hk n).1
  rw [he]
  exact Nat.lt_succ_of_le ((W_le_iff hr hk i n).mpr (by omega))

theorem reciprocal_bound (hr : 0 < r) (hk : 0 < k) :
    (∑' i, 1 / (W (tau r k) i : ℝ)) ≤
      (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ)))⁻¹ := by
  have hle (n : ℕ) : ∑ u ∈ seeds r 0 n, tau r k (n/u) ≤ n := by
    obtain ⟨_, _, he⟩ := cost_attained r hk n
    omega
  have hw : 0 < weight r := by
    have := Nat.totient_pos.mpr hr
    unfold weight
    positivity
  rw [← weight_product hr, ← one_div, le_div_iff₀ hw, mul_comm]
  apply le_of_tendsto (threshold_limit hr (tau_mono r hk) (tau_zero r hk) hle)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hle n

end MasterThesis.Simplex.PrimeSet
