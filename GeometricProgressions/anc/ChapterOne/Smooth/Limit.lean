module
public import ChapterOne.Smooth.Support
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Positivity

/-! Approximation of arbitrary prime supports by finite ones, for length d+1. -/
@[expose] public section
noncomputable section
namespace MasterThesis.PrimeSupport.Limit
open Finset Filter Topology

def supported (S : Set ℕ) (u : ℕ) := ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S

def free (S : Set ℕ) (d : ℕ) (B : Finset ℕ) :=
  ∀ a u v : ℕ, 0 < a → 0 < u → u < v → supported S u → supported S v →
    ∃ i ≤ d, u^(d-i)*v^i*a ∉ B

def opt (S : Set ℕ) (d n : ℕ) : ℕ := by
  classical
  exact (((Ioc 0 n).powerset).filter (free S d)).sup card

def beta (S : Set ℕ) (d : ℕ) := limsup (fun n : ℕ => (opt S d n : ℝ) / n) atTop

theorem beta_divisors (M d : ℕ) : beta {p | p ∣ M} d = ceiling M d := by rfl

variable {d n y : ℕ} {B : Finset ℕ} {S T : Set ℕ}

lemma le_opt (hb : B ⊆ Ioc 0 n) (hf : free S d B) : #B ≤ opt S d n := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hb, hf⟩)

lemma attained (S : Set ℕ) (d n : ℕ) :
    ∃ B, B ⊆ Ioc 0 n ∧ free S d B ∧ opt S d n = #B := by
  classical
  let s := ((Ioc 0 n).powerset).filter (free S d)
  have ne : s.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro a u v _ _ _ _ _
    exact ⟨0, Nat.zero_le _, by simp⟩
  obtain ⟨A, hA, he⟩ := exists_mem_eq_sup s ne card
  obtain ⟨sub, hf⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp sub, hf, he⟩

theorem opt_anti (h : S ⊆ T) (d n : ℕ) : opt T d n ≤ opt S d n := by
  obtain ⟨B, hb, hf, he⟩ := attained T d n
  rw [he]
  refine le_opt hb ?_
  intro a u v ha hu hv su sv
  exact hf a u v ha hu hv (fun p hp h' => h (su p hp h')) (fun p hp h' => h (sv p hp h'))

def missing (S T : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 n).filter fun p => p.Prime ∧ p ∈ T ∧ p ∉ S

def powers (S T : Set ℕ) (d n : ℕ) :=
  (missing S T n).biUnion fun p => (Ioc 0 (n / p^d)).image (· * p^d)

lemma powers_card : #(powers S T d n) ≤ ∑ p ∈ missing S T n, n / p^d := by
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro p _
  simpa using card_image_le (s := Ioc 0 (n / p^d)) (f := (· * p^d))

/-- An endpoint that survives deletion only uses allowed primes in the ratio. -/
lemma endpoint {u a : ℕ} (hd : 0 < d) (hb : B ⊆ Ioc 0 n) (hu : supported T u)
    (hx : u^d*a ∈ B \ powers S T d n) : supported S u := by
  classical
  intro p hp div
  by_contra h
  obtain ⟨mem, hn⟩ := mem_sdiff.mp hx
  obtain ⟨pos, top⟩ := mem_Ioc.mp (hb mem)
  have dv : p^d ∣ u^d*a := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd div d) _
  have hpn := (Nat.le_self_pow hd.ne' p).trans ((Nat.le_of_dvd pos dv).trans top)
  have hm : p ∈ missing S T n :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, hpn⟩, hp, hu p hp div, h⟩
  apply hn
  refine mem_biUnion.mpr ⟨p, hm, ?_⟩
  obtain ⟨b, he⟩ := dv
  rw [he, mul_comm (p^d)] at pos top ⊢
  refine mem_image.mpr ⟨b, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
  · exact Nat.pos_of_ne_zero (by rintro rfl; simp at pos)
  · exact (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr top

theorem opt_bound (hd : 0 < d) (S T : Set ℕ) (n : ℕ) :
    opt S d n ≤ opt T d n + ∑ p ∈ missing S T n, n / p^d := by
  obtain ⟨B, hb, hf, he⟩ := attained S d n
  rw [he]
  refine card_le_card_sdiff_add_card.trans (Nat.add_le_add ?_ powers_card)
  refine le_opt (sdiff_subset.trans hb) ?_
  intro a u v ha hu hv su sv
  by_contra! hall
  have h₀ : u^d*a ∈ B \ powers S T d n := by simpa using hall 0 (Nat.zero_le _)
  have h₁ : v^d*a ∈ B \ powers S T d n := by simpa using hall d le_rfl
  obtain ⟨i, hi, hout⟩ := hf a u v ha hu hv (endpoint hd hb su h₀) (endpoint hd hb sv h₁)
  exact hout (mem_sdiff.mp (hall i hi)).1

def primeTerm (d p : ℕ) : ℝ := if p.Prime then 1 / (p : ℝ)^d else 0

lemma primeTerm_nonneg (d p : ℕ) : 0 ≤ primeTerm d p := by
  unfold primeTerm
  split <;> positivity

lemma primeSummable (hd : 1 < d) : Summable (primeTerm d) := by
  refine Summable.of_nonneg_of_le (primeTerm_nonneg d) ?_ (Real.summable_one_div_nat_pow.mpr hd)
  intro p
  unfold primeTerm
  split
  · exact le_rfl
  · positivity

/-- The sum of reciprocal d-th powers of all primes above y. -/
def tail (d y : ℕ) : ℝ :=
  (∑' p : ℕ, primeTerm d p) - ∑ p ∈ range (y+1), primeTerm d p

theorem tail_zero (hd : 1 < d) : Tendsto (tail d) atTop (𝓝 0) := by
  have hs := (primeSummable hd).hasSum
  unfold tail
  simpa [Function.comp_def] using
    (tendsto_const_nhds (x := ∑' p : ℕ, primeTerm d p)).sub
      (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

lemma fraction_bound (hd : 1 < d) (hn : 0 < n)
    (h : ∀ p ∈ T, p.Prime → p ≤ y → p ∈ S) :
    (opt S d n : ℝ) / n ≤ (opt T d n : ℝ) / n + tail d y := by
  classical
  have hdj : Disjoint (missing S T n) (range (y+1)) := by
    refine disjoint_left.mpr ?_
    intro p hp hy
    obtain ⟨_, prime, ht, hs⟩ := mem_filter.mp hp
    exact hs (h p ht prime (Nat.le_of_lt_succ (mem_range.mp hy)))
  have hb : (opt S d n : ℝ) ≤ (opt T d n : ℝ) + ∑ p ∈ missing S T n, ((n / p^d : ℕ) : ℝ) := by
    exact_mod_cast opt_bound (by omega : 0 < d) S T n
  refine (div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ n)).trans ?_
  rw [add_div]
  refine add_le_add le_rfl (le_trans (b := ∑ p ∈ missing S T n, primeTerm d p) ?_ ?_)
  · simp only [div_eq_mul_inv, Finset.sum_mul]
    refine sum_le_sum ?_
    intro p hp
    have pp := (mem_filter.mp hp).2.1.pos
    simp only [primeTerm, (mem_filter.mp hp).2.1, ↓reduceIte]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.div_mul_le_self n (p^d)
  · rw [tail, le_sub_iff_add_le, ← sum_union hdj]
    exact (primeSummable hd).sum_le_tsum _ (fun p _ => primeTerm_nonneg d p)

private lemma upper (S : Set ℕ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (opt S d n : ℝ) / n ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨B, hb, _, he⟩ := attained S d n
  have bound : #B ≤ n := by simpa using card_le_card hb
  rw [he, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast bound

private lemma lower (S : Set ℕ) (d : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (opt S d n : ℝ) / n) :=
  isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ)) atTop
    (Eventually.of_forall fun n => by positivity)

theorem beta_anti (h : S ⊆ T) (d : ℕ) : beta T d ≤ beta S d := by
  refine limsup_le_limsup ?_ (lower T d) (isBoundedUnder_of_eventually_le (upper S d))
  filter_upwards with n
  exact div_le_div_of_nonneg_right (by exact_mod_cast opt_anti h d n) (by positivity)

theorem beta_bound (hd : 1 < d) (h : ∀ p ∈ T, p.Prime → p ≤ y → p ∈ S) :
    beta S d ≤ beta T d + tail d y := by
  unfold beta
  rw [← limsup_add_const atTop _ _ (isBoundedUnder_of_eventually_le (upper T d)) (lower T d)]
  refine limsup_le_limsup ?_ (lower S d) ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using fraction_bound hd hn h
  · refine isBoundedUnder_of_eventually_le (a := 1 + tail d y) ?_
    filter_upwards [upper T d] with n hn using add_le_add_left hn _

/-- The primes may be enumerated in any order. Every prime in T must
eventually be present, and the approximants must stay inside T. -/
theorem exhaustion (hd : 1 < d) (F : ℕ → Set ℕ) (sub : ∀ m, F m ⊆ T)
    (cover : ∀ p ∈ T, p.Prime → ∀ᶠ m in atTop, p ∈ F m) :
    Tendsto (fun m => beta (F m) d) atTop (𝓝 (beta T d)) := by
  classical
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun m =>
    hb.trans_le (beta_anti (sub m) d), ?_⟩
  intro b hb
  obtain ⟨y, hy⟩ := ((tail_zero hd).eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
  have present : ∀ᶠ m in atTop, ∀ p ∈ (range (y+1)).filter (fun p => p ∈ T ∧ p.Prime),
      p ∈ F m := by
    rw [Finset.eventually_all]
    intro p hp
    exact cover p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  filter_upwards [present] with m hm
  refine (beta_bound (y := y) hd (fun p ht hp hy' =>
    hm p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hy'), ht, hp⟩))).trans_lt ?_
  rw [add_comm]
  exact lt_sub_iff_add_lt.mp hy

theorem cutoff (hd : 1 < d) (T : Set ℕ) :
    Tendsto (fun y => beta (T ∩ Set.Iic y) d) atTop (𝓝 (beta T d)) := by
  refine exhaustion hd _ (fun _ => Set.inter_subset_left) ?_
  intro p hp _
  filter_upwards [eventually_ge_atTop p] with y hy using ⟨hp, hy⟩

/-- Every finite prime support still leaves a strict gap to the full limit. -/
theorem strict_gap (hd : 0 < d) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    beta Set.univ d < beta (S : Set ℕ) d := by
  let M := ∏ p ∈ S, p
  have hm : 0 < M := prod_pos fun p hp => (hs p hp).pos
  obtain ⟨w, hw⟩ := strict_extension hm hd
  rw [← beta_divisors, ← beta_divisors] at hw
  refine (beta_anti (Set.subset_univ _) d).trans_lt (hw.trans_le (beta_anti ?_ d))
  intro p hp
  exact dvd_prod_of_mem id hp

end MasterThesis.PrimeSupport.Limit
