module
public import ChapterOne.Smooth.LimitDensity
public import ChapterOne.Simplex.DensityGeneralFormula
public import ChapterOne.Simplex.Vectors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mixed omission thresholds approximate the unrestricted optimum. -/
@[expose] public section
noncomputable section
namespace MasterThesis.PrimeSupport.Limit
open Finset Filter Topology Density Simplex

variable {d M : ℕ} {S : Finset ℕ}

private theorem ratio_iff (hm : 0 < M) (hd : 1 < d) (A : Set ℕ) :
    Restricted M d A ↔ FreeFor (PrimeSet.Allowed M) A (d+1) := by
  constructor
  · rintro hf f c ⟨x,y,⟨e,hx⟩,⟨g,hy⟩,he⟩ hc h₀ step
    obtain ⟨a,u,v,ha,hu,hv,cop,eq⟩ := ratio_form (by omega : 1 ≤ d) hc h₀ step
    have h : (f 1 : ℝ) * y = x * (f 0 : ℝ) := by
      rw [show (f 1 : ℝ) = c * f 0 from step 0 (by omega), he]
      ring
    have h' : f 1 * y = x * f 0 := by exact_mod_cast h
    rw [eq 1 (by omega), eq 0 (by omega), pow_one, pow_zero, mul_one, Nat.sub_zero] at h'
    have rel : v*y = u*x := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < a*u^(d-1))
      calc
        _ = a*(u^(d-1)*v)*y := by ring
        _ = x*(a*u^d) := h'
        _ = _ := by rw [show u^d = u^(d-1)*u by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
                    ring
    have du : u ∣ y := cop.dvd_of_dvd_mul_left (rel.symm ▸ dvd_mul_right u x : u ∣ v*y)
    have dv : v ∣ x := cop.symm.dvd_of_dvd_mul_left (rel ▸ dvd_mul_right v y : v ∣ u*x)
    obtain ⟨i,hi,miss⟩ := hf a u v ha hu hv
      (fun p hp hpu => hp.dvd_of_dvd_pow (hpu.trans (du.trans hy)))
      (fun p hp hpv => hp.dvd_of_dvd_pow (hpv.trans (dv.trans hx)))
    exact ⟨i,Nat.lt_succ_of_le hi,by rw [eq i hi, mul_comm]; exact miss⟩
  · intro hf a u v ha hu hv su sv
    have sm {z} (hz : 0 < z) (hs : Smooth M z) : PrimeSet.Smooth M z := by
      refine (PrimeSet.smooth_iff hm).mpr ⟨hz, ?_⟩
      intro p hp
      obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp, hs p hp hp', hm.ne'⟩
    simp only [← Nat.lt_succ_iff]
    apply hf (fun i => u^(d-i)*v^i*a) ((v : ℝ) / u)
    · exact ⟨v,u,sm (hu.trans hv) sv,sm hu su,(div_mul_cancel₀ _ (by positivity)).symm⟩
    · exact (one_lt_div (by positivity)).mpr (by exact_mod_cast hv)
    · simp only [pow_zero, mul_one]; positivity
    · intro i hi
      push_cast
      rw [show d - i = d - (i+1) + 1 by omega, pow_succ, pow_succ]
      field_simp

theorem optimal_cost (hm : 0 < M) (hd : 1 < d) (n : ℕ) :
    maximum M d n + ∑ a ∈ seeds M 0 n, PrimeSet.tau M (d+1) (n/a) = n := by
  classical
  apply le_antisymm
  · obtain ⟨B,hb,hf,he⟩ := attained {p | p ∣ M} d n
    have count (A : Set ℕ) (hsub : ∀ a ∈ B, a ∈ A) : #B ≤ countA A n := by
      unfold countA
      exact card_le_card fun a h => mem_filter.mpr ⟨hb h, hsub a h⟩
    refine le_trans (Nat.add_le_add_right ?_ _) (PrimeSet.cost_lower M (Nat.succ_pos d) n B
      ((ratio_iff hm hd B).mp hf))
    exact he.le.trans (count B fun _ h => h)
  · obtain ⟨A,hf,he⟩ := PrimeSet.cost_attained M (Nat.succ_pos d) n
    have h := (ratio_iff hm hd A).mpr hf
    refine he.ge.trans (Nat.add_le_add_right ?_ _)
    refine le_opt (S := {p | p ∣ M}) (filter_subset _ _) ?_
    intro a u v ha hu hv su sv
    obtain ⟨i,hi,miss⟩ := h a u v ha hu hv su sv
    exact ⟨i,hi,fun h' => miss (mem_filter.mp h').2⟩

theorem ratio_limit (hm : 0 < M) (hd : 1 < d) :
    Tendsto (fun n : ℕ => (maximum M d n : ℝ) / n) atTop
      (𝓝 (1 - weight M * ∑' i, 1 / (W (PrimeSet.tau M (d+1)) i : ℝ))) := by
  have h := threshold_limit hm (PrimeSet.tau_mono M (Nat.succ_pos d))
    (PrimeSet.tau_zero M (Nat.succ_pos d))
    (fun n => (Nat.le_add_left _ _).trans (optimal_cost hm hd n).le)
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by positivity), one_mul]
  exact_mod_cast (optimal_cost hm hd n).symm

theorem opt_product (hs : ∀ p ∈ S, Nat.Prime p) (d n : ℕ) :
    opt (S : Set ℕ) d n = maximum (∏ p ∈ S, p) d n := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hs p hp).pos
  have e : supported S = Smooth (∏ p ∈ S, p) := by
    funext u
    apply propext
    constructor
    · exact fun h p hp hpu => dvd_prod_of_mem id (h p hp hpu)
    · intro h p hp hpu
      change p ∈ S
      rw [← Nat.primeFactors_prod hs]
      exact Nat.mem_primeFactors.mpr ⟨hp,h p hp hpu,hm.ne'⟩
  have hf : free S d = Free (∏ p ∈ S, p) d := by unfold free; rw [e]; rfl
  classical
  exact congrArg (fun f : Finset ℕ → Prop => ((Ioc 0 n).powerset.filter f).sup card) hf

theorem finite_limit (hs : ∀ p ∈ S, Nat.Prime p) (hd : 1 < d) :
    Tendsto (fun n : ℕ => (opt S d n : ℝ) / n) atTop (𝓝 (beta S d)) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hs p hp).pos
  unfold beta
  simp_rw [opt_product hs]
  rw [(ratio_limit hm hd).limsup_eq]
  exact ratio_limit hm hd

/-- Exact finite-support density in terms of the mixed thresholds. -/
theorem mixed_formula (hs : ∀ p ∈ S, Nat.Prime p) (hd : 1 < d) :
    1 - beta S d = (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
      ∑' i, 1 / (W (PrimeSet.tau (∏ p ∈ S, p) (d+1)) i : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hs p hp).pos
  unfold beta
  simp_rw [opt_product hs]
  rw [(ratio_limit hm hd).limsup_eq, sub_sub_cancel, weight_product hm, Nat.primeFactors_prod hs]

/-- Taking finite prime supports in any exhaustive order gives the full deficit. -/
theorem mixed_limit (hd : 1 < d) (P : ℕ → Finset ℕ) (hp : ∀ m, ∀ p ∈ P m, Nat.Prime p)
    (cover : ∀ p : ℕ, p.Prime → ∀ᶠ m in atTop, p ∈ P m) :
    Tendsto (fun m => (∏ p ∈ P m, (1 - 1 / (p : ℝ))) *
      ∑' i, 1 / (W (PrimeSet.tau (∏ p ∈ P m, p) (d+1)) i : ℝ))
      atTop (𝓝 (1 - alpha (d+1))) := by
  rw [← beta_all hd]
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (exhaustion hd (fun m => ↑(P m)) (fun m => Set.subset_univ _) (fun p _ => cover p))).congr' ?_
  exact Eventually.of_forall fun m => mixed_formula (hp m) hd

/-- The ordinary limit in interval length exists even for an infinite support. -/
theorem interval_limit (hd : 1 < d) (T : Set ℕ) :
    Tendsto (fun n : ℕ => (opt T d n : ℝ) / n) atTop (𝓝 (beta T d)) := by
  classical
  let P (y : ℕ) := (range (y+1)).filter fun p => p.Prime ∧ p ∈ T
  have hp (y) : ∀ p ∈ P y, Nat.Prime p := fun _ h => (mem_filter.mp h).2.1
  have sub (y) : (P y : Set ℕ) ⊆ T := fun _ h => (mem_filter.mp h).2.2
  have cover (y) : ∀ p ∈ T, p.Prime → p ≤ y → p ∈ (P y : Set ℕ) :=
    fun p ht hple hy => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hy), hple, ht⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨y, hy⟩ := ((tail_zero hd).eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
    have h : b + tail d y < beta (P y) d := by
      rw [add_comm]
      exact (lt_sub_iff_add_lt.mp hy).trans_le (beta_anti (sub y) d)
    filter_upwards [(finite_limit (hp y) hd).eventually (lt_mem_nhds h),
      eventually_gt_atTop 0] with n hn hn'
    exact lt_of_add_lt_add_right (hn.trans_le (fraction_bound hd hn' (cover y)))
  · intro b hb
    obtain ⟨y, hy⟩ := ((tail_zero hd).eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
    have h : beta (P y) d < b := (beta_bound hd (cover y)).trans_lt
      (by rw [add_comm]; exact lt_sub_iff_add_lt.mp hy)
    filter_upwards [(finite_limit (hp y) hd).eventually (gt_mem_nhds h)] with n hn
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (by exact_mod_cast opt_anti (sub y) d n) (by positivity : (0 : ℝ) ≤ n)) hn

theorem unrestricted_limit (hd : 1 < d) :
    Tendsto (fun n : ℕ => (finiteMax (d+1) n : ℝ) / n) atTop (𝓝 (alpha (d+1))) := by
  simpa only [opt_all hd, beta_all hd] using interval_limit hd Set.univ

/-- Explicit one-sided error for the initial primes. -/
theorem error_bound (hd : 1 < d) (y : ℕ) :
    0 < beta {p : ℕ | p.Prime ∧ p ≤ y} d - alpha (d+1) ∧
    beta {p : ℕ | p.Prime ∧ p ≤ y} d - alpha (d+1) ≤ tail d y := by
  rw [← beta_all hd]
  constructor
  · let P := (range (y+1)).filter Nat.Prime
    have e : {p : ℕ | p.Prime ∧ p ≤ y} = (P : Set ℕ) := by
      ext p
      simp [P, and_comm]
    rw [e]
    exact sub_pos.mpr (strict_gap (by omega) P (fun _ h => (mem_filter.mp h).2))
  · rw [sub_le_iff_le_add, add_comm]
    exact beta_bound hd (fun _ _ hp hy => ⟨hp,hy⟩)

end MasterThesis.PrimeSupport.Limit
