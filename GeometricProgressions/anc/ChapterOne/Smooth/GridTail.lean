module
public import ChapterOne.Simplex.FaceTail
public import ChapterOne.Simplex.TwoPrimes
public import ChapterOne.Smooth.AxesBound
public import ChapterOne.Smooth.MixedLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Retain all the later mixed thresholds on the ternary axis. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Density Filter Topology Propagation
variable {d B : ℕ}

theorem level_double (d B i : ℕ) : level d B i * 2 ≤ level d B (i+1) := by
  rcases lt_trichotomy i B with h|rfl|h
  · rw [level,level,ite_eq_left h.le,ite_eq_left (show i+1 ≤ B from h),pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))
  · rw [level,level,ite_eq_left le_rfl,ite_eq_right (by omega),Nat.sub_self,pow_zero,one_mul]
    rw [mul_right_comm,← pow_succ]
    exact le_max_right _ _
  · rw [level,level,ite_eq_right (by omega),ite_eq_right (by omega),
        show i+1-(B+1) = i-(B+1)+1 by omega,pow_succ,mul_right_comm]

theorem grid_growth (d B x : ℕ) : F d B x ≤ F d B (x/2) + 1 := by
  by_contra! h
  have u := (level_le_iff _ _ _ _).mpr h
  have v := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((level_double _ _ _).trans u)
  exact (lt_irrefl _ ((level_le_iff _ _ _ _).mp v))

lemma grid_lower_cost (hd : 2 ≤ d) : Lower 6 (d+1) (F d (index d)) := by
  constructor
  · intro x y h
    by_contra! he
    have := (level_le_iff _ _ _ _).mp (((level_le_iff _ _ _ _).mpr he).trans h)
    omega
  · intro x
    rw [tau_six (by omega)]
    exact F_le_gridTau hd (index_spec d).1 (index_spec d).2 x

def ternaryGain (d : ℕ) := (2:ℝ)/3 * series (excess 3 (d+1) 1)

theorem ternary_pos (d : ℕ) : 0 < ternaryGain d :=
  mul_pos (by norm_num) (excess_pos (by decide) (Nat.succ_pos d) _)

theorem ternary_eq (hd : 2 ≤ d) :
    ternaryGain d = 2 * ∑' i, 1 / (3 : ℝ)^(Exponents.mixed (d+1) (i+1) + 1) := by
  rw [ternaryGain,excess_eq (by decide) (Nat.succ_pos d),← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [PrimeSet.W_prime Nat.prime_three (by omega),Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring

theorem grid_series (hd : 2 ≤ d) :
    defect d (index d) + ternaryGain d ≤ weight 6 * series (PrimeSet.tau 6 (d+1)) := by
  have h := face_tail (p := 2) (M := 3) Nat.prime_two (by decide) (by decide)
    (Nat.succ_pos d) (grid_lower_cost hd) (grid_growth d (index d))
  have e := tendsto_nhds_unique (packingLimit d (index d))
    ((grid_lower_cost hd).mean (Nat.succ_pos d) (by decide : 0 < 6) (dvd_refl _))
  rw [e,ternaryGain,show weight 6 = 1/3 by norm_num [weight,show Nat.totient 6 = 2 by decide]]
  norm_num only [Nat.cast_ofNat,show 2*3 = (6:ℕ) by decide] at h
  linarith only [h]

theorem restored_cost (hd : 2 ≤ d) {A : Set ℕ} (hf : GPFree A (d+1)) (n : ℕ) :
    total 6 (PrimeSet.tau 6 (d+1)) n ≤ #(holes (PrimeSupport.augment 6 A d n) n) := by
  classical
  let C := PrimeSupport.augment 6 A d n
  have sub : C ⊆ Ioc 0 n := filter_subset _ _
  have hc : #C ≤ PrimeSupport.maximum 6 d n :=
    PrimeSupport.Limit.le_opt (S := {p | p ∣ 6}) sub (PrimeSupport.free_augment hf n)
  have hh : holes C n = Ioc 0 n \ C := by ext x; simp [holes]
  change _ ≤ #(holes C n)
  rw [hh,card_sdiff_of_subset sub,Nat.card_Ioc,Nat.sub_zero,total]
  have := PrimeSupport.Limit.optimal_cost (by decide : 0 < 6) hd n
  omega

theorem grid_upper_of_series (hd : 2 ≤ d) {gain : ℝ}
    (bound : defect d (index d) + gain ≤ weight 6 * series (PrimeSet.tau 6 (d+1))) :
    alpha (d+1) ≤ axesBound d - gain - Rescale.gain d := by
  have hs := (summable_nat_add_iff 1).mpr (row_summable hd)
  have hτ : Lower 6 (d+1) (PrimeSet.tau 6 (d+1)) :=
    ⟨PrimeSet.tau_mono 6 (Nat.succ_pos d),fun _ => le_rfl⟩
  have ht := hτ.mean (Nat.succ_pos d) (by decide : 0 < 6) (dvd_refl _)
  apply alpha_le_of_forall (Nat.succ_pos d)
  intro A hf
  rw [le_sub_iff_add_le]
  suffices upperDensity A + Rescale.gain d ≤ 1 -
      (weight 6 * series (PrimeSet.tau 6 (d+1)) + ∑' i, row d (i+1)) by
    unfold axesBound
    linarith only [this,bound]
  refine ge_of_tendsto' ((tendsto_const_nhds (x := (1:ℝ))).sub
    (hs.hasSum.tendsto_sum_nat.const_add (weight 6 * series (PrimeSet.tau 6 (d+1))))) ?_
  intro M
  have hy : Tendsto (fun n : ℕ => ∑ i ∈ range M, (#(S n d (i+1)) : ℝ) / n)
      atTop (𝓝 (∑ i ∈ range M, row d (i+1))) :=
    tendsto_finsetSum _ (fun i _ => rowLimit d _)
  refine Rescale.transfer hd hf ?_ (fun n =>
    (Nat.add_le_add_right (restored_cost hd hf n) _).trans (restored_rows hd hf n M))
  unfold Mean at ht
  simpa only [Nat.cast_add,Nat.cast_sum,div_eq_mul_inv,add_mul,sum_mul] using ht.add hy

theorem grid_tail_upper (hd : 2 ≤ d) :
    alpha (d+1) ≤ axesBound d - ternaryGain d - Rescale.gain d :=
  grid_upper_of_series hd (grid_series hd)

end MasterThesis.Simplex
