module

public import ChapterOne.Simplex.PackingRatio
public import ChapterOne.Simplex.Density
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Filter Topology Set

/-- The angle in turns, so that the fractional part of d times this angle controls rho. -/
def angle : ℝ := Real.log (3/2) / Real.log 3

lemma angle_pos : 0 < angle :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private lemma angle_dense :
    DenseRange (fun n : ℤ => n • (angle : AddCircle (1 : ℝ))) := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn he
  have hp := angle_pos
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
    AddCircle.coe_eq_zero_of_pos_iff _ (by norm_num) (by positivity)] at he
  obtain ⟨m,hm⟩ := he
  rw [nsmul_eq_mul, mul_one, angle, ← mul_div_assoc, eq_div_iff
    (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne',
    Real.log_div (by norm_num) (by norm_num)] at hm
  have hpow : (2 : ℝ)^n * 3^m = 3^n := by
    apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
      (by exact Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    linarith
  have e : 2^n * 3^m = 3^n := by exact_mod_cast hpow
  have dvd : 2 ∣ 3^n := e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hn.ne') _
  exact absurd (Nat.prime_two.dvd_of_dvd_pow dvd) (by decide)

theorem angle_irrational : Irrational angle := by
  simpa using (AddCircle.denseRange_zsmul_coe_iff.mp angle_dense)

theorem rho_fract {d B : ℕ} (lo : 2^d * 3^B ≤ 3^d) (hi : 3^d < 2^d * 3^(B+1)) :
    rho d B = (3 : ℝ) ^ Int.fract (d * angle) := by
  have hp := angle_pos
  have hB : B = ⌊(d : ℝ) * angle⌋₊ := by rw [angle, ← mul_div_assoc, B_floor lo hi]
  unfold rho
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num),
    ← Int.self_sub_floor, ← Int.natCast_floor_eq_floor (by positivity), ← hB, Int.cast_natCast,
    sub_mul, angle, ← mul_div_assoc, div_mul_cancel₀ _
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne', Real.log_div (by norm_num) (by norm_num)]
  ring

private def wave (t : ℝ) := min ((3 : ℝ)^t) (4 - (3 : ℝ)^t) / 6

private lemma wave_continuous :
    Continuous (AddCircle.liftIco 1 0 wave) := by
  apply AddCircle.liftIco_zero_continuous
  · norm_num [wave, min_def]
  · have h := Real.continuous_const_rpow (a := (3 : ℝ)) (by norm_num)
    exact ((h.min (continuous_const.sub h)).div_const 6).continuousOn

private lemma wave_range {x : ℝ} (hx : x ∈ Icc (1/6 : ℝ) (1/3)) :
    ∃ t ∈ Ico (0 : ℝ) 1, wave t = x := by
  obtain ⟨hl,hu⟩ := hx
  have hpos := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  refine ⟨Real.log (6*x) / Real.log 3, ⟨div_nonneg (Real.log_nonneg (by linarith))
    hpos.le, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ hpos, one_mul]
    exact Real.log_lt_log (by linarith) (by linarith)
  · have ht : (3 : ℝ) ^ (Real.log (6*x) / Real.log 3) = 6*x := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hpos.ne', Real.exp_log (by linarith)]
    rw [wave, ht, min_eq_left (by linarith)]
    ring

variable {B : ℕ → ℕ}

/-- Every point of the interval occurs as a subsequential limit. Both ends of
the fundamental interval give the same value, so the observable on the circle
is continuous even at the point corresponding to an integer. -/
theorem coefficient_cluster (hb : ∀ d, 2^d * 3^(B d) ≤ 3^d ∧ 3^d < 2^d * 3^(B d+1))
    {x : ℝ} (hx : x ∈ Icc (1/6 : ℝ) (1/3)) :
    MapClusterPt x atTop (fun d => min (rho d (B d)) (4 - rho d (B d)) / 6) := by
  obtain ⟨t,ht,rfl⟩ := wave_range hx
  let z : AddCircle (1 : ℝ) := angle
  have h : MapClusterPt (t : AddCircle (1 : ℝ)) atTop (fun n : ℕ => n • z) :=
    ((mapClusterPt_atTop_nsmul_tfae _ z).out 1 4).mpr (angle_dense _)
  have hw := h.continuousAt_comp wave_continuous.continuousAt
  rw [AddCircle.liftIco_zero_coe_apply ht] at hw
  apply hw.congrFun
  refine Eventually.of_forall fun d => ?_
  simp only [Function.comp_apply, z, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [← AddCircle.coe_fract (d * angle), AddCircle.liftIco_zero_coe_apply
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, rho_fract (hb d).1 (hb d).2]
  rfl

theorem coefficient_mem {d b : ℕ} (lo : 2^d * 3^b ≤ 3^d) (hi : 3^d < 2^d * 3^(b+1)) :
    min (rho d b) (4 - rho d b) / 6 ∈ Icc (1/6 : ℝ) (1/3) := by
  have hl : 1 ≤ rho d b := by
    rw [rho, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast lo
  have hu : rho d b < 3 := by
    rw [rho, div_lt_iff₀ (by positivity), mul_comm, mul_assoc, ← pow_succ]
    exact_mod_cast hi
  rw [mem_Icc, min_def]
  split <;> constructor <;> linarith

/-- Perturbing the explicit coefficient by any null sequence leaves its set of
accumulation points unchanged. -/
theorem cluster_iff (hb : ∀ d, 2^d * 3^(B d) ≤ 3^d ∧ 3^d < 2^d * 3^(B d + 1))
    {f : ℕ → ℝ}
    (hf : Tendsto (fun d => f d - min (rho d (B d)) (4 - rho d (B d)) / 6) atTop (𝓝 0))
    (x : ℝ) : MapClusterPt x atTop f ↔ x ∈ Icc (1/6 : ℝ) (1/3) := by
  constructor
  · intro hx
    obtain ⟨ψ,hψ,h⟩ := hx.tendsto_subseq
    have hc := h.sub (hf.comp hψ.tendsto_atTop)
    simp only [Function.comp_def, sub_sub_cancel, sub_zero] at hc
    exact isClosed_Icc.mem_of_tendsto hc (Eventually.of_forall fun i =>
      coefficient_mem (hb (ψ i)).1 (hb (ψ i)).2)
  · intro hx
    obtain ⟨ψ,hψ,h⟩ := (coefficient_cluster hb hx).tendsto_subseq
    have hl := (hf.comp hψ.tendsto_atTop).add h
    simp only [Function.comp_def, sub_add_cancel, zero_add] at hl
    exact MapClusterPt.of_comp hψ.tendsto_atTop hl.mapClusterPt

theorem coefficient_not_tendsto (hb : ∀ d, 2^d * 3^(B d) ≤ 3^d ∧ 3^d < 2^d * 3^(B d+1))
    (x : ℝ) : ¬ Tendsto (fun d => min (rho d (B d)) (4 - rho d (B d)) / 6) atTop (𝓝 x) := by
  intro h
  have eq (y : ℝ) (hy : y ∈ Icc (1/6 : ℝ) (1/3)) : y = x := by
    obtain ⟨ψ,hψ,hlim⟩ := (coefficient_cluster hb hy).tendsto_subseq
    exact tendsto_nhds_unique hlim (h.comp hψ.tendsto_atTop)
  have := (eq (1/6) (by norm_num)).trans (eq (1/3) (by norm_num)).symm
  norm_num at this

end MasterThesis.Simplex
