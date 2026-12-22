module
public import ChapterOne.Section1_3.«1_4».Vertical
public import ChapterOne.Simplex.PackingTransfer
public import ChapterOne.Simplex.DensityGlue
public import ChapterOne.Smooth.Support
import Mathlib.Tactic.Positivity

/-! Ratios p_m/p_(m-1) for m ≥ 4 have only terms coprime to 6 above n/2^d.
Restoring those terms leaves the two-axis packing valid. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Density Filter Topology PrimeSupport

variable {n d a m : ℕ} {A : Set ℕ}

private lemma coprime_six (ha : a ∈ S n d (m+1)) (i : ℕ) :
    Nat.Coprime 6 (y d (m+1) a i) := by
  have cp (j : ℕ) : Nat.Coprime 6 (p (j+1)) := by
    have gt : 3 < p (j+1) := p0 ▸ inc (Nat.zero_lt_succ _)
    apply ((prime _).coprime_iff_not_dvd.mpr ?_).symm
    rw [show 6 = 2*3 by decide]
    exact fun h => ((prime _).dvd_mul.mp h).elim
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (Nat.not_dvd_of_pos_of_lt (by decide) gt)
  have h : 6 ∣ modulus (m+1) := by
    rw [modulus,ite_eq_right (Nat.succ_ne_zero _)]
    exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.prime_two.dvd_primorial_iff.mpr (by have := pmin (m+1); omega))
      (Nat.prime_three.dvd_primorial_iff.mpr (pmin _))
  exact ((cp m).pow_right _ |>.mul_right ((cp (m+1)).pow_right _)).mul_right
    (Nat.Coprime.of_dvd_left h (smem ha).2.2)

private lemma augmented_axes (hf : GPFree A (d+1)) (n : ℕ) :
    AvoidsAxes (augment 6 A d n) d := by
  intro a r ha hr
  have su : Smooth 6 1 := fun _ hp h => (hp.not_dvd_one h).elim
  have sr : Smooth 6 r := fun _ _ h => h.trans (by rcases hr with rfl|rfl <;> decide)
  obtain ⟨i,hi,miss⟩ := free_augment hf n a 1 r ha (by decide) (by omega) su sr
  exact ⟨i,hi,by simpa only [one_pow,one_mul,mul_one,mul_comm] using miss⟩

theorem restored_rows (hd : 2 ≤ d) (hf : GPFree A (d+1)) (n M : ℕ) :
    #(holes (augment 6 A d n) n) + ∑ m ∈ range M, #(S n d (m+1)) ≤
      #(holes (A ∪ Rescale.zone n d) n) := by
  classical
  let C := augment 6 A d n
  let P := (range M).sigma fun m => S n d (m+1)
  have mem (x : ↥P) : x.val.2 ∈ S n d (x.val.1+1) := (mem_sigma.mp x.property).2
  have pick (x : ↥P) : ∃ i ≤ d, y d (x.val.1+1) x.val.2 i ∉ A :=
    missingRatio hf (spos (mem x)) (prime _).pos (inc (Nat.lt_succ_self _))
  choose f hi hm using pick
  let v (x : ↥P) := y d (x.val.1+1) x.val.2 (f x)
  have out (x : ↥P) : v x ∈ holes (A ∪ Rescale.zone n d) n \ holes C n := by
    obtain ⟨lo,up⟩ := bounds (mem x) (hi x)
    have hv : 0 < v x := Nat.pos_of_ne_zero fun e => by
      change n < 2^d*v x at lo
      rw [e,mul_zero] at lo
      omega
    have hr : v x ∈ Ioc 0 n := mem_Ioc.mpr ⟨hv,up⟩
    have hc : v x ∈ C := mem_filter.mpr ⟨hr,Or.inr ⟨coprime_six (mem x) _,lo⟩⟩
    exact mem_sdiff.mpr ⟨Vertical.hole_mem.mpr ⟨⟨hv,up⟩,fun h => h.elim (hm x) (Rescale.avoidS (mem x) (hi x))⟩,fun h => (Vertical.hole_mem.mp h).2 hc⟩
  let g : ↥P → ↥(holes (A ∪ Rescale.zone n d) n \ holes C n) := fun x => ⟨_,out x⟩
  have inj : Function.Injective g := by
    intro x z h
    have e : v x = v z := congrArg Subtype.val h
    have hx := mem x
    have hz := mem z
    unfold v at e
    rcases lt_trichotomy x.val.1 z.val.1 with lt|eq|gt
    · exact (different (by omega) (Nat.succ_lt_succ lt) hx hz (hi x) (hi z) e).elim
    · rw [eq] at hx e
      exact Subtype.ext (Sigma.ext eq (heq_of_eq (same hx hz (hi x) (hi z) e)))
    · exact (different (by omega) (Nat.succ_lt_succ gt) hz hx (hi z) (hi x) e.symm).elim
  have sub : holes C n ⊆ holes (A ∪ Rescale.zone n d) n := by
    intro x hx
    obtain ⟨h,miss⟩ := Vertical.hole_mem.mp hx
    exact Vertical.hole_mem.mpr ⟨h,fun ha => miss (mem_filter.mpr ⟨mem_Ioc.mpr h,
      ha.imp_right (fun hx => ⟨hx.1,hx.2.1⟩)⟩)⟩
  have h : #P ≤ #(holes (A ∪ Rescale.zone n d) n \ holes C n) := by simpa using Fintype.card_le_of_injective g inj
  rw [card_sdiff_of_subset sub,show #P = _ from card_sigma _ _] at h
  have := card_le_card sub
  change #(holes C n) + _ ≤ _
  omega

theorem axes_and_rows (hd : 2 ≤ d) (hf : GPFree A (d+1)) (n M : ℕ) :
    (∑ u ∈ seeds 6 0 n, F d (index d) (n/u)) +
      ∑ m ∈ range M, #(S n d (m+1)) ≤ #(holes (A ∪ Rescale.zone n d) n) :=
  (Nat.add_le_add_right (packing_holes_axes hd (index_spec d).1 (index_spec d).2
    (augmented_axes hf n) n) _).trans (restored_rows hd hf n M)

def axesBound (d : ℕ) := 1 - (defect d (index d) + ∑' i, row d (i+1))

theorem axes_upper (hd : 2 ≤ d) :
    alpha (d+1) ≤ axesBound d - Rescale.gain d ∧ axesBound d < 1 - defect d (index d) := by
  have hs := (summable_nat_add_iff 1).mpr (row_summable hd)
  constructor
  · apply alpha_le_of_forall (Nat.succ_pos d)
    intro A hf
    rw [le_sub_iff_add_le]
    have limit := hs.hasSum.tendsto_sum_nat
    refine ge_of_tendsto' ((tendsto_const_nhds (x := (1:ℝ))).sub
      (limit.const_add (defect d (index d)))) ?_
    intro M
    have hy : Tendsto (fun n : ℕ => ∑ i ∈ range M, (#(S n d (i+1)) : ℝ) / n)
        atTop (𝓝 (∑ i ∈ range M, row d (i+1))) :=
      tendsto_finsetSum _ (fun i _ => rowLimit d _)
    refine Rescale.transfer hd hf ?_ (fun n => axes_and_rows hd hf n M)
    simpa only [Nat.cast_add,Nat.cast_sum,div_eq_mul_inv,add_mul,sum_mul] using
      (packingLimit d (index d)).add hy
  · rw [axesBound,← sub_sub]
    apply sub_lt_self
    apply hs.tsum_pos (fun i => row_nonneg d _) 0
    rw [zero_add, second_row]
    exact mul_pos (by norm_num : (0:ℝ) < 4/15) (sub_pos.mpr
      (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀
        (by norm_num) (by norm_num) (by omega))))

end MasterThesis.Simplex
