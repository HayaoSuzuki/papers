module
public import ChapterOne.Section1_3.«1_4».Direct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! Rows starting at 11 or higher avoid 2,3,5,7. Multiplication by
5^e puts a copy in its own valuation class. Only e=0,d are reserved. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Density.Rescale
open Finset Filter Topology

variable {n d m a i e : ℕ} {A : Set ℕ}

lemma hole_mem : a ∈ holes A n ↔ (0 < a ∧ a ≤ n) ∧ a ∉ A := by
  classical
  simp only [holes,mem_filter,mem_Ioc]

def zone (n d : ℕ) : Set ℕ := {x | Nat.Coprime 6 x ∧ n < 2^d*x ∧
  x.factorization 7 = 0 ∧ x.factorization 5 ≠ 0 ∧ x.factorization 5 ≠ d}

lemma avoidS (ha : a ∈ S n d m) (hi : i ≤ d) : y d m a i ∉ zone n d := by
  rintro ⟨c,_,h7,h5,ne⟩
  have h3 := Nat.factorization_eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left (by decide : 3 ∣ 6) c))
  match m with
  | 0 =>
    simp [val ha,p0,p1,absent ha Nat.prime_five (by decide)] at h3 ne
    omega
  | 1 =>
    have f : 5 ∣ modulus 1 := by rw [modulus,ite_eq_right (by decide),p1]; decide
    simp [val ha,p1,p2,absent ha Nat.prime_five f] at h7 ne
    omega
  | m+2 =>
    have f : 5 ∣ modulus (m+2) := by
      rw [modulus,ite_eq_right (by omega),Nat.prime_five.dvd_primorial_iff,← p1]
      exact inc.monotone (by omega)
    have h : 5 < p (m+2) := p1 ▸ inc (show 1 < m+2 by omega)
    have h' := h.trans (inc (Nat.lt_succ_self _))
    simp [val ha,absent ha Nat.prime_five f,h.ne',h'.ne'] at h5

lemma avoidZ (ha : a ∈ Z n d) (i : ℕ) : z d a i ∉ zone n d := by
  intro h
  apply h.2.2.2.1
  simp [zVal ha,zAbsent ha Nat.prime_five (by decide)]

def point (d e m a i : ℕ) := 5^e * y d (m+3) a i

lemma info (ha : a ∈ S (n / 5^e) d (m+3)) (hi : i ≤ d) (he : e ≠ 0) (hne : e ≠ d) :
    let x := point d e m a i
    (0 < x ∧ x ≤ n) ∧ x ∈ zone n d ∧ x.factorization 5 = e := by
  obtain ⟨lo,up⟩ := bounds ha hi
  have pos : 0 < y d (m+3) a i := Nat.pos_of_ne_zero (by
    intro h; rw [h,mul_zero] at lo; omega)
  have large : 7 < p (m+3) := p2 ▸ inc (show 2 < m+3 by omega)
  have large' := large.trans (inc (Nat.lt_succ_self _))
  have free (r : ℕ) (hr : r.Prime) (le : r ≤ 7) :
      Nat.Coprime r (y d (m+3) a i) := by
    have dv : r ∣ modulus (m+3) := by
      rw [modulus,ite_eq_right (by omega),hr.dvd_primorial_iff]
      exact le.trans large.le
    exact (((Nat.coprime_primes hr (prime _)).mpr (le.trans_lt large).ne).pow_right _
      |>.mul_right (((Nat.coprime_primes hr (prime _)).mpr (le.trans_lt large').ne).pow_right _)
      ).mul_right (Nat.Coprime.of_dvd_left dv (smem ha).2.2)
  have c6 : Nat.Coprime 6 (point d e m a i) :=
    ((show Nat.Coprime 6 5 by decide).pow_right _).mul_right
      (Nat.coprime_mul_iff_left.mpr ⟨free 2 Nat.prime_two (by decide), free 3 Nat.prime_three (by decide)⟩)
  have c7 : Nat.Coprime 7 (point d e m a i) :=
    ((show Nat.Coprime 7 5 by decide).pow_right _).mul_right (free 7 Nat.prime_seven le_rfl)
  have v : (point d e m a i).factorization 5 = e := by
    rw [point,Nat.factorization_mul (by positivity) pos.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_five,Nat.factorization_eq_zero_of_not_dvd
        (Nat.prime_five.coprime_iff_not_dvd.mp (free 5 Nat.prime_five (by decide))),add_zero]
  refine ⟨⟨mul_pos (by positivity) pos,?_⟩,⟨c6,?_,Nat.factorization_eq_zero_of_not_dvd
    (Nat.prime_seven.coprime_iff_not_dvd.mp c7),by rw [v]; exact he,by rw [v]; exact hne⟩,v⟩
  · rw [point,mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp up
  · rw [point,mul_left_comm, mul_comm (5^e)]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp lo

def copies (n d E M : ℕ) :=
  ∑ e ∈ range E \ {0,d}, ∑ m ∈ range M, #(S (n/5^e) d (m+3))

lemma pack (hd : 2 ≤ d) (hf : GPFree A (d+1)) (n E M : ℕ) :
    #(holes (A ∪ zone n d) n) + copies n d E M ≤ #(holes A n) := by
  classical
  let P := (range E \ {0,d}).sigma fun e => (range M).sigma fun m => S (n/5^e) d (m+3)
  have mem (x : ↥P) : x.val.2.2 ∈ S (n / 5^x.val.1) d (x.val.2.1+3) :=
    (mem_sigma.mp (mem_sigma.mp x.property).2).2
  have pick (x : ↥P) : ∃ i ≤ d, point d x.val.1 x.val.2.1 x.val.2.2 i ∉ A := by
    obtain ⟨i,hi,h⟩ := missingRatio hf (mul_pos (by positivity : 0 < 5^x.val.1) (spos (mem x)))
      (prime (x.val.2.1+3)).pos (inc (Nat.lt_succ_self _))
    exact ⟨i,hi,by unfold point y; rw [mul_left_comm]; exact h⟩
  choose f hi hm using pick
  let v (x : ↥P) := point d x.val.1 x.val.2.1 x.val.2.2 (f x)
  have spec (x : ↥P) : (0 < v x ∧ v x ≤ n) ∧ v x ∈ zone n d ∧ (v x).factorization 5 = x.val.1 := by
    have hx := (mem_sdiff.mp (mem_sigma.mp x.property).1).2
    simp only [mem_insert,mem_singleton,not_or] at hx
    exact info (mem x) (hi x) hx.1 hx.2
  let B := holes A n \ holes (A ∪ zone n d) n
  have out (x : ↥P) : v x ∈ B := mem_sdiff.mpr
    ⟨hole_mem.mpr ⟨(spec x).1,hm x⟩, fun h =>
      (hole_mem.mp h).2 (Or.inr (spec x).2.1)⟩
  let g : ↥P → ↥B := fun x => ⟨_,out x⟩
  have inj : Function.Injective g := by
    intro x z h
    have eq : v x = v z := congrArg Subtype.val h
    have ex := (spec x).2.2
    rw [eq,(spec z).2.2] at ex
    have hx := mem x
    have hz := mem z
    unfold v point at eq
    rw [ex] at eq hz
    have t := Nat.eq_of_mul_eq_mul_left (by positivity) eq
    refine Subtype.ext (Sigma.ext ex.symm (heq_of_eq ?_))
    rcases lt_trichotomy x.val.2.1 z.val.2.1 with lt|em|gt
    · exact (different (by omega) (by omega) hx hz (hi x) (hi z) t).elim
    · rw [em] at hx t
      exact Sigma.ext em (heq_of_eq (same hx hz (hi x) (hi z) t))
    · exact (different (by omega) (by omega) hz hx (hi z) (hi x) t.symm).elim
  have sub : holes (A ∪ zone n d) n ⊆ holes A n := by
    intro t ht
    exact hole_mem.mpr ⟨(hole_mem.mp ht).1,fun h => (hole_mem.mp ht).2 (Or.inl h)⟩
  have h : copies n d E M ≤ #B := by
    simpa only [Fintype.card_coe,P,card_sigma,copies] using Fintype.card_le_of_injective g inj
  unfold B at h
  rw [card_sdiff_of_subset sub] at h
  have := card_le_card sub
  omega

def factor (d E : ℕ) := ∑ e ∈ range E \ {0,d}, (1:ℝ) / 5^e

def gain (d : ℕ) := (1/4 - (1:ℝ)/5^d) * ∑' m, row d (m+3)

lemma factor_limit (hd : 2 ≤ d) :
    Tendsto (factor d) atTop (𝓝 (1/4 - (1:ℝ)/5^d)) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5⁻¹)
    (by norm_num)).tendsto_sum_nat
  have eq : (1-(5:ℝ)⁻¹)⁻¹ - (1 + 1/5^d) = 1/4 - 1/5^d := by ring
  rw [← eq]
  apply (h.sub_const (1 + 1/5^d)).congr'
  filter_upwards [eventually_gt_atTop d] with E hE
  have sub : ({0,d} : Finset ℕ) ⊆ range E := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have t := sum_sdiff sub (f := fun e => (1:ℝ)/5^e)
  simp only [sum_insert (show 0 ∉ ({d} : Finset ℕ) by simp; omega),
    sum_singleton,pow_zero,div_one] at t
  simp only [factor,inv_pow,one_div] at t ⊢
  exact sub_eq_of_eq_add t.symm

lemma gain_pos (hd : 2 ≤ d) : 0 < gain d := by
  refine mul_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) ?_)) ?_
  · exact lt_of_lt_of_le (by norm_num : (4:ℝ) < 5^2) (pow_le_pow_right₀ (by norm_num) hd)
  apply ((summable_nat_add_iff 3).mpr (row_summable hd)).tsum_pos (fun i => row_nonneg d _) 0
  rw [show 0+3 = 1+2 by decide,row_formula]
  have hp := (prime (1+2)).pos
  have hq := (prime (1+3)).pos
  have hu := (stops (1+2)).2.1
  change p (1+4) ≤ 2*p (1+2) at hu
  have ht := primorial_pos (p (1+2))
  refine mul_pos (div_pos (by exact_mod_cast Nat.totient_pos.mpr ht) (by positivity))
    (add_pos_of_pos_of_nonneg (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ (by exact_mod_cast inc (show 1+3 < 1+4 by decide)) (by positivity)
        (by omega)))) (div_nonneg (sub_nonneg.mpr ?_) (by positivity)))
  have hr := (prime (1+4)).pos
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _)

lemma copies_limit (d E M : ℕ) :
    Tendsto (fun n : ℕ => (copies n d E M : ℝ) / n) atTop
      (𝓝 (factor d E * ∑ m ∈ range M, row d (m+3))) := by
  unfold copies factor
  rw [sum_mul]
  simp only [Nat.cast_sum,div_eq_mul_inv,sum_mul,mul_sum]
  simp only [← div_eq_mul_inv]
  apply tendsto_finsetSum
  intro e _
  apply tendsto_finsetSum
  intro m _
  have h : Tendsto (fun n : ℕ => n / 5^e) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b*5^e)] with n hn
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hn
  have t := (quotientLimit (5^e) (by positivity)).mul ((rowLimit d (m+3)).comp h)
  rw [Nat.cast_pow,Nat.cast_ofNat] at t
  apply t.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  have hne : (↑(n / 5^e) : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm,mul_comm (n:ℝ),mul_div_mul_left _ _ hne]

theorem transfer (hd : 2 ≤ d) (hf : GPFree A (d+1)) {f : ℕ → ℕ} {x : ℝ}
    (lim : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 x))
    (bound : ∀ n, f n ≤ #(holes (A ∪ zone n d) n)) :
    upperDensity A + gain d ≤ 1 - x := by
  classical
  have h := (factor_limit hd).mul
    ((summable_nat_add_iff 3).mpr (row_summable hd)).hasSum.tendsto_sum_nat
  refine le_of_tendsto' (h.const_add (upperDensity A)) ?_
  intro M
  rw [← le_sub_iff_add_le,sub_sub]
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub (lim.add (copies_limit d M M))
  rw [← t.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) t.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not, Nat.card_Ioc, Nat.sub_zero]
  have hp := Nat.add_le_add_left ((Nat.add_le_add_right (bound n) _).trans
    (pack hd hf n M M)) (countA A n)
  rw [hc] at hp
  rw [le_sub_iff_add_le,← add_div,← add_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hp

private lemma p4 : p 4 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
private lemma p5 : p 5 = 17 := Nat.nth_count (by decide : Nat.Prime 17)

/-- At n=4225 the excluded exponent e=d would count 3025 twice. -/
theorem exponent_collision :
    121 ∈ S 4225 2 0 ∧ 1 ∈ S (4225 / 5^2) 2 3 ∧
    y 2 0 121 2 = 5^2 * y 2 3 1 0 := by
  norm_num [S,excluded,modulus,stop,y,p0,p1,p2,p3,p4,p5]
  decide +kernel

/-- At n=605 the preceding row (ratio 11/7), dilated by 5, shares 385 with S₄. -/
theorem row_collision :
    11 ∈ S 605 2 1 ∧ 1 ∈ S (605 / 5) 2 2 ∧
    y 2 1 11 1 = 5 * y 2 2 1 1 := by
  norm_num [S,excluded,modulus,stop,y,p0,p1,p2,p3,p4]
  decide +kernel

end MasterThesis.Density.Rescale
