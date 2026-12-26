module

public import ChapterTwo.OptimalCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.LocalMaximum

open Finset MasterThesis.OptimalCuts

variable {ι κ : Type*}

private lemma sum_div (S : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ S, f i) / a = ∑ i ∈ S, f i / a := by
  simp only [div_eq_mul_inv, sum_mul]

/-- One-sided finite minimax. The coordinates may include all the old
vertices and all the independent sets in the same application. -/
theorem minimax (S : Finset ι) (C : Finset κ) (hS : S.Nonempty)
    (r : κ → ι → ℝ)
    (bound : ∀ μ : ι → ℝ, (∀ i ∈ S, 0 ≤ μ i) → (∑ i ∈ S, μ i) = 1 →
      ∃ c ∈ C, (∑ i ∈ S, μ i * r c i) ≤ 0) :
    ∃ p : κ → ℝ, (∀ c ∈ C, 0 ≤ p c) ∧ (∑ c ∈ C, p c) = 1 ∧
      ∀ i ∈ S, (∑ c ∈ C, p c * r c i) ≤ 0 := by
  classical
  let rows : κ ⊕ ι → ι → ℝ := Sum.elim r (fun j i => if i = j then 1 else 0)
  have obstruct : ¬ ∃ w : ι → ℝ, ∀ u ∈ C.disjSum S, 0 < ∑ i ∈ S, w i * rows u i := by
    rintro ⟨w,hw⟩
    have pos : ∀ i ∈ S, 0 < w i := by
      intro i hi
      simpa [rows, mul_ite, hi] using hw (Sum.inr i) (inr_mem_disjSum.mpr hi)
    have total := sum_pos pos hS
    obtain ⟨c,hc,le⟩ := bound (fun i => w i / ∑ j ∈ S, w j)
      (fun i hi => (div_pos (pos i hi) total).le)
      (by rw [← sum_div, div_self total.ne'])
    simp only [div_mul_eq_mul_div, ← sum_div] at le
    exact (div_pos (hw (Sum.inl c) (inl_mem_disjSum.mpr hc)) total).not_ge le
  obtain ⟨p,hp,sp,z⟩ := mixture S (C.disjSum S) rows obstruct
  rw [sum_disjSum] at sp
  have pos (c) (hc : c ∈ C) := hp (Sum.inl c) (inl_mem_disjSum.mpr hc)
  have col (i) (hi : i ∈ S) :
      (∑ c ∈ C, p (Sum.inl c) * r c i) + p (Sum.inr i) = 0 := by
    simpa [sum_disjSum, rows, mul_ite, hi] using z i hi
  have total : 0 < ∑ c ∈ C, p (Sum.inl c) := by
    rcases (sum_nonneg pos).eq_or_lt with e | e
    · have none := (sum_eq_zero_iff_of_nonneg pos).mp e.symm
      have empty (i) (hi : i ∈ S) : p (Sum.inr i) = 0 := by
        have h := col i hi
        rw [sum_eq_zero (fun c hc => by rw [none c hc, zero_mul]), zero_add] at h
        exact h
      rw [← e, sum_eq_zero empty] at sp
      norm_num at sp
    exact e
  refine ⟨fun c => p (Sum.inl c) / (∑ d ∈ C, p (Sum.inl d)),
    fun c hc => div_nonneg (pos c hc) total.le,
    by rw [← sum_div, div_self total.ne'], ?_⟩
  intro i hi
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith only [col i hi, hp (Sum.inr i) (inr_mem_disjSum.mpr hi)]) total.le

/-- At a local maximum, the small-mass bound on the extension costs
produces one distribution that controls every individual increment. -/
theorem simultaneous (S : Finset ι) (C D : Finset κ) (hS : S.Nonempty)
    (f : κ → ℝ) (r : κ → ι → ℝ) (B : ℝ)
    (lower : ∀ c ∈ C, B ≤ f c)
    (active : ∀ c, c ∈ D ↔ c ∈ C ∧ f c = B)
    (localMax : ∀ μ : ι → ℝ, (∀ i ∈ S, 0 ≤ μ i) → (∑ i ∈ S, μ i) = 1 →
      Small (fun s => ∃ c ∈ C, f c + s * (∑ i ∈ S, μ i * r c i) ≤ (1+s)^2*B)) :
    ∃ p : κ → ℝ, (∀ c ∈ D, 0 ≤ p c) ∧ (∑ c ∈ D, p c) = 1 ∧
      ∀ i ∈ S, (∑ c ∈ D, p c * r c i) ≤ 2*B := by
  let R := fun c i => r c i - 2*B
  have bound (μ : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ μ i) (hm : (∑ i ∈ S, μ i) = 1) :
      ∃ c ∈ D, (∑ i ∈ S, μ i * R c i) ≤ 0 := by
    by_contra bad
    have pos (c) (hc : c ∈ C) (he : f c - B = 0) :
        0 < (∑ i ∈ S, μ i * r c i) - 2*B := by
      have h := lt_of_not_ge (fun h => bad ⟨c, (active c).mpr ⟨hc,sub_eq_zero.mp he⟩,h⟩)
      simpa only [R,mul_sub,sum_sub_distrib, ← sum_mul,hm,one_mul] using h
    obtain ⟨a,ha,h⟩ := small_all C (fun c s =>
        0 < f c - B + s*((∑ i ∈ S, μ i * r c i) - 2*B) + s^2*(-B))
      (fun c hc => small_quad (sub_nonneg.mpr (lower c hc)) (pos c hc))
    obtain ⟨b,hb,g⟩ := localMax μ hp hm
    obtain ⟨s,hs,lt⟩ := exists_between (lt_min ha hb)
    obtain ⟨c,hc,le⟩ := g s hs (lt_min_iff.mp lt).2
    linarith only [h s hs (lt_min_iff.mp lt).1 c hc,le]
  obtain ⟨p,hp,sp,cols⟩ := minimax S D hS R bound
  refine ⟨p,hp,sp,fun i hi => ?_⟩
  simpa only [R,mul_sub,sum_sub_distrib, ← sum_mul,sp,one_mul,sub_nonpos] using cols i hi

/-- The finite-mass version applies near the supremum, with no
assumption of attainment. -/
theorem uniform_bound (S : Finset ι) (C : Finset κ) (hS : S.Nonempty)
    (f : κ → ℝ) (r : κ → ι → ℝ) (s U : ℝ)
    (bound : ∀ μ : ι → ℝ, (∀ i ∈ S, 0 ≤ μ i) → (∑ i ∈ S, μ i) = 1 →
      ∃ c ∈ C, f c + s * (∑ i ∈ S, μ i * r c i) ≤ U) :
    ∃ p : κ → ℝ, (∀ c ∈ C, 0 ≤ p c) ∧ (∑ c ∈ C, p c) = 1 ∧
      ∀ i ∈ S, (∑ c ∈ C, p c * f c) + s * (∑ c ∈ C, p c * r c i) ≤ U := by
  let R := fun c i => f c + s * r c i - U
  have h (μ : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ μ i) (hm : (∑ i ∈ S, μ i) = 1) :
      ∃ c ∈ C, (∑ i ∈ S, μ i * R c i) ≤ 0 := by
    obtain ⟨c,hc,le⟩ := bound μ hp hm
    refine ⟨c,hc,?_⟩
    simpa only [R,mul_add,mul_sub,mul_left_comm _ s,sum_add_distrib,
      sum_sub_distrib, ← sum_mul, ← mul_sum,hm,one_mul,sub_nonpos]
      using le
  obtain ⟨p,hp,sp,g⟩ := minimax S C hS R h
  refine ⟨p,hp,sp,fun i hi => ?_⟩
  simpa only [R,mul_add,mul_sub,mul_left_comm _ s,sum_add_distrib,
    sum_sub_distrib, ← sum_mul, ← mul_sum,sp,one_mul,sub_nonpos] using g i hi

/-- Every old coordinate is tight in the common upper bound, by
the identity for the derivative averaged over the old vertices. -/
theorem old_coordinates (S : Finset ι) (C : Finset κ) (x : ι → ℝ)
    (p : κ → ℝ) (r : κ → ι → ℝ) (B : ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (mass : ∑ i ∈ S, x i = 1)
    (sp : ∑ c ∈ C, p c = 1)
    (row : ∀ c ∈ C, (∑ i ∈ S, x i * r c i) = 2*B)
    (col : ∀ i ∈ S, (∑ c ∈ C, p c * r c i) ≤ 2*B) :
    ∀ i ∈ S, (∑ c ∈ C, p c * r c i) = 2*B := by
  have swap : (∑ i ∈ S, x i * ∑ c ∈ C, p c * r c i) = 2*B := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (x _) (p _), ← mul_sum]
    rw [sum_congr rfl (fun c hc => congrArg (p c * ·) (row c hc)),
      ← sum_mul,sp,one_mul]
  have zero : (∑ i ∈ S, x i * (2*B - ∑ c ∈ C, p c * r c i)) = 0 := by
    simp only [mul_sub,sum_sub_distrib, ← sum_mul,mass,one_mul,swap,sub_self]
  intro i hi
  have z := (sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (hx j hj).le (sub_nonneg.mpr (col j hj)))).mp zero i hi
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (hx i hi).ne')).symm

theorem near_supremum {B β s L f : ℝ} (hs : 0 < s) (hb : B ≤ β)
    (choice : β * s^2 = β - B) (lower : B ≤ f) (avg : 2*f ≤ L)
    (bound : f+s*L ≤ (1+s)^2*β) :
    f ≤ β+(β-B) ∧ L ≤ 2*β+2*β*s := by
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 1+2*s by positivity)
    linarith only [choice,bound,mul_le_mul_of_nonneg_left avg hs.le,
      mul_le_mul_of_nonneg_left hb hs.le]
  · apply le_of_mul_le_mul_left _ hs
    linarith only [choice,bound,lower]

theorem strict_gain {B M : ℝ} (hb : 0 ≤ B) (gap : 2*B < M) :
    let s := (M-2*B)/M
    0 < s ∧ (B+s*M)/(1+s)^2 = B + (M-2*B)^2/(4*(M-B)) := by
  have hm : 0 < M := by linarith
  have h : 0 < M-B := by linarith
  dsimp only
  constructor
  · exact div_pos (sub_pos.mpr gap) hm
  have eq : 1+(M-2*B)/M = 2*(M-B)/M := by field_simp; ring
  rw [eq]
  field_simp
  ring

/-- Reweight each optimal coloring by its first derivative in the
direction under consideration. The two inputs d and f are the linear
and quadratic terms of that coloring, respectively. -/
theorem tilt (C : Finset κ) (p d f : κ → ℝ) {B K a ℓ k H : ℝ}
    (hp : ∀ c ∈ C, 0 ≤ p c) (sp : ∑ c ∈ C, p c = 1)
    (mean : (∑ c ∈ C, p c * d c) = 0)
    (penalty : (∑ c ∈ C, p c * f c) - K * (∑ c ∈ C, p c * d c^2) ≤ -a*H)
    (small : ℓ < 1) (linear : ∀ c ∈ C, |K * d c| ≤ ℓ)
    (quad : ∀ c ∈ C, |f c| ≤ k * H / 2) :
    let q := fun c => p c * (1-K*d c)
    (∀ c ∈ C, 0 ≤ q c) ∧ (∑ c ∈ C, q c) = 1 ∧
      (∑ c ∈ C, q c * (B + d c + f c)) ≤ B - (a-k*ℓ/2)*H := by
  dsimp only
  have sum : (∑ c ∈ C, p c * (1-K*d c)) = 1 := by
    simp only [mul_sub,mul_one,mul_left_comm (p _) K,sum_sub_distrib, ← mul_sum,
      sp,mean,mul_zero,sub_zero]
  refine ⟨fun c hc => mul_nonneg (hp c hc) (sub_nonneg.mpr
    ((le_abs_self _).trans ((linear c hc).trans small.le))),sum,?_⟩
  have row (c) (hc : c ∈ C) :
      p c * (1-K*d c) * (B + d c + f c) ≤
      p c * (1-K*d c) * B + p c * d c + p c * f c -
        K * (p c * d c^2) + p c * (ℓ*(k*H/2)) := by
    have r : -(K*d c * f c) ≤ ℓ*(k*H/2) := by
      apply (neg_le_abs _).trans
      rw [abs_mul]
      exact mul_le_mul (linear c hc) (quad c hc) (abs_nonneg _)
        ((abs_nonneg _).trans (linear c hc))
    linarith only [mul_le_mul_of_nonneg_left r (hp c hc)]
  have result := sum_le_sum row
  simp only [sum_add_distrib,sum_sub_distrib, ← sum_mul, ← mul_sum,sum,mean,sp] at result
  linarith only [result,penalty]

/-- Scalar part of the estimate after the good classes have been
recovered. H is the squared norm of the change of normalized weights
and D is the deviation of the input graph. -/
theorem recovery {B b r H E D : ℝ}
    (hr : 0 ≤ r) (h : r ≤ 2/1000000) (hb : B ≤ 1/25)
    (hh : 0 ≤ H) (he : 0 ≤ E)
    (dev : D ≤ 2*H + 8*r^2 + E + r)
    (cost : b ≤ (1-r)^2 * (B - 7/1000*H) - 19/100*E + r*(2*B-1/1000)) :
    b ≤ B - D / 1250 := by
  have hsq : (1-r)^2 ≥ (99/100 : ℝ) := by linarith only [h,sq_nonneg r]
  have small := mul_le_mul_of_nonneg_right h hr
  linarith only [cost,dev,he,hr,hh,small,mul_le_mul_of_nonneg_right hb (sq_nonneg r),
    mul_le_mul_of_nonneg_right hsq hh]

/-- A uniform loss against the good classes survives the change of
distribution and the extra cost at other vertices outside these classes. -/
theorem exceptional {B ℓ ρ δ : ℝ} (hb : B ≤ 1/25)
    (h : 0 ≤ ℓ) (l : ℓ ≤ 2/1000) (p : ρ ≤ 1/1000000) (d : 12/10000 ≤ δ) :
    (1+ℓ)*(2*B-δ+39*ρ)+2*ρ ≤ 2*B-1/1000 := by
  have k : 2*B-δ+39*ρ ≤ 79/1000 := by linarith
  linarith only [mul_le_mul_of_nonneg_left k h,l,p,d]

end MasterThesis.LocalMaximum
