module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.OptimalCuts
open Finset

variable {ι κ : Type*}

section Separation

/-- Finite strict separation by elimination of one coordinate at a time.
The predicate P records the positive combinations of the original rows.
It need not be closed under multiplication by zero. -/
theorem separate (S : Finset ι) (A : Finset (ι → ℝ)) (P : (ι → ℝ) → Prop)
    (rows : ∀ u ∈ A, P u)
    (add : ∀ u v, P u → P v → ∀ a b : ℝ, 0 < a → 0 < b →
      P (fun j => a * u j + b * v j))
    (nz : ∀ u, P u → (∀ i ∈ S, u i = 0) → False) :
    ∃ w : ι → ℝ, ∀ u ∈ A, 0 < ∑ j ∈ S, w j * u j := by
  classical
  induction S using Finset.induction_on generalizing A P with
  | empty =>
    exact ⟨fun _ => 0, fun u hu => (nz u (rows u hu) (by simp)).elim⟩
  | @insert i S hi ih =>
    let L := A.filter (fun u => 0 < u i)
    let R := A.filter (fun u => u i < 0)
    let Z := A.filter (fun u => u i = 0)
    let combine (p : (ι → ℝ) × (ι → ℝ)) := fun j =>
      (-p.2 i) * p.1 j + p.1 i * p.2 j
    let T := Z ∪ ((L ×ˢ R).image combine)
    let Q := fun u => P u ∧ u i = 0
    have hT : ∀ u ∈ T, Q u := by
      intro u hu
      rcases mem_union.mp hu with h | h
      · exact ⟨rows u (mem_filter.mp h).1, (mem_filter.mp h).2⟩
      obtain ⟨⟨v,w⟩,hvw,rfl⟩ := mem_image.mp h
      obtain ⟨hv,hw⟩ := mem_product.mp hvw
      obtain ⟨hv,pv⟩ := mem_filter.mp hv
      obtain ⟨hw,pw⟩ := mem_filter.mp hw
      exact ⟨add v w (rows v hv) (rows w hw) _ _ (neg_pos.mpr pw) pv, by
        dsimp [combine]; ring⟩
    obtain ⟨w,hw⟩ := ih T Q hT
      (fun u v hu hv a b ha hb =>
        ⟨add u v hu.1 hv.1 a b ha hb, by simp [hu.2,hv.2]⟩)
      (fun u hu h => nz u hu.1 (by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hu.2
        · exact h _ hj))
    let f := fun u : ι → ℝ => ∑ j ∈ S, w j * u j
    let boundary := fun u : ι → ℝ => -f u / u i
    have ordered : ∀ u ∈ L, ∀ v ∈ R, boundary u < boundary v := by
      intro u hu v hv
      have hp := hw (combine (u,v)) (mem_union_right _ (mem_image_of_mem combine
        (mem_product.mpr ⟨hu,hv⟩)))
      have h : 0 < (-v i) * f u + u i * f v := by
        unfold f
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        convert hp using 1
        exact sum_congr rfl fun j _ => by dsimp [combine]; ring
      unfold boundary
      rw [div_lt_iff₀ (mem_filter.mp hu).2, div_mul_eq_mul_div,
        lt_div_iff_of_neg (mem_filter.mp hv).2]
      linarith only [h]
    obtain ⟨t,left,right⟩ := Finset.exists_between' (L.image boundary) (R.image boundary)
      (by
        intro x hx y hy
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        exact ordered u hu v hv)
    refine ⟨fun j => if j = i then t else w j, ?_⟩
    intro u hu
    rw [sum_insert hi]
    simp only [↓reduceIte]
    rw [show (∑ j ∈ S, (if j = i then t else w j) * u j) =
      f u from sum_congr rfl fun j hj => by
        simp [show j ≠ i from fun h => hi (h ▸ hj)]]
    rcases lt_trichotomy (u i) 0 with h | h | h
    · have hh := right (boundary u) (mem_image_of_mem boundary (mem_filter.mpr ⟨hu,h⟩))
      exact by linarith only [(lt_div_iff_of_neg h).mp hh]
    · rw [h,mul_zero,zero_add]
      exact hw u (mem_union_left _ (mem_filter.mpr ⟨hu,h⟩))
    · have hh := left (boundary u) (mem_image_of_mem boundary (mem_filter.mpr ⟨hu,h⟩))
      exact by linarith only [(div_lt_iff₀ h).mp hh]

/-- If no vector has strictly positive pairing with every row, a
probability distribution on the rows has mean zero. -/
theorem mixture (S : Finset ι) (C : Finset κ) (r : κ → ι → ℝ)
    (obstruct : ¬ ∃ w : ι → ℝ, ∀ c ∈ C, 0 < ∑ i ∈ S, w i * r c i) :
    ∃ p : κ → ℝ, (∀ c ∈ C, 0 ≤ p c) ∧ (∑ c ∈ C, p c) = 1 ∧
      ∀ i ∈ S, (∑ c ∈ C, p c * r c i) = 0 := by
  classical
  let P := fun u : ι → ℝ => ∃ p : κ → ℝ, (∀ c ∈ C, 0 ≤ p c) ∧
    0 < (∑ c ∈ C, p c) ∧ ∀ i ∈ S, (∑ c ∈ C, p c * r c i) = u i
  have rows : ∀ u ∈ C.image r, P u := by
    intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    refine ⟨fun d => if c = d then 1 else 0, ?_, ?_, ?_⟩
    · intro d _
      by_cases h : c = d <;> simp [h]
    · simp [hc]
    · intro i _
      simp [ite_mul,hc]
  have add : ∀ u v, P u → P v → ∀ a b : ℝ, 0 < a → 0 < b →
      P (fun j => a * u j + b * v j) := by
    rintro u v ⟨p,hp,sp,pu⟩ ⟨q,hq,sq,qv⟩ a b ha hb
    refine ⟨fun c => a * p c + b * q c, ?_, ?_, ?_⟩
    · exact fun c hc => add_nonneg (mul_nonneg ha.le (hp c hc)) (mul_nonneg hb.le (hq c hc))
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_pos (mul_pos ha sp) (mul_pos hb sq)
    · intro i hi
      simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, pu i hi, qv i hi]
  by_contra h
  have nz : ∀ u, P u → (∀ i ∈ S, u i = 0) → False := by
    rintro u ⟨p,hp,sp,pu⟩ hu
    apply h
    refine ⟨fun c => p c / (∑ d ∈ C, p d), fun c hc => div_nonneg (hp c hc) sp.le,
      ?_, ?_⟩
    · simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ sp.ne']
    · intro i hi
      simp only [div_eq_mul_inv, mul_right_comm _ (∑ d ∈ C, p d)⁻¹,
        ← sum_mul, pu i hi, hu i hi, zero_mul]
  obtain ⟨w,hw⟩ := separate S (C.image r) P rows add nz
  exact obstruct ⟨w, fun c hc => hw (r c) (mem_image_of_mem r hc)⟩

end Separation

section Perturbation

def Small (P : ℝ → Prop) : Prop := ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d → P t

theorem small_all (S : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ S, Small (P i)) : Small (fun t => ∀ i ∈ S, P i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨a,ha,p⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb,q⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro t ht lt j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact p t ht (lt_min_iff.mp lt).1
    · exact q t ht (lt_min_iff.mp lt).2 _ hj

theorem small_line {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Small (fun t => 0 < a + t * b) := by
  have pos : 0 < |b| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg b) one_pos
  refine ⟨a / (|b| + 1), div_pos ha pos, ?_⟩
  intro t ht lt
  linarith only [ht, (lt_div_iff₀ pos).mp lt,
    mul_le_mul_of_nonneg_left (neg_le_abs b) ht.le]

/-- A strict first-order gain is needed only at active constraints. -/
theorem small_quad {a b c : ℝ} (ha : 0 ≤ a) (hb : a = 0 → 0 < b) :
    Small (fun t => 0 < a + t * b + t^2 * c) := by
  rcases ha.eq_or_lt with h | h
  · obtain ⟨d,hd,p⟩ := small_line (hb h.symm) c
    refine ⟨d,hd,?_⟩
    intro t ht lt
    linarith only [h, mul_pos ht (p t ht lt)]
  obtain ⟨d,hd,p⟩ := small_line h (b-|c|)
  refine ⟨min d 1, lt_min hd one_pos, ?_⟩
  intro t ht lt
  obtain ⟨td,t1⟩ := lt_min_iff.mp lt
  have q : 0 ≤ t * (1-t) * |c| :=
    mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr t1.le)) (abs_nonneg _)
  linarith only [p t ht td, q, mul_le_mul_of_nonneg_left (neg_le_abs c) (sq_nonneg t)]

end Perturbation

section Stationarity

/-- For a cut, A is the symmetric indicator of the monochromatic edges. -/
def exposure (S : Finset ι) (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ S, x j * A i j

noncomputable def cost (S : Finset ι) (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ S, x i * exposure S A x i) / 2

theorem exchange (S : Finset ι) (A : ι → ι → ℝ) (x z : ι → ℝ)
    (sym : ∀ i ∈ S, ∀ j ∈ S, A i j = A j i) :
    (∑ i ∈ S, x i * exposure S A z i) = ∑ i ∈ S, z i * exposure S A x i := by
  simp only [exposure, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [sym i hi j hj]
  ring

theorem cost_shift (S : Finset ι) (A : ι → ι → ℝ) (x z : ι → ℝ) (t : ℝ)
    (sym : ∀ i ∈ S, ∀ j ∈ S, A i j = A j i) :
    cost S A (fun i => x i + t*z i) =
      cost S A x + t * (∑ i ∈ S, z i * exposure S A x i) + t^2 * cost S A z := by
  have h (i : ι) : exposure S A (fun j => x j + t*z j) i =
      exposure S A x i + t * exposure S A z i := by
    simp only [exposure, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  have row (i : ι) : (x i + t*z i) * exposure S A (fun j => x j + t*z j) i =
      x i * exposure S A x i + t * (x i * exposure S A z i) +
      t * (z i * exposure S A x i) + t^2 * (z i * exposure S A z i) := by
    rw [h]
    ring
  unfold cost
  simp only [row, sum_add_distrib, ← mul_sum, exchange S A x z sym]
  ring

/-- A positive point maximizing the minimum of finitely many symmetric
quadratic forms on the mass-one simplex admits a stationary distribution
on the minimizing forms. No differentiability of the minimum is required. -/
theorem stationary (S : Finset ι) (C D : Finset κ) (A : κ → ι → ι → ℝ)
    (x : ι → ℝ) (B : ℝ)
    (sym : ∀ c ∈ C, ∀ i ∈ S, ∀ j ∈ S, A c i j = A c j i)
    (hx : ∀ i ∈ S, 0 < x i) (mass : ∑ i ∈ S, x i = 1)
    (lower : ∀ c ∈ C, B ≤ cost S (A c) x)
    (active : ∀ c, c ∈ D ↔ c ∈ C ∧ cost S (A c) x = B)
    (maximal : ∀ y : ι → ℝ, (∀ i ∈ S, 0 < y i) → (∑ i ∈ S, y i) = 1 →
      ∃ c ∈ C, cost S (A c) y ≤ B) :
    ∃ p : κ → ℝ, (∀ c ∈ D, 0 ≤ p c) ∧ (∑ c ∈ D, p c) = 1 ∧
      ∀ i ∈ S, (∑ c ∈ D, p c * exposure S (A c) x i) = 2*B := by
  let r := fun c i => exposure S (A c) x i - 2*B
  have obstruct : ¬ ∃ w : ι → ℝ, ∀ c ∈ D, 0 < ∑ i ∈ S, w i * r c i := by
    rintro ⟨w,hw⟩
    let z := fun i => w i - (∑ j ∈ S, w j) * x i
    have total : ∑ i ∈ S, z i = 0 := by
      simp only [z,sum_sub_distrib, ← mul_sum,mass,mul_one,sub_self]
    have gain (c) (hc : c ∈ C) (heq : cost S (A c) x - B = 0) :
        0 < ∑ i ∈ S, z i * exposure S (A c) x i := by
      have hm : ∑ i ∈ S, x i * exposure S (A c) x i = 2*B := by
        unfold cost at heq
        linarith only [heq]
      have h := hw c ((active c).mpr ⟨hc,sub_eq_zero.mp heq⟩)
      simp only [r,mul_sub,sum_sub_distrib, ← sum_mul] at h
      simp only [z,sub_mul,mul_assoc,sum_sub_distrib, ← mul_sum,hm]
      exact h
    obtain ⟨a,ha,p⟩ := small_all S (fun i t => 0 < x i + t*z i)
      (fun i hi => small_line (hx i hi) _)
    obtain ⟨b,hb,q⟩ := small_all C (fun c t => 0 < cost S (A c) x - B +
        t * (∑ i ∈ S, z i * exposure S (A c) x i) + t^2 * cost S (A c) z)
      (fun c hc => small_quad (sub_nonneg.mpr (lower c hc)) (gain c hc))
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min ha hb)
    obtain ⟨ta,tb⟩ := lt_min_iff.mp ht'
    have mt : ∑ i ∈ S, (x i + t*z i) = 1 := by
      rw [sum_add_distrib, ← mul_sum,total,mass,mul_zero,add_zero]
    obtain ⟨c,hc,le⟩ := maximal _ (p t ht ta) mt
    rw [cost_shift S (A c) x z t (sym c hc)] at le
    linarith only [q t ht tb c hc,le]
  obtain ⟨p,hp,sp,hm⟩ := mixture S D r obstruct
  refine ⟨p,hp,sp,?_⟩
  intro i hi
  have h := hm i hi
  simp only [r,mul_sub,sum_sub_distrib, ← sum_mul,sp,one_mul] at h
  exact sub_eq_zero.mp h

end Stationarity

section Profiles

/-- Inactive forms have a strict margin. Active forms stay above the
bound in either direction if the slope vanishes and the curvature is
nonnegative. -/
theorem preserve (S : Finset ι) (C : Finset κ) (A : κ → ι → ι → ℝ)
    (x z : ι → ℝ) (B : ℝ)
    (sym : ∀ c ∈ C, ∀ i ∈ S, ∀ j ∈ S, A c i j = A c j i)
    (lower : ∀ c ∈ C, B ≤ cost S (A c) x)
    (flat : ∀ c ∈ C, cost S (A c) x = B →
      (∑ i ∈ S, z i * exposure S (A c) x i) = 0 ∧ 0 ≤ cost S (A c) z) :
    Small (fun t => ∀ c ∈ C, B ≤ cost S (A c) (fun i => x i + t*z i)) := by
  apply small_all C
  intro c hc
  rcases (lower c hc).eq_or_lt with h | h
  · obtain ⟨lin,quad⟩ := flat c hc h.symm
    refine ⟨1,one_pos,?_⟩
    intro t _ _
    rw [cost_shift S (A c) x z t (sym c hc),lin]
    linarith only [h, mul_nonneg (sq_nonneg t) quad]
  obtain ⟨d,hd,p⟩ := small_quad (sub_nonneg.mpr h.le)
    (b := ∑ i ∈ S, z i * exposure S (A c) x i) (c := cost S (A c) z)
    (fun e => (h.ne (sub_eq_zero.mp e).symm).elim)
  refine ⟨d,hd,?_⟩
  intro t ht lt
  rw [cost_shift S (A c) x z t (sym c hc)]
  linarith only [p t ht lt]

/-- A signed difference of two disjoint convex combinations cannot
annihilate all the active gradients unless some active form couples
opposite signs. The hypothesis on the summands is automatic for
nonnegative edge indicators vanishing between the two supports. -/
theorem no_flat_direction (S : Finset ι) (C : Finset κ) (A : κ → ι → ι → ℝ)
    (x z : ι → ℝ) (B : ℝ)
    (sym : ∀ c ∈ C, ∀ i ∈ S, ∀ j ∈ S, A c i j = A c j i)
    (hx : ∀ i ∈ S, 0 < x i) (mass : ∑ i ∈ S, x i = 1)
    (lower : ∀ c ∈ C, B ≤ cost S (A c) x)
    (tie : ∀ y : ι → ℝ, (∀ i ∈ S, 0 < y i) → (∑ i ∈ S, y i) = 1 →
      (∀ c ∈ C, B ≤ cost S (A c) y) → (∑ i ∈ S, y i ^ 2) ≤ ∑ i ∈ S, x i ^ 2)
    (total : ∑ i ∈ S, z i = 0) (nz : 0 < ∑ i ∈ S, z i ^ 2)
    (flat : ∀ c ∈ C, cost S (A c) x = B →
      (∑ i ∈ S, z i * exposure S (A c) x i) = 0)
    (sign : ∀ c ∈ C, cost S (A c) x = B →
      ∀ i ∈ S, ∀ j ∈ S, 0 ≤ z i * z j * A c i j) : False := by
  have quad (c) (hc : c ∈ C) (he : cost S (A c) x = B) : 0 ≤ cost S (A c) z := by
    unfold cost
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i hi
    unfold exposure
    rw [mul_sum]
    exact sum_nonneg (fun j hj => by rw [← mul_assoc]; exact sign c hc he i hi j hj)
  have side (u : ι → ℝ) (tu : ∑ i ∈ S, u i = 0)
      (ok : ∀ c ∈ C, cost S (A c) x = B →
        (∑ i ∈ S, u i * exposure S (A c) x i) = 0 ∧ 0 ≤ cost S (A c) u) :
      Small (fun t => (∑ i ∈ S, (x i + t*u i)^2) ≤ ∑ i ∈ S, x i ^ 2) := by
    obtain ⟨a,ha,p⟩ := small_all S (fun i t => 0 < x i + t*u i)
      (fun i hi => small_line (hx i hi) _)
    obtain ⟨b,hb,q⟩ := preserve S C A x u B sym lower ok
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro t ht lt
    obtain ⟨ta,tb⟩ := lt_min_iff.mp lt
    exact tie _ (p t ht ta) (by rw [sum_add_distrib, ← mul_sum,tu,mass,mul_zero,add_zero])
      (q t ht tb)
  obtain ⟨a,ha,p⟩ := side z total (fun c hc he => ⟨flat c hc he,quad c hc he⟩)
  obtain ⟨b,hb,q⟩ := side (fun i => -z i) (by simp [total]) (by
    intro c hc he
    constructor
    · simp [neg_mul,flat c hc he]
    · simpa only [cost,exposure,neg_mul,sum_neg_distrib,neg_neg,mul_neg] using quad c hc he)
  obtain ⟨t,ht,h⟩ := exists_between (lt_min ha hb)
  have le := add_le_add (p t ht (lt_min_iff.mp h).1) (q t ht (lt_min_iff.mp h).2)
  rw [← sum_add_distrib] at le
  have eq (i : ι) : (x i + t*z i)^2 + (x i + t*(-z i))^2 =
      2*x i^2 + 2*t^2*z i^2 := by ring
  simp only [eq,sum_add_distrib, ← mul_sum] at le
  have pos : 0 < 2*t^2 * ∑ i ∈ S, z i^2 := by positivity
  linarith only [le,pos]

end Profiles

section Coupling

noncomputable def flow (C : Finset κ) (A : κ → ι → ι → ℝ) (x : ι → ℝ)
    (p : κ → ℝ) (B : ℝ) (i j : ι) : ℝ :=
  (x i * (x j * ∑ c ∈ C, p c * A c i j)) / (2*B)

/-- Sampling an ordered monochromatic edge after sampling an optimal
cut gives both prescribed marginals, even when the weights differ. -/
theorem marginals (S : Finset ι) (C : Finset κ) (A : κ → ι → ι → ℝ)
    (x : ι → ℝ) (p : κ → ℝ) {B : ℝ} (hB : 0 < B)
    (sym : ∀ c ∈ C, ∀ i ∈ S, ∀ j ∈ S, A c i j = A c j i)
    (mean : ∀ i ∈ S, (∑ c ∈ C, p c * exposure S (A c) x i) = 2*B) :
    ∀ i ∈ S, (∑ j ∈ S, flow C A x p B i j) = x i ∧
      (∑ j ∈ S, flow C A x p B j i) = x i := by
  intro i hi
  have total : ∑ j ∈ S, x j * ∑ c ∈ C, p c * A c i j = 2*B := by
    simp only [mul_sum]
    rw [sum_comm, ← mean i hi]
    refine sum_congr rfl fun c _ => ?_
    simp only [exposure,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  have row : ∑ j ∈ S, flow C A x p B i j = x i := by
    simp only [flow,div_eq_mul_inv, ← sum_mul, ← mul_sum,total]
    rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  refine ⟨row,?_⟩
  rw [← row]
  refine sum_congr rfl fun j hj => ?_
  have h := sum_congr (s₁ := C) rfl (fun c hc =>
    congrArg (fun a => p c * a) (sym c hc j hj i hi))
  unfold flow
  rw [h,mul_left_comm]

/-- The identity holds for every indicator u, with the sums counting
ordered pairs. The same coupling works for all indicators. -/
theorem complementary_mass (S : Finset ι) (x u : ι → ℝ) (f : ι → ι → ℝ)
    (mass : ∑ i ∈ S, x i = 1)
    (sums : ∀ i ∈ S, (∑ j ∈ S, f i j) = x i ∧ (∑ j ∈ S, f j i) = x i) :
    (∑ i ∈ S, ∑ j ∈ S, f i j * (u i * u j)) =
      2 * (∑ i ∈ S, x i * u i) - 1 +
      ∑ i ∈ S, ∑ j ∈ S, f i j * ((1-u i)*(1-u j)) := by
  have first : (∑ i ∈ S, ∑ j ∈ S, f i j * u i) = ∑ i ∈ S, x i * u i :=
    sum_congr rfl fun i hi => by rw [← sum_mul,(sums i hi).1]
  have second : (∑ i ∈ S, ∑ j ∈ S, f i j * u j) = ∑ i ∈ S, x i * u i := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by rw [← sum_mul,(sums i hi).2]
  have pair : (∑ i ∈ S, ∑ j ∈ S, f i j) = 1 :=
    (sum_congr rfl fun i hi => (sums i hi).1).trans mass
  have expand (i j : ι) : f i j * ((1-u i)*(1-u j)) =
      f i j - f i j*u i - f i j*u j + f i j*(u i*u j) := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib]
  linarith only [first,second,pair]

end Coupling

section Deletion

/-- The two orientations pay half the boundary weight on average.
Here J counts incidences in the selected pieces, M their internal
edge mass, and K the mass cut between selected pieces. -/
theorem partial_bound {B b J M K boundary rest s : ℝ}
    (degree : J = 2*M + boundary)
    (avg : B ≤ M - K + rest + boundary/2)
    (residual : rest ≤ b*(1-s)^2) :
    B ≤ b + (J/2 - K - b*s*(2-s)) := by
  linarith only [degree,avg,residual]

/-- Moving both interior coordinates on a cut edge in the same
direction rules out a local minimum. -/
theorem two_interiors {a b t : ℝ} (hb : b < 1/4) (ht : 0 < t) :
    a*t + (4*b-1)*t^2 < 0 ∨ a*(-t) + (4*b-1)*(-t)^2 < 0 := by
  have h : (4*b-1)*t^2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by positivity)
  by_cases k : a*t + (4*b-1)*t^2 < 0
  · exact Or.inl k
  · right
    linarith only [h,le_of_not_gt k]

theorem weighted_square (S : Finset ι) (x a : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, x i * a i)^2 ≤ (∑ i ∈ S, x i) * ∑ i ∈ S, x i * a i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
      (x i * a i^2 * x j - 2 * (x i * a i) * (x j * a j) + x i * (x j * a j^2)) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    linarith only [mul_nonneg (mul_nonneg (hx i hi) (hx j hj)) (sq_nonneg (a i-a j))]
  simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← sum_mul] at h
  linarith only [h]

/-- The objective for the bipartition of a neighborhood union. The
degrees d are in the original graph and A records the internal edges. -/
noncomputable def slack (S : Finset ι) (A : ι → ι → ℝ)
    (d x : ι → ℝ) (B : ℝ) : ℝ :=
  (∑ i ∈ S, x i * d i)/2 - cost S A x - B*(∑ i ∈ S, x i)*(2-∑ i ∈ S, x i)

theorem return_mass (S : Finset ι) (A : ι → ι → ℝ) (d x z : ι → ℝ) (B : ℝ)
    (sym : ∀ i ∈ S, ∀ j ∈ S, A i j = A j i) :
    slack S A d (fun i => x i - z i) B =
      slack S A d x B -
        (∑ i ∈ S, z i * (d i/2 - exposure S A x i - 2*B*(1-∑ j ∈ S, x j))) -
        cost S A z + B*(∑ i ∈ S, z i)^2 := by
  have h := cost_shift S A x z (-1) sym
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  unfold slack
  rw [h]
  simp only [sub_mul,mul_sub,sum_sub_distrib,div_eq_mul_inv,
    ← mul_assoc (z _) (d _) (2:ℝ)⁻¹, ← sum_mul]
  ring

theorem hinge_square (g : ℝ) : max g 0 * g = max g 0 ^ 2 := by
  rcases le_total 0 g with h | h
  · rw [max_eq_left h,sq]
  · simp [max_eq_right h]

/-- The certificate for every adjacent root pair, before dividing
through by θ². The recursive hypothesis applies on the whole box. -/
theorem improved_edge (S : Finset ι) (A : ι → ι → ℝ) (d x : ι → ℝ) {B θ : ℝ}
    (sym : ∀ i ∈ S, ∀ j ∈ S, A i j = A j i)
    (edge : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ A i j)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hb : 0 ≤ B) (hp : 0 < θ)
    (recursion : ∀ w : ι → ℝ, (∀ i ∈ S, 0 ≤ w i ∧ w i ≤ x i) → 0 ≤ slack S A d w B)
    (a : ι → ℝ)
    (val : ∀ i ∈ S, a i = max (d i/2 - exposure S A x i - 2*B*(1-∑ j ∈ S, x j)) 0)
    (bound : ∀ i ∈ S, a i ≤ θ) :
    (θ - B*(∑ i ∈ S, x i)) * (∑ i ∈ S, x i * a i^2) ≤ θ^2 * slack S A d x B := by
  let z := fun i => x i*a i/θ
  have hz (i) (hi : i ∈ S) : 0 ≤ z i := by
    unfold z
    rw [val i hi]
    exact div_nonneg (mul_nonneg (hx i hi) (le_max_right _ _)) hp.le
  have hz' (i) (hi : i ∈ S) : z i ≤ x i :=
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (bound i hi) (hx i hi))
  have ht (i) : θ * z i = x i * a i := by
    unfold z
    rw [mul_div_cancel₀ _ hp.ne']
  have h := recursion (fun i => x i-z i)
    (fun i hi => ⟨sub_nonneg.mpr (hz' i hi), sub_le_self _ (hz i hi)⟩)
  rw [return_mass S A d x z B sym] at h
  have quad : 0 ≤ cost S A z := by
    unfold cost
    refine div_nonneg (sum_nonneg fun i hi => mul_nonneg (hz i hi) ?_) (by positivity)
    exact sum_nonneg fun j hj => mul_nonneg (hz j hj) (edge i hi j hj)
  have lin : θ * (∑ i ∈ S, z i * (d i/2 - exposure S A x i - 2*B*(1-∑ j ∈ S, x j))) =
      ∑ i ∈ S, x i * a i^2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, ht, mul_assoc, val i hi, hinge_square]
  have cs := weighted_square S x a hx
  have sum : θ * (∑ i ∈ S, z i) = ∑ i ∈ S, x i * a i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => ht i
  rw [← sum,mul_pow] at cs
  linarith only [mul_le_mul_of_nonneg_left cs hb, congrArg (fun r => θ*r) lin,
    mul_nonneg (sq_nonneg θ) h, mul_nonneg (sq_nonneg θ) quad]

end Deletion

section Intersections

/-- Choosing g i v to be the common degree counts closed walks of length
four. Taking the squared positive deficit instead counts one of the two
corrections to the edge inequality. -/
theorem common_sum (S : Finset ι) (x : ι → ℝ) (A g : ι → ι → ℝ) :
    (∑ u ∈ S, ∑ v ∈ S, x u * x v * A u v *
      ∑ i ∈ S, x i * A u i * g i v) =
    ∑ i ∈ S, ∑ v ∈ S, x i * x v *
      (∑ u ∈ S, x u * A u i * A u v) * g i v := by
  rw [sum_comm, sum_comm (s := S) (t := S)
    (f := fun i v => x i * x v * (∑ u ∈ S, x u * A u i * A u v) * g i v)]
  refine sum_congr rfl fun v _ => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring

theorem positive_correction {di du dv B c : ℝ}
    (hb : B ≤ 2/47) (hp : 0 ≤ B)
    (hu : 24/95 ≤ du) (hv : 24/95 ≤ dv) (order : dv ≤ di)
    (few : c < (di+dv)/6) : 0 < di/2 - c - 2*B*(1-du-dv) := by
  linarith only [few,order,hv,hb,mul_nonneg hp (sub_nonneg.mpr hu),
    mul_nonneg hp (sub_nonneg.mpr hv)]

/-- 'dilute' comes from adding isolated mass to reach density 0.2486. -/
theorem regular_threshold {d B : ℝ} (low : 1243/5000 ≤ d)
    (hp : 0 < B) (dilute : B*(1243/5000) ≤ d/25) :
    d/3 < d/2 - 2*B*(1-2*d) := by
  linarith only [hp,dilute,mul_nonneg hp.le (sub_nonneg.mpr low)]

theorem deficit_lower {θ d c ζ p : ℝ} (hz : 0 ≤ ζ) (common : ζ ≤ c)
    (gap : d/3 < θ) (few : c < d/3) (paths : p ≤ d^2) :
    4*ζ*(θ-d/3)*(d/3-c)*p ≤ d^2 * (c*(θ-c)^2) := by
  have hs : 4*(θ-d/3)*(d/3-c) ≤ (θ-c)^2 := by
    linarith only [sq_nonneg ((θ-d/3)-(d/3-c))]
  have hx : 0 ≤ 4*ζ*(θ-d/3)*(d/3-c) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hz)
      (sub_nonneg.mpr gap.le)) (sub_nonneg.mpr few.le)
  linarith only [mul_le_mul_of_nonneg_left paths hx,
    mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg d) hz),
    mul_le_mul_of_nonneg_right common (mul_nonneg (sq_nonneg d) (sq_nonneg (θ-c)))]

end Intersections

end MasterThesis.OptimalCuts
