module
public import ChapterTwo.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Ladder
open SimpleGraph Finset
open scoped Classical

variable {D : ℝ} {m : ℕ} {a b c d : ℝ}

lemma pair_sum (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : D^2 < a*c+b*d) : 2*D + min a b < (a+b)+(c+d) := by
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab]
    nlinarith [mul_le_mul_of_nonneg_right hab hc,sq_nonneg (b-(c+d))]
  · rw [min_eq_right hab]
    nlinarith [mul_le_mul_of_nonneg_right hab hd,sq_nonneg (a-(c+d))]

lemma switch_cost (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : D^2 < a*c+b*d) (hab : a ≤ b) (hcd : d ≤ c) :
    8*D < 3*((a+b)+(c+d)) := by
  have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
  nlinarith [sq_nonneg ((a+b)-(c+d)), sq_nonneg D]

lemma repair {e f : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : D^2 < a*d+b*c) (he : (a+b)+(c+d)+e ≤ 3*D)
    (hf : (a+b)+(c+d)+f ≤ 3*D) (hm : b+d ≤ D) :
    a*b+c*d+b*e+d*f ≤ D^2 := by
  have h1 := mul_le_mul_of_nonneg_right he hb
  have h2 := mul_le_mul_of_nonneg_right hf hd
  linarith [mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ 2*D-(b+d))]

def mass (A B : ℕ → ℝ) (i : ℕ) := A i + B i
def cost (A B : ℕ → ℝ) (i : ℕ) := A i*A (i+1)+B i*B (i+1)

lemma consecutive (w : ℕ → ℝ) (r s : ℕ)
    (h : ∀ i, s ≤ i → i+1 < s+2*r → 2*D ≤ w i + w (i+1)) :
    (2*(r:ℝ))*D + ∑ i ∈ range s, w i ≤ ∑ i ∈ range (s+2*r), w i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,← add_assoc,sum_range_succ,sum_range_succ,Nat.cast_succ]
    have ha := ih (fun i hi hu => h i hi (by omega))
    linarith [h (s+2*r) (by omega) (by omega)]

lemma around (w : ℕ → ℝ) (hm : 4 ≤ m) :
    (∑ i ∈ range (m-1), (w i + w (i+1))) + (w (m-1)+w 0) =
      2*∑ i ∈ range m, w i := by
  rw [sum_add_distrib]
  have a := sum_range_succ w (m-1)
  have b := sum_range_succ' w (m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at a b
  linarith

lemma switches {A B : ℕ → ℝ} (hm : 4 ≤ m)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (ht : ∑ i ∈ range m, mass A B i ≤ (m+1:ℝ)*D)
    (hl : B 0 ≤ A 0) (hr : B (m-1) ≤ A (m-1))
    (h : ∀ i, i+1 < m → D^2 < cost A B i)
    (hw : D^2 < A (m-1)*B 0+B (m-1)*A 0) :
    ∀ i < m, B i ≤ A i := by
  intro i hi
  by_contra! hbad
  obtain ⟨u,hu,hu1,hu2⟩ : ∃ u, u < i ∧ B u ≤ A u ∧ A (u+1) < B (u+1) := by
    by_contra! bad
    have good (j : ℕ) (hj : j ≤ i) : B j ≤ A j := by
      induction j with
      | zero => exact hl
      | succ j ih => exact bad j hj (ih (by omega))
    exact hbad.not_ge (good i le_rfl)
  obtain ⟨v,hv,hv',hv1,hv2⟩ : ∃ v, i ≤ v ∧ v+1 < m ∧ A v < B v ∧ B (v+1) ≤ A (v+1) := by
    by_contra! bad
    have bad' (j : ℕ) (hj : i ≤ j) (hj' : j < m) : A j < B j := by
      induction j, hj using Nat.le_induction with
      | base => exact hbad
      | succ j hj ih => exact bad j hj hj' (ih (by omega))
    exact (bad' (m-1) (by omega) (by omega)).not_ge hr
  let w := mass A B
  let z (j : ℕ) := 3*(w j + w (j+1))-6*D
  have hz (j : ℕ) (hj : j ∈ range (m-1)) : 0 ≤ z j := by
    have hh := pair_sum (hA j) (hB j) (hA (j+1)) (hB (j+1)) (h j (by simp at hj; omega))
    unfold z w mass
    linarith [le_min (hA j) (hB j)]
  have zu : 2*D < z u := by
    unfold z w mass
    linarith [switch_cost (hA (u+1)) (hB (u+1)) (hA u) (hB u)
      (D:=D) (by unfold cost at h; linarith [h u (by omega)]) hu2.le hu1]
  have zv : 2*D < z v := by
    unfold z w mass
    linarith [switch_cost (hA v) (hB v) (hA (v+1)) (hB (v+1)) (h v hv') hv1.le hv2]
  have zw : 8*D < 3*(w (m-1)+w 0) := by
    unfold w mass
    linarith [switch_cost (hB (m-1)) (hA (m-1)) (hA 0) (hB 0) (D:=D)
      (by linarith) hr hl]
  have hs : ∑ j ∈ ({u,v} : Finset ℕ), z j ≤ ∑ j ∈ range (m-1), z j := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => hz j hj)
    simp only [insert_subset_iff,mem_range,singleton_subset_iff]
    omega
  rw [sum_insert (by simp; omega),sum_singleton] at hs
  have ht' : ∑ j ∈ range (m-1), z j =
      3*(∑ j ∈ range (m-1), (w j+w (j+1))) - ((m:ℝ)-1)*(6*D) := by
    unfold z
    rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
  change ∑ j ∈ range m, w j ≤ _ at ht
  linarith [around w hm]

def fixedCost (m : ℕ) (A B : ℕ → ℝ) :=
  A 0*B 0 + A (m-1)*B (m-1) + B 0*B 1 + B (m-1)*B (m-2)

/-- If no straight boundary is cheap, turn the two end vertices of
the lighter row over. The two rung costs and two row costs then fit. -/
theorem weights {A B : ℕ → ℝ} (hm : 4 ≤ m) (he : Even m)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (ht : ∑ i ∈ range m, mass A B i ≤ (m+1:ℝ)*D)
    (hl : B 0 ≤ A 0) (hr : B (m-1) ≤ A (m-1))
    (h : ∀ i, i+1 < m → D^2 < cost A B i)
    (hw : D^2 < A (m-1)*B 0+B (m-1)*A 0) : fixedCost m A B ≤ D^2 := by
  have all := switches hm hA hB ht hl hr h hw
  let w := mass A B
  have step (i) (hi : i+1 < m) : 2*D + B i ≤ w i + w (i+1) := by
    have hh := pair_sum (hA i) (hB i) (hA (i+1)) (hB (i+1)) (h i hi)
    rw [min_eq_right (all i (by omega))] at hh
    exact hh.le
  have step' (i) (hi : i+1 < m) : 2*D + B (i+1) ≤ w i + w (i+1) := by
    have hh := pair_sum (hA (i+1)) (hB (i+1)) (hA i) (hB i)
      (D:=D) (by unfold cost at h; linarith [h i hi])
    rw [min_eq_right (all (i+1) hi),add_comm (A (i+1)+B (i+1))] at hh
    exact hh.le
  change ∑ i ∈ range m, w i ≤ _ at ht
  let r := (m-4)/2
  have hr' : 2*r = m-4 := by obtain ⟨k,hk⟩ := he; unfold r; omega
  have hcast : 2*(r:ℝ) = m-4 := by
    have aux : 2*(r:ℝ)+4 = m := by exact_mod_cast (show 2*r+4 = m by omega)
    linarith
  have seg (s : ℕ) (hs : s ≤ 3) :
      ((m:ℝ)-4)*D + ∑ i ∈ range s, w i ≤ ∑ i ∈ range (m-(4-s)), w i := by
    rw [← hcast,show m-(4-s)=s+2*r by omega]
    exact consecutive w r s fun i _ hi => by linarith [step i (by omega),hB i]
  have last (j : ℕ) (hj : j ≤ 2) : 2*D + B (m-(j+1)) ≤ w (m-(j+2)) + w (m-(j+1)) := by
    simpa only [show m-(j+2)+1=m-(j+1) by omega] using step' (m-(j+2)) (by omega)
  have eq (j : ℕ) (hj : j ≤ 2) :
      ∑ i ∈ range (m-j), w i = (∑ i ∈ range (m-(j+1)), w i) + w (m-(j+1)) := by
    simpa only [show m-(j+1)+1=m-j by omega] using sum_range_succ w (m-(j+1))
  have hs1 := seg 1 (by decide)
  have hs2 := seg 2 (by decide)
  have hs3 := seg 3 (by decide)
  norm_num [sum_range_succ] at hs1 hs2 hs3
  have he0 := eq 0 (by decide)
  have he1 := eq 1 (by decide)
  have he2 := eq 2 (by decide)
  have h0 := last 0 (by decide)
  have h1 := last 1 (by decide)
  norm_num at he0 he1 he2 h0 h1
  unfold fixedCost
  apply repair (D:=D) (hB _) (hB _) (by linarith)
  · change w 0 + w (m-1) + B 1 ≤ _
    linarith [step 1 (by omega)]
  · change w 0 + w (m-1) + B (m-2) ≤ _
    linarith
  · linarith [step 0 (by omega)]

end MasterThesis.Layers.Ladder
