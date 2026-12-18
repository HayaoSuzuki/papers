module

public import ChapterOne.Simplex.NumericCheck
import Mathlib.Tactic.Positivity

/-! Transfer a finite list of deletion thresholds to an upper density bound.
The fibres consist of divisors of 6^12 times a fixed integer coprime to 6.
They need only be disjoint, since all omissions count towards the bound. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Numeric
open Finset Filter Topology Density

variable {A : Set ℕ} {k n a b x y j : ℕ} {l : List ℕ}

def Table (k : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | j, t :: ts => 0 < t ∧ Bound k t (j+1) ∧ Table k (j+1) ts

def count (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: ts => (if t ≤ u then 1 else 0) + count u ts

/-- Each threshold passed contributes a distinct deletion, even if some
thresholds are repeated. -/
lemma Table.lower (h : Table k j l) (hf : GPFree A k) (hn : 0 < count n l) :
    j + count n l ≤ #(missed A n 0) := by
  induction l generalizing j with
  | nil => simp [count] at hn
  | cons t ts ih =>
    rw [Table] at h
    rw [count] at hn ⊢
    by_cases hp : 0 < count n ts
    · have := ih h.2.2 hp
      split <;> omega
    have ht : t ≤ n := by split at hn <;> omega
    refine le_trans (b := j+1) (by split <;> omega) ((h.2.1 A hf).trans (card_le_card ?_))
    intro x hx
    simp only [mem_missed, eligible, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    exact ⟨⟨⟨hx.1.1.1,hx.1.1.2.trans ht⟩,hx.1.2⟩,hx.2⟩

lemma scale (hf : GPFree A k) (ha : 0 < a) : GPFree {x | a*x ∈ A} k := by
  intro u r hr hu e
  apply hf (fun i => a * u i) r hr (Nat.mul_pos ha hu)
  intro i hi
  rw [Nat.cast_mul, Nat.cast_mul, e i hi, mul_left_comm]

def fibre (A : Set ℕ) (n a : ℕ) :=
  (missed {x | a*x ∈ A} (n/a) 0).image (a * ·)

lemma fibre_mem {w : ℕ} (h : w ∈ fibre A n a) :
    ∃ x, 0 < x ∧ x ≤ n/a ∧ x ∣ 6^12 ∧ a*x = w ∧ w ∉ A := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hi,hd,miss,_⟩ := mem_filter.mp hx
  exact ⟨x,(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hd,rfl,miss⟩

lemma fibre_disjoint (A : Set ℕ) (n : ℕ) :
    (↑(seeds 6 0 n) : Set ℕ).PairwiseDisjoint (fibre A n) := by
  intro a ha b hb ne
  apply disjoint_left.mpr
  intro w h1 h2
  obtain ⟨x,_,_,dx,ex,_⟩ := fibre_mem h1
  obtain ⟨y,_,_,dy,ey,_⟩ := fibre_mem h2
  have eq := ex.trans ey.symm
  have ca := ((mem_filter.mp ha).2.symm.pow_right 12).of_dvd_right dy
  have cb := ((mem_filter.mp hb).2.symm.pow_right 12).of_dvd_right dx
  exact ne (Nat.dvd_antisymm (ca.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a x))
    (cb.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right b y)))

lemma Table.finite (h : Table k 0 l) (hf : GPFree A k) (n : ℕ) :
    (∑ a ∈ seeds 6 0 n, count (n/a) l) ≤ #(holes A n) := by
  classical
  refine le_trans (b := ∑ a ∈ seeds 6 0 n, #(fibre A n a)) (sum_le_sum ?_) ?_
  · intro a ha
    have pa := (mem_Ioc.mp (mem_filter.mp ha).1).1
    unfold fibre
    rw [card_image_of_injective _ (show Function.Injective (a * ·) from
      fun _ _ e => Nat.eq_of_mul_eq_mul_left pa e)]
    by_cases hp : 0 < count (n/a) l
    · simpa using h.lower (scale hf pa) hp
    · omega
  rw [← card_biUnion (fibre_disjoint A n)]
  apply card_le_card
  intro w hw
  obtain ⟨a,ha,hw⟩ := mem_biUnion.mp hw
  obtain ⟨x,px,ht,_,rfl,miss⟩ := fibre_mem hw
  have pa := (mem_Ioc.mp (mem_filter.mp ha).1).1
  rw [Nat.le_div_iff_mul_le pa, Nat.mul_comm] at ht
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos pa px,ht⟩,miss⟩

def mass : List ℕ → ℝ
  | [] => 0
  | t :: ts => weight 6 / t + mass ts

lemma Table.limit (h : Table k j l) :
    Tendsto (fun n : ℕ => ((∑ a ∈ seeds 6 0 n, count (n/a) l : ℕ) : ℝ) / n)
      atTop (𝓝 (mass l)) := by
  induction l generalizing j with
  | nil => simp [count, mass]
  | cons t ts ih =>
    rw [Table] at h
    have ht := h.1
    have sub (n : ℕ) : (seeds 6 0 n).filter (fun a => t ≤ n/a) = seeds 6 0 (n/t) := by
      ext a
      simp only [seeds,mem_filter,mem_Ioc]
      by_cases ha : 0 < a
      · simp only [Nat.le_div_iff_mul_le ha,Nat.le_div_iff_mul_le ht,Nat.mul_comm t]
        have := Nat.le_mul_of_pos_right a ht
        omega
      · simp [ha]
    simp only [count, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one,
      sub, Nat.cast_add, add_div, mass]
    exact (initialLimit 6 t (by decide) ht).add (ih h.2.2)

theorem Table.upper (h : Table k 0 l) (hf : GPFree A k) :
    upperDensity A ≤ 1 - mass l := by
  classical
  have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub h.limit
  rw [← lim.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) lim.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not, Nat.card_Ioc, Nat.sub_zero]
  have hpack := Nat.add_le_add_left (h.finite hf n) (countA A n)
  rw [hc] at hpack
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hpack

end MasterThesis.Simplex.Numeric
