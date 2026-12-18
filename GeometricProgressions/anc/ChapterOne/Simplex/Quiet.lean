module
public import ChapterOne.Simplex.Across
public import ChapterOne.Simplex.PackingRatio
public import ChapterOne.Simplex.Numeric
import Mathlib.Tactic.Positivity

/-! Certify the first possible occurrence of a multiplier by checking small
numerators. The cofactor of the progression is forced by the chosen term. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Across
open Finset Density Numeric

def Quiet (d v h : ℕ) : Prop :=
  ∀ a q r i : ℕ, 0 < a → 0 < q → q < r → i ≤ d →
    a*(q^(d-i)*r^i) = v → h ≤ a*r^d

def test (d v h B : ℕ) : Bool :=
  decide (h ≤ B^d) && (List.range B).all fun r =>
    (List.range r).all fun q => q == 0 || (List.range (d+1)).all fun i =>
      let t := q^(d-i)*r^i
      !(v % t == 0) || decide (h ≤ (v/t)*r^d)

theorem quiet_of_test {d v h B : ℕ} (ht : test d v h B = true) : Quiet d v h := by
  intro a q r i ha hq hqr hi he
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq] at ht
  by_cases hr : r < B
  · have hs := (ht.2 r hr q hqr).resolve_left hq.ne'
    have hl := hs i (by omega)
    have pr := hq.trans hqr
    have pt : 0 < q^(d-i)*r^i := by positivity
    rw [← he,Nat.mul_mod_left, Nat.mul_div_cancel _ pt] at hl
    simpa using hl
  · exact ht.1.trans ((Nat.pow_le_pow_left (le_of_not_gt hr) _).trans
      (Nat.le_mul_of_pos_left _ ha))

variable {V : Labels} {A : Set ℕ} {d n b : ℕ} {ts : List ℕ}

def filled (A : Set ℕ) (n b : ℕ) (V : Labels) : Set ℕ :=
  {v | v ≤ n/b ∧ (b*v ∈ A ∨ ∃ l ∈ V, l.1 = v ∧ n < l.2*b)}

lemma filled_free (hd : 1 ≤ d) (hf : GPFree A (d+1)) (hb : 0 < b)
    (hq : ∀ l ∈ V, Quiet d l.1 l.2) : GPFree (filled A n b V) (d+1) := by
  intro u c hc hu hs
  obtain ⟨a,q,r,ha,hq',hr,_,he⟩ := ratio_form hd hc hu hs
  obtain ⟨i,hi,miss⟩ := Numeric.scale hf hb u c hc hu hs
  by_contra! hall
  have top : a*r^d ≤ n/b := by
    have h := (hall d (by omega)).1
    simpa [he d le_rfl] using h
  obtain ⟨l,hl,eq,lt⟩ := (hall i hi).2.resolve_left miss
  have le := hq l hl a q r i ha hq' hr (by omega) ((he i (by omega)).symm.trans eq.symm)
  exact lt.not_ge ((Nat.le_div_iff_mul_le hb).mp (le.trans top))

def inside (A : Set ℕ) (n : ℕ) (V : Labels) (b : ℕ) :=
  (missed (filled A n b V) (n/b) 0).image (b * ·)

lemma inside_mem {z : ℕ} (hz : z ∈ inside A n V b) :
    ∃ x, 0 < x ∧ x ≤ n/b ∧ x ∣ 6^12 ∧ b*x = z ∧ x ∉ filled A n b V := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hd,miss,_⟩ := mem_filter.mp hx
  exact ⟨x,(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hd,rfl,miss⟩

lemma available (hd : 1 ≤ d) (hf : GPFree A (d+1)) (ht : Table (d+1) 0 ts)
    (hq : ∀ l ∈ V, Quiet d l.1 l.2) (hv : ∀ l ∈ V, ∃ e : ℕ, l.1 ∣ 6^e) (n : ℕ) :
    (∑ b ∈ seeds 6 0 n, Numeric.count (n/b) ts) ≤ #(rest 6 V A n) := by
  classical
  have sub (b : ℕ) : inside A n V b ⊆ fibre A n b := by
    intro z hz
    obtain ⟨x,hx,le,dv,rfl,miss⟩ := inside_mem hz
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx,le⟩,dv,
      fun h => miss ⟨le,.inl h⟩,by simp⟩,rfl⟩
  have dis : (↑(seeds 6 0 n) : Set ℕ).PairwiseDisjoint (inside A n V) :=
    fun a ha b hb ne => (fibre_disjoint A n ha hb ne).mono (sub a) (sub b)
  refine le_trans (b := ∑ b ∈ seeds 6 0 n, #(inside A n V b)) (sum_le_sum ?_) ?_
  · intro b hb
    have pb := (mem_Ioc.mp (mem_filter.mp hb).1).1
    unfold inside
    rw [card_image_of_injective _ (show Function.Injective (b * ·) from
      fun _ _ e => Nat.eq_of_mul_eq_mul_left pb e)]
    by_cases hp : 0 < Numeric.count (n/b) ts
    · simpa using ht.lower (filled_free hd hf pb hq) hp
    · omega
  rw [← card_biUnion dis]
  apply card_le_card
  intro z hz
  obtain ⟨b,hb,hz⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,le,dv,rfl,miss⟩ := inside_mem hz
  have pb := (mem_Ioc.mp (mem_filter.mp hb).1).1
  have ub := (Nat.le_div_iff_mul_le pb).mp le
  rw [mul_comm] at ub
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos pb hx,ub⟩,
    fun h => miss ⟨le,.inl h⟩⟩,?_⟩
  rintro ⟨a,l,hl,_,hc,lo,eq⟩
  obtain ⟨rfl,pt⟩ := parts pb (mem_filter.mp hb).2 hc
    ⟨12,dv⟩ (hv l hl) eq.symm
  exact miss ⟨le,.inr ⟨l,hl,pt.symm,lo⟩⟩

theorem table_boost {w : PrimeSupport.Outside 6} (hd : 1 ≤ d) (hf : GPFree A (d+1))
    (ht : Table (d+1) 0 ts) (hv : Valid w d V) (hq : ∀ l ∈ V, Quiet d l.1 l.2) :
    upperDensity A ≤ 1 - (Numeric.mass ts + ∑ l ∈ V, gain w d l) :=
  boost (by decide) hv hf (available hd hf ht hq fun l hl => (hv.good l hl).2.1) ht.limit

end MasterThesis.Simplex.Across
