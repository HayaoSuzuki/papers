module
public import ChapterOne.Smooth.Leaf
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A list records sufficient thresholds, with repetitions. Multiplication by
distinct powers of a new prime gives disjoint copies of the old problem. -/
@[expose] public section
namespace MasterThesis.SmoothProof
open Finset

variable {D t m n p r j : ℕ} {B : Set ℕ} {l : List ℕ}

def cost (l : List ℕ) (t : ℕ) := (l.filter (· ≤ t)).length

@[simp] lemma cost_cons (x : ℕ) : cost (x::l) t = (if x ≤ t then 1 else 0) + cost l t := by
  by_cases h : x ≤ t <;> simp [cost,h,Nat.add_comm]

@[simp] lemma cost_append (l s : List ℕ) : cost (l++s) t = cost l t + cost s t := by
  simp [cost]

def Valid (D : ℕ) (l : List ℕ) := ∀ t, Bound D t (cost l t)

def Table (D : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | j, x::xs => Bound D x (j+1) ∧ Table D (j+1) xs

lemma Bound.mono (h : Bound D t m) (ht : t ≤ n) : Bound D n m := by
  classical
  intro B hB
  refine (h B hB).trans (card_le_card ?_)
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hi,hd⟩ := mem_filter.mp hx
  obtain ⟨hp,hl⟩ := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hl.trans ht⟩,hd⟩,hb⟩

lemma Table.count (h : Table D j l) (ht : 0 < cost l t) : Bound D t (j + cost l t) := by
  induction l generalizing j with
  | nil => simp [cost] at ht
  | cons x l ih =>
    rw [Table] at h
    rw [cost_cons] at ht ⊢
    by_cases has : 0 < cost l t
    · intro A ha
      exact le_trans (by split <;> omega) (ih h.2 has A ha)
    have hx : x ≤ t := by split at ht <;> omega
    rw [ite_eq_left hx, show cost l t = 0 by omega, Nat.add_zero]
    exact h.1.mono hx

lemma Table.valid (h : Table D 0 l) : Valid D l := by
  intro t A ha
  by_cases hc : 0 < cost l t
  · simpa using h.count hc A ha
  · omega

def extend (p : ℕ) (l : List ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => extend p l j ++ l.map (p^j * ·)

lemma cost_map (hu : 0 < p) :
    cost (l.map (p * ·)) t = cost l (t/p) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,cost_cons,cost_cons,ih]
    simp only [Nat.le_div_iff_mul_le hu,Nat.mul_comm x]

lemma cost_extend (hp : 0 < p) :
    cost (extend p l r) t = ∑ i ∈ range r, cost l (t / p^i) := by
  induction r with
  | zero => simp [extend, cost]
  | succ r ih => rw [extend,cost_append,ih,cost_map (by positivity),sum_range_succ]

lemma Avoid.scale (h : Avoid B) (hp : 0 < p) : Avoid {x | p*x ∈ B} := by
  intro x y z hx hxy hyz eq
  apply h (p*x) (p*y) (p*z) (by positivity) (Nat.mul_lt_mul_of_pos_left hxy hp)
    (Nat.mul_lt_mul_of_pos_left hyz hp)
  rw [mul_mul_mul_comm, eq, ← mul_mul_mul_comm]

lemma mem_box {x : ℕ} : x ∈ box D t ↔ (0 < x ∧ x ≤ t) ∧ x ∣ D := by
  simp only [box, mem_filter, mem_Ioc]

theorem Valid.extend_prime (h : Valid D l) (hp : p.Prime) (hc : p.Coprime D)
    (hr : r ≤ 16) : Valid (D*p^16) (extend p l r) := by
  classical
  intro t B hB
  let H := fun i => holes {x | p^i*x ∈ B} (box D (t/p^i))
  let U := fun i => (H i).image (p^i * ·)
  have pos := hp.pos
  have inj (i : ℕ) : Function.Injective (p^i * ·) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left (by positivity) e
  have val (i : ℕ) (x : ℕ) (hx : x ∈ U i) : x.factorization p = i := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨hy0,_⟩,hd⟩ := mem_box.mp (mem_filter.mp hy).1
    rw [Nat.factorization_mul (by positivity) hy0.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_right hd hc)), Nat.add_zero]
  have dis : (↑(range r) : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun x hx hy => ne ((val i x hx).symm.trans (val j x hy))
  rw [cost_extend hp.pos]
  apply le_trans (b := ∑ i ∈ range r, #(U i))
  · apply sum_le_sum
    intro i _
    unfold U
    rw [card_image_of_injective _ (inj i)]
    exact h _ _ (hB.scale (by positivity))
  rw [← card_biUnion dis]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hy,hm⟩ := mem_filter.mp hy
  obtain ⟨⟨hy0,hyu⟩,hd⟩ := mem_box.mp hy
  have ihr := mem_range.mp hi
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm] at hyu
  exact mem_filter.mpr ⟨mem_box.mpr ⟨⟨by positivity,hyu⟩,by
    rw [Nat.mul_comm D]; exact mul_dvd_mul (pow_dvd_pow _ (by omega : i ≤ 16)) hd⟩,hm⟩

/-- Replace the thresholds at most s by an equally long certified list. -/
def replace (s : ℕ) (old new : List ℕ) := new ++ old.filter (s < ·)

theorem Valid.replace_prefix {old new : List ℕ} {s : ℕ}
    (ho : Valid D old) (hn : Valid D new) (he : cost old s = new.length) :
    Valid D (replace s old new) := by
  intro t B hB
  rw [replace, cost_append]
  by_cases ht : t ≤ s
  · have zero : cost (old.filter (s < ·)) t = 0 := by
      unfold cost
      rw [List.filter_filter]
      simp
      exact fun _ _ h => h.trans ht
    rw [zero,Nat.add_zero]
    exact hn _ _ hB
  have split : cost old s + cost (old.filter (s < ·)) t = cost old t := by
    clear ho he
    induction old with
    | nil => rfl
    | cons x l ih =>
      rw [cost_cons,cost_cons]
      by_cases h : s < x
      · rw [List.filter_cons_of_pos (by simpa using h),cost_cons]
        split_ifs <;> omega
      · rw [List.filter_cons_of_neg (by simpa using h)]
        split_ifs <;> omega
  have hle : cost new t ≤ new.length := List.length_filter_le _ _
  exact le_trans (by omega) (ho t B hB)

end MasterThesis.SmoothProof
