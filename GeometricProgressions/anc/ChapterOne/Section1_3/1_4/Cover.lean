module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace MasterThesis.Exponents
open Finset

/-- A vertex cover of the k-term arithmetic progressions in [0,n).
Points outside the interval are harmless, allowing restriction of covers. -/
def Covers (k n : ℕ) (C : Finset ℕ) : Prop :=
  ∀ a s : ℕ, 0 < s → a + s*(k-1) < n → ∃ i < k, a + s*i ∈ C

variable {k n r a : ℕ} {C : Finset ℕ}

lemma Covers.restrict (h : Covers k n C) {m : ℕ} (hm : m ≤ n) :
    Covers k m (C.filter (· < m)) := by
  intro a s hs he
  obtain ⟨i,hi,hc⟩ := h a s hs (he.trans_le hm)
  exact ⟨i,hi,mem_filter.mpr ⟨hc,lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left s (by omega : i ≤ k-1)) a) he⟩⟩

-- Disjoint blocks of length k, starting at a.
lemma Covers.blocks (h : Covers k n C) (hk : 0 < k) (hu : a + r*k ≤ n) :
    r ≤ #(C.filter (fun x => a ≤ x ∧ x < a + r*k)) := by
  have pick (j : Fin r) : ∃ x ∈ C, a + j.val*k ≤ x ∧ x < a + (j.val+1)*k := by
    have hj := Nat.mul_le_mul_right k j.isLt
    rw [Nat.succ_mul] at hj
    obtain ⟨i,hi,hc⟩ := h (a + j.val*k) 1 (by decide) (by rw [one_mul]; omega)
    refine ⟨_,hc,by omega,?_⟩
    rw [one_mul, Nat.succ_mul]
    omega
  choose f hf hl hh using pick
  have mono : StrictMono f := by
    intro i j hlt
    exact (hh i).trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right k hlt) a).trans (hl j))
  let g : Fin r → ↥(C.filter (fun x => a ≤ x ∧ x < a + r*k)) :=
    fun j => ⟨f j, mem_filter.mpr ⟨hf j, (Nat.le_add_right _ _).trans (hl j),
      (hh j).trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right k j.isLt) a)⟩⟩
  have hg : Function.Injective g := fun _ _ e => mono.injective (congrArg Subtype.val e)
  simpa using Fintype.card_le_of_injective g hg

lemma Covers.basic (h : Covers k n C) (hk : 0 < k) : n/k ≤ #C :=
  (h.blocks (a := 0) (r := n/k) hk (by simpa using Nat.div_mul_le_self n k)).trans
    (card_filter_le _ _)

def threshold (k : ℕ) := k.minFac * (k-1) + 1

lemma threshold_eq (hk : 3 ≤ k) :
    threshold k + (k.minFac - 1) = k.minFac * k := by
  have := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  unfold threshold
  rw [Nat.mul_sub, mul_one]
  have := Nat.mul_le_mul_left k.minFac (show 1 ≤ k by omega)
  rw [mul_one] at this
  omega

lemma threshold_div (hk : 3 ≤ k) : threshold k / k = k.minFac - 1 := by
  have := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have := Nat.minFac_le (by omega : 0 < k)
  have h := threshold_eq hk
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, one_mul]
    omega
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ k.minFac)]
    omega

/-- A missing multiple of p leaves room for p-1 full blocks on its two sides. -/
theorem threshold_lower (hk : 3 ≤ k) (h : Covers k (threshold k) C) :
    k.minFac ≤ #C := by
  let p := k.minFac
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  obtain ⟨i,hi,hit⟩ := h 0 p (by omega) (by simp [threshold, p])
  rw [zero_add] at hit
  let x := p*i
  let q := x/k
  have lt : q < p := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr
    (Nat.mul_lt_mul_of_pos_left hi (by omega))
  have rem : x%k + p ≤ k := by
    have hd : p ∣ k - x%k := Nat.dvd_sub (Nat.minFac_dvd k)
      ((Nat.dvd_mod_iff (Nat.minFac_dvd k)).mpr (dvd_mul_right p i))
    have := Nat.mod_lt x (by omega : 0 < k)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have left := h.blocks (a := 0) (r := q) (by omega) (by
    have := Nat.div_mul_le_self x k
    have hx : x ≤ p*(k-1) := Nat.mul_le_mul_left p (by omega)
    change 0 + x/k*k ≤ p*(k-1)+1
    omega)
  have right := h.blocks (a := x+1) (r := p-1-q) (by omega) (by
    have ht : threshold k + (p-1) = p*k := threshold_eq hk
    have he : (p-1-q)*k + q*k + k = p*k := by
      rw [← Nat.add_mul, ← Nat.succ_mul, Nat.succ_eq_add_one, show p-1-q+q+1 = p by omega]
    have hm : x%k + q*k = x := by rw [mul_comm q]; exact Nat.mod_add_div _ _
    omega)
  have L : q ≤ #(C.filter (· < x)) := left.trans (card_le_card (by
    intro j hj
    obtain ⟨hc,_,hu⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hc,hu.trans_le (by simpa using Nat.div_mul_le_self x k)⟩))
  have R : p-1-q+1 ≤ #(C.filter (fun j => ¬j < x)) := by
    have hs : C.filter (fun j => x+1 ≤ j ∧ j < x+1+(p-1-q)*k) ⊂
        C.filter (fun j => ¬j < x) := by
      refine ⟨fun j hj => ?_,fun sub => ?_⟩
      · obtain ⟨hc,hl,_⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hc,by omega⟩
      · have := (mem_filter.mp (sub (mem_filter.mpr ⟨hit,lt_irrefl x⟩))).2.1
        omega
    have := right.trans_lt (card_lt_card hs)
    omega
  have := card_filter_add_card_filter_not (s := C) (· < x)
  change p ≤ _
  omega

-- For a step coprime to k the k terms visit all residues modulo k.
lemma residue (hk : 0 < k) (a s : ℕ) (hs : k.Coprime s) :
    ∃ i < k, k ∣ a + s*i + 1 := by
  let f := fun i => (a + s*i + 1) % k
  have inj : Set.InjOn f ↑(range k) := by
    intro i hi j hj e
    have he : a + s*i + 1 ≡ a + s*j + 1 [MOD k] := e
    have hm := Nat.ModEq.add_left_cancel' a
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) he)
    exact (Nat.ModEq.cancel_left_of_coprime hs hm).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have onto := surjOn_of_injOn_of_card_le (t := range k) f
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hk)) inj le_rfl
  obtain ⟨i,hi,e⟩ := onto (mem_range.mpr hk)
  exact ⟨i,mem_range.mp hi,Nat.dvd_iff_mod_eq_zero.mpr e⟩

def periodic (k n : ℕ) := (range (n/k)).image (fun j => (j+1)*k-1)

lemma periodic_hit (hk : 3 ≤ k) {s : ℕ} (hs : 0 < s) (hlt : s < k.minFac)
    (he : a + s*(k-1) < n) : ∃ i < k, a + s*i ∈ periodic k n := by
  obtain ⟨i,hi,hdiv⟩ := residue (by omega : 0 < k) a s (Nat.coprime_of_lt_minFac hs.ne' hlt)
  obtain ⟨j,hj⟩ := hdiv
  have hjp : 0 < j := by
    by_contra! hz
    rw [show j = 0 by omega, mul_zero] at hj
    omega
  have bound := (Nat.add_le_add_left (Nat.mul_le_mul_left s (by omega : i ≤ k-1)) a).trans_lt he
  rw [mul_comm k j] at hj
  have hu : j ≤ n/k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  refine ⟨i,hi,mem_image.mpr ⟨j-1,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel hjp]
  omega

theorem below_threshold (hk : 3 ≤ k) (hn : n < threshold k) :
    Covers k n (periodic k n) ∧ #(periodic k n) = n/k := by
  have h : Covers k n (periodic k n) := by
    intro a s hs he
    apply periodic_hit hk hs _ he
    by_contra! h
    have := Nat.mul_le_mul_right (k-1) h
    unfold threshold at hn
    omega
  exact ⟨h, le_antisymm (card_image_le.trans (card_range _).le) (h.basic (by omega))⟩

theorem threshold_exact (hk : 3 ≤ k) :
    ∃ C ⊆ range (threshold k), Covers k (threshold k) C ∧ #C = k.minFac := by
  let T := insert 0 (periodic k (threshold k))
  have h : Covers k (threshold k) T := by
    intro a s hs he
    by_cases hlt : s < k.minFac
    · obtain ⟨i,hi,hm⟩ := periodic_hit hk hs hlt he
      exact ⟨i,hi,mem_insert_of_mem hm⟩
    have := Nat.mul_le_mul_right (k-1) (le_of_not_gt hlt)
    unfold threshold at he
    exact ⟨0,by omega,by simp [T, show a = 0 by omega]⟩
  refine ⟨_,?_,h.restrict le_rfl,le_antisymm ?_ (threshold_lower hk (h.restrict le_rfl))⟩
  · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  refine (card_filter_le _ _).trans ((card_insert_le _ _).trans ?_)
  have hc : #(periodic k (threshold k)) ≤ threshold k/k := card_image_le.trans (card_range _).le
  rw [threshold_div hk] at hc
  have := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  omega

/-- The first length at which every cover exceeds the disjoint-block bound. -/
theorem first_improvement (hk : 3 ≤ k) :
    IsLeast {n : ℕ | ∀ C, Covers k n C → n/k < #C} (threshold k) := by
  constructor
  · intro C h
    rw [threshold_div hk]
    have := threshold_lower hk h
    have := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
    omega
  · intro n hn
    by_contra! lt
    obtain ⟨h,hc⟩ := below_threshold hk lt
    exact (hn _ h).ne hc.symm

/-- A sufficient last exponent to guarantee the (l+1)-st omission. -/
def cutoff (k l : ℕ) :=
  if l < k.minFac-1 then l*k + (k-1) else
    k.minFac*(k-1) + (l-(k.minFac-1))*k

lemma cutoff_ge (k l : ℕ) : k-1 ≤ cutoff k l := by
  have hp := Nat.mul_le_mul_right (k-1) (Nat.minFac_pos k)
  rw [Nat.succ_eq_add_one, zero_add, one_mul] at hp
  unfold cutoff
  split <;> omega

lemma cutoff_lower (hk : 3 ≤ k) (l : ℕ) (h : Covers k (cutoff k l + 1) C) :
    l < #C := by
  unfold cutoff at h
  split at h
  · have b := h.blocks (a := 0) (r := l+1) (by omega) (by rw [Nat.succ_mul]; omega)
    exact b.trans (card_filter_le _ _)
  · rename_i hlarge
    let r := l-(k.minFac-1)
    have he : k.minFac*(k-1) + r*k + 1 = threshold k + r*k := by
      unfold threshold; omega
    rw [he] at h
    have left := threshold_lower hk (h.restrict (Nat.le_add_right _ _))
    have right := h.blocks (a := threshold k) (r := r) (by omega) le_rfl
    have hr : r ≤ #(C.filter (fun j => ¬j < threshold k)) :=
      right.trans (card_le_card (fun j hj => by
        obtain ⟨hC,hj,_⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hC,by omega⟩))
    have := card_filter_add_card_filter_not (s := C) (· < threshold k)
    unfold r at hr
    have := Nat.minFac_pos k
    omega

end MasterThesis.Exponents
