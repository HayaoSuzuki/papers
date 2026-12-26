module

public import ChapterTwo.WalkMoments
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace MasterThesis.WalkOrder
open Finset WalkSelection

variable {I V : Type*} [LinearOrder I] [Fintype I]

def both (P : Finset (I × I)) := P ∪ P.image Prod.swap

def near (P : Finset (I × I)) (i : I) := univ.filter fun j => (i,j) ∈ both P

/-- Each remaining pair contributes once at each end. -/
theorem incidence (P : Finset (I × I)) (ord : ∀ e ∈ P, e.1 < e.2) :
    ∑ i, (near P i).card = 2 * P.card := by
  have h : Disjoint P (P.image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro e he hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact (ord x hx).asymm (ord _ he)
  have q : ∑ i, (near P i).card = (both P).card := by
    simp only [near,card_filter]
    rw [← Fintype.sum_prod_type (fun e : I × I => if e ∈ both P then (1:ℕ) else 0)]
    rw [← card_filter]
    simp
  rw [q, both,card_union_of_disjoint h, card_image_of_injective _ Prod.swap_injective,
    two_mul]

theorem neighbors (P : Finset (I × I)) (ord : ∀ e ∈ P, e.1 < e.2) (i : I) :
    near P i ⊆ univ.erase i := by
  intro j hj
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  rcases mem_union.mp (mem_filter.mp hj).2 with h|h
  · exact (ord _ h).ne'
  obtain ⟨⟨x,y⟩,hx,he⟩ := mem_image.mp h
  cases he
  exact (ord _ hx).ne

/-- If all remaining pairs have loss at least w, the largest remaining
degree d gives a row of loss at least d times w. -/
theorem stage [Nonempty I] (W : V → V → ℝ) (nn : ∀ u v, 0 ≤ W u v)
    (sym : ∀ u v, W u v = W v u) (f : I → V) {q w : ℝ}
    (rows : ∀ i, row W f i (f i) < q) (P : Finset (I × I))
    (ne : P.Nonempty) (ord : ∀ e ∈ P, e.1 < e.2)
    (cost : ∀ e ∈ P, w ≤ W (f e.1) (f e.2)) :
    ∃ d : ℕ, 1 ≤ d ∧ d < Fintype.card I ∧
        2 * P.card ≤ Fintype.card I * d ∧ d * w < q := by
  obtain ⟨i,_,top⟩ := exists_max_image univ (fun j => (near P j).card) univ_nonempty
  have count := sum_le_sum top
  rw [incidence P ord, sum_const, card_univ,nsmul_eq_mul,Nat.cast_id] at count
  have pos := card_pos.mpr ne
  have less := card_le_card (neighbors P ord i)
  have k := card_erase_add_one (mem_univ i)
  rw [card_univ] at k
  refine ⟨(near P i).card, ?_, by omega, count, ?_⟩
  · by_contra! h
    rw [show (near P i).card = 0 by omega, mul_zero] at count
    omega
  have lb (j) (hj : j ∈ near P i) : w ≤ W (f i) (f j) := by
    rcases mem_union.mp (mem_filter.mp hj).2 with h|h
    · exact cost _ h
    obtain ⟨⟨x,y⟩,hx,he⟩ := mem_image.mp h
    cases he
    rw [sym]
    exact cost _ hx
  have total := sum_le_sum lb
  rw [sum_const,nsmul_eq_mul] at total
  exact (total.trans (sum_le_sum_of_subset_of_nonneg (neighbors P ord i)
    (fun _ _ _ => nn _ _))).trans_lt (rows i)

/-- A slot records an unordered pair in increasing order and the
number of the requested path for that pair. -/
abbrev Slot (I : Type*) (r : ℕ) := (I × I) × Fin r

def room (k d : ℕ) : ℕ := k + 2 * (k*d / 2) - 4

/-- The numerical test uses only the number of branches and the
largest degree remaining when a path is selected. -/
def Threshold (k N : ℕ) (K c : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d < k →
    K * room k d / N ≤ 1 ∧
    (k - 1 : ℝ) * c ≤ (d : ℝ) * (1 - K * room k d / N)^2

variable {r : ℕ}

/-- Count the earlier slots, allowing r copies for each pair. -/
theorem bound [Nonempty I] (W : V → V → ℝ) (nn : ∀ u v, 0 ≤ W u v)
    (sym : ∀ u v, W u v = W v u) (f : I → V) {q w : ℝ}
    (rows : ∀ i, row W f i (f i) < q) (s : Finset (Slot I r))
    (ne : s.Nonempty) (ord : ∀ e ∈ s, e.1.1 < e.1.2)
    (cost : ∀ e ∈ s, w ≤ W (f e.1.1) (f e.1.2)) :
    ∃ d : ℕ, 1 ≤ d ∧ d < Fintype.card I ∧
        s.card ≤ (Fintype.card I * d / 2) * r ∧ d * w < q := by
  let P := s.image Prod.fst
  have b {t : I × I → Prop} (h : ∀ e ∈ s, t e.1) : ∀ e ∈ P, t e := by
    intro e he
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    exact h l hl
  obtain ⟨d,lo,hi,ct,up⟩ := stage W nn sym f rows P (ne.image _)
    (b (t := fun e => e.1 < e.2) ord) (w := w)
    (b (t := fun e => w ≤ W (f e.1) (f e.2)) cost)
  refine ⟨d,lo,hi,?_,up⟩
  have sub : s ⊆ P ×ˢ (univ : Finset (Fin r)) :=
    fun _ m => mem_product.mpr ⟨mem_image_of_mem _ m,mem_univ _⟩
  have a := card_le_card sub
  rw [card_product,card_univ,Fintype.card_fin] at a
  exact a.trans (Nat.mul_le_mul_right _ (by omega))

/-- A previously used path forbids at most its two internal vertices. -/
theorem size {A : Type*} [DecidableEq A] (s : Finset A) {a : A} (ha : a ∈ s)
    {k d : ℕ} (hk : 4 ≤ k) (hr : 1 ≤ r)
    (ct : s.card ≤ k * d / 2 * r) :
    k - 2 + 2 * (s.erase a).card ≤ room k d * r := by
  have eq := card_erase_add_one ha
  have l := Nat.mul_le_mul_left (k-4) hr
  have u : room k d * r = (k-4)*r + 2*(k*d/2*r) := by
    rw [show room k d = k-4 + 2*(k*d/2) by unfold room; omega,
        Nat.add_mul,Nat.mul_assoc 2]
  rw [u]
  omega

theorem charge {k d N n : ℕ} {K c w : ℝ} (h : Threshold k N K c)
    (kpos : 0 ≤ K) (hN : 0 < N) (large : N * r ≤ n)
    (lo : 1 ≤ d) (hi : d < k) (rowSum : d * w < (k - 1 : ℝ) * c)
    {m : ℕ} (few : m ≤ room k d * r) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ m * K ≤ z * n ∧ w < (1-z)^2 := by
  obtain ⟨lim,cut⟩ := h d lo hi
  have nz : 0 < (N : ℝ) := by positivity
  have p : 0 ≤ K * room k d / (N : ℝ) := by positivity
  have mul : (m : ℝ)*K ≤ K * room k d / N * n := calc
    (m : ℝ)*K ≤ (room k d * (r : ℝ)) * K :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast few) kpos
    _ = K * room k d / (N : ℝ) * (N * (r : ℝ)) := by field_simp
    _ ≤ K * room k d / N * n := mul_le_mul_of_nonneg_left
      (show (N : ℝ)*r ≤ n by exact_mod_cast large) p
  exact ⟨_,p,lim,mul,lt_of_mul_lt_mul_left (rowSum.trans_le cut) (Nat.cast_nonneg d)⟩

end MasterThesis.WalkOrder
