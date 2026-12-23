module
public import ChapterOne.Smooth.Strips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The second dyadic hit can be charged before the additional strips
or the second ternary hit become active. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Strips
open Finset Density Filter Topology Propagation
variable {d L M : ℕ}

def second (d : ℕ) := 2 ^ (2*d + (d+1)%2)

lemma second_eq (hd : 2 ≤ d) :
    W (PrimeSet.tau 2 (d+1)) 1 = second d := by
  rw [PrimeSet.W_prime Nat.prime_two (by omega)]
  have h := edge_eq hd
  unfold edge at h
  rw [Nat.pow_right_injective (by decide : 1 < 3) h]
  rfl

lemma level_triple (d i : ℕ) :
    level d (index d) (i+1) ≤ 3 * level d (index d) i := by
  rcases lt_trichotomy i (index d) with h|rfl|h
  · rw [level,level,ite_eq_left (show i+1 ≤ index d from h),ite_eq_left h.le,pow_succ,← mul_assoc,mul_comm _ 3]
  · rw [level,level,ite_eq_right (by omega),ite_eq_left le_rfl,Nat.sub_self,pow_zero,one_mul,T]
    apply max_le
    · simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using (index_spec d).2.le
    · rw [pow_succ, mul_right_comm]
      omega
  · rw [level,level,ite_eq_right (by omega),ite_eq_right (by omega),
      show i+1-(index d+1) = i-(index d+1)+1 by omega,pow_succ,mul_right_comm]
    omega

def slot (d : ℕ) := F d (index d) ((second d - 1)/3)
def pivot (d : ℕ) := level d (index d) (slot d)

lemma pivot_bounds (d : ℕ) : 0 < pivot d ∧ second d ≤ 3 * pivot d ∧ pivot d ≤ second d := by
  have hp : 0 < second d := by unfold second; positivity
  have h : (second d - 1)/3 < pivot d :=
    lt_of_not_ge fun le => (lt_irrefl _ ((level_le_iff _ _ _ _).mp le))
  refine ⟨by omega,by omega,?_⟩
  unfold pivot
  cases e : slot d with
  | zero =>
    rw [level,ite_eq_left (Nat.zero_le _),pow_zero,mul_one]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ i =>
    have u := (level_le_iff d (index d) ((second d-1)/3) i).mpr
      (show i < slot d by omega)
    exact (level_triple d i).trans (by omega)

lemma second_le (d : ℕ) : second d ≤ 4^d * 2 := by
    rw [second,pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ (show 2^((d+1)%2) ≤ 2 by
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show (d+1)%2 ≤ 1 by omega)).trans (by decide))

lemma before (hd : 2 ≤ d) : 4 * pivot d ≤ min (start d 0) (edge d) := by
  by_cases eq : d = 2
  · subst d
    rw [edge_eq (by decide)]
    decide +kernel
  have h : 8 * 4^d ≤ 2^d * 3^(d+1) ∧ 8 * 4^d ≤ 3^(2*d) := by
    have ge : 3 ≤ d := by omega
    clear eq hd
    induction d,ge using Nat.le_induction with
    | base => decide
    | succ d _ ih =>
      rw [pow_succ,pow_succ 2,pow_succ 3 (d+1),show 2*(d+1) = 2*d+1+1 by omega,
        pow_succ 3 (2*d+1),pow_succ 3 (2*d)]
      constructor <;> linarith only [ih.1,ih.2,Nat.zero_le (4^d)]
  have u := second_le d
  have := (pivot_bounds d).2.2
  rw [edge_eq hd,start,add_zero]
  exact le_min (by omega) (le_trans (by omega : 4 * pivot d ≤ 3^(2*d))
    (Nat.pow_le_pow_right (by decide) (by omega)))

lemma window_count {x : ℕ} (hi : x < 4 * pivot d) :
    F d (index d) x ≤ slot d + 2 := by
  have e : F d (index d) x ≤ slot d + 2 := by
    by_contra! bad
    have := (level_le_iff _ _ _ _).mpr bad
    have step := level_double d (index d) (slot d + 1)
    rw [Nat.add_assoc] at step
    norm_num at step
    have := level_double d (index d) (slot d)
    unfold pivot at hi
    omega
  exact e

theorem window_hit (hd : 2 ≤ d) {x : ℕ} (lo : 3 * pivot d ≤ x) (hi : x < 4 * pivot d) :
    F d (index d) x + 1 ≤ PrimeSet.tau 6 (d+1) x := by
  have a := (level_le_iff d (index d) (x/3) (slot d)).mp
    ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by rw [mul_comm]; exact lo))
  have b := (grid_lower_cost hd).le (x/3)
  have c := (PrimeSet.W_le_iff (by decide : 1 < 2) (Nat.succ_pos d) 1 x).mp
    ((second_eq hd).le.trans ((pivot_bounds d).2.1.trans lo))
  have e := window_count hi
  have f := PrimeSet.split_cost Nat.prime_three (by decide : Nat.Coprime 3 2) (Nat.succ_pos d) x
  norm_num at f
  rw [Nat.succ_eq_add_one] at c
  omega

/-- An extra omission on [a,b) contributes exactly the difference of
the two threshold weights. -/
lemma insert_window {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b)
    {u : ℕ → ℕ} (hu : Lower 6 k u)
    (h : ∀ x, a ≤ x → x < b → u x + 1 ≤ PrimeSet.tau 6 k x) :
    weight 6 * series u + weight 6 / a ≤
      weight 6 * series (PrimeSet.tau 6 k) + weight 6 / b := by
  have ht : Lower 6 k (PrimeSet.tau 6 k) := ⟨PrimeSet.tau_mono _ hk,fun _ => le_rfl⟩
  have cmp (n : ℕ) : total 6 u n + #(seeds 6 0 (n/a)) ≤
      total 6 (PrimeSet.tau 6 k) n + #(seeds 6 0 (n/b)) := by
    unfold total
    rw [← threshold_count _ _ _ ha,← threshold_count _ _ _ (ha.trans_le hab),
      card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have := hu.le (n/z)
    specialize h (n/z)
    split_ifs <;> omega
  apply le_of_tendsto_of_tendsto'
    ((hu.mean hk (by decide : 0 < 6) (dvd_refl _)).add (initialLimit 6 a (by decide) ha))
    ((ht.mean hk (by decide : 0 < 6) (dvd_refl _)).add
      (initialLimit 6 b (by decide) (ha.trans_le hab)))
  intro n
  simp only [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cmp n)) (by positivity)

def bonus (d : ℕ) : ℝ := 1 / (36 * (pivot d : ℝ))

theorem bonus_pos (d : ℕ) : 0 < bonus d := by
  have := (pivot_bounds d).1
  unfold bonus
  positivity

theorem bonus_lower (d : ℕ) : 1 / (36 * (second d : ℝ)) ≤ bonus d := by
  have := (pivot_bounds d).1
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pivot_bounds d).2.2) (by norm_num)

theorem row_series (hd : 2 ≤ d) (safe : ∀ i < L, 2 * start d i ≤ edge d) (lm : L ≤ M) :
    defect d (index d) + (ternaryGain d + gain d L M + bonus d) ≤
      weight 6 * series (PrimeSet.tau 6 (d+1)) := by
  let u x := if edge d ≤ x then PrimeSet.tau 6 (d+1) x else F d (index d) x + rows d M x
  have base := strips_lower hd M
  have hu : Lower 6 (d+1) u := by
    constructor
    · intro x y le
      unfold u
      split_ifs
      · exact PrimeSet.tau_mono _ (Nat.succ_pos d) le
      · omega
      · exact (base.le x).trans (PrimeSet.tau_mono _ (Nat.succ_pos d) le)
      · exact base.mono le
    intro x
    unfold u
    split
    · exact le_rfl
    · exact base.le x
  have old := strip_series_to hd safe lm hu (fun x h => (ite_eq_left h).ge)
    (fun x h => (ite_eq_right h.not_ge).ge)
  have pos := (pivot_bounds d).1
  have cmp := insert_window (a := 3 * pivot d) (b := 4 * pivot d)
    (Nat.succ_pos d) (by omega) (by omega) hu (by
      intro x lo hi
      have early := hi.trans_le (before hd)
      have none : rows d M x = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i h
        have lt := early.trans_le (min_le_left _ _)
        exact lt.not_ge (le_trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.add_le_add_left (Nat.zero_le i) _)))
          (mem_filter.mp h).2)
      rw [show u x = _ from ite_eq_right (early.trans_le (min_le_right _ _)).not_ge,none,add_zero]
      exact window_hit hd lo hi)
  have eq : weight 6 / ((3*pivot d : ℕ) : ℝ) - weight 6 / ((4*pivot d : ℕ) : ℝ) = bonus d := by
    norm_num [weight,show Nat.totient 6 = 2 by decide,bonus]
    field_simp
    ring
  linarith only [eq,old,cmp]

theorem row_upper (hd : 2 ≤ d) (safe : ∀ i < L, 2 * start d i ≤ edge d) (lm : L ≤ M) :
    alpha (d+1) ≤ axesBound d - ternaryGain d - gain d L M - bonus d - Rescale.gain d := by
  rw [sub_sub (axesBound d),sub_sub (axesBound d)]
  exact grid_upper_of_series hd (row_series hd safe lm)

end MasterThesis.Simplex.Strips
