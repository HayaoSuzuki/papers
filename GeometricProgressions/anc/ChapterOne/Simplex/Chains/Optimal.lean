module
public import ChapterOne.Simplex.Chains.Transfer
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Optimality concerns the orders of fixed pairs. Changing an order
changes the moduli. Forget them before applying the permutation lemma. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Density Across

private lemma geom {p : ℕ} (hp : 1 < p) (d : ℕ) :
    ((p-1 : ℕ) : ℝ) / p * (∑ i ∈ range d, (1:ℝ)/(p:ℝ)^i) = 1 - 1/(p:ℝ)^d := by
  have pos : 0 < (p:ℝ) := by positivity
  rw [Nat.cast_sub hp.le,Nat.cast_one]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ]
    field_simp
    ring

lemma keep_lt_one {r : Ratio} (hp : 1 < r.p) (hq : 1 < r.q) (d : ℕ) :
    keep d r < 1 := by
  let c : ℝ := (((r.p-1)*(r.q-1) : ℕ) : ℝ) / ((r.p*r.q : ℕ) : ℝ)
  let F (z : ℕ × ℕ) := (1:ℝ) / ((r.p^z.1*r.q^z.2 : ℕ) : ℝ)
  have le : keep d r ≤ c * ∑ z ∈ range d ×ˢ range d, F z := by
    have h : (∑ z : Exponent d, (1:ℝ) / (part r z : ℝ)) = ∑ z ∈ triangle d, F z :=
      sum_attach (triangle d) F
    unfold keep
    rw [h]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by unfold F; positivity))
      (by positivity)
  refine le.trans_lt ?_
  have eq : c * ∑ z ∈ range d ×ˢ range d, F z =
      (1 - 1/(r.p:ℝ)^d) * (1 - 1/(r.q:ℝ)^d) := by
    rw [← geom hp,← geom hq,sum_product]
    unfold c F
    simp only [Nat.cast_mul,Nat.cast_pow,mul_inv,← mul_sum,← sum_mul,div_eq_mul_inv]
    ring
  rw [eq]
  have hnon : 0 ≤ 1 - 1/(r.q:ℝ)^d := by
    rw [← geom hq]
    positivity
  have hle : 1 - 1/(r.p:ℝ)^d ≤ 1 := sub_le_self _ (by positivity)
  exact (mul_le_of_le_one_left hnon hle).trans_lt (sub_lt_self _ (by positivity))

lemma priority_iff {a b : Ratio} {d T : ℕ} {V : Labels}
    (ha : keep d a < 1) (hb : keep d b < 1) :
    priority (gain d T V) (keep d) a b ↔
      gain d T V b / (1-keep d b) ≤ gain d T V a / (1-keep d a) :=
  (div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)).symm

def bare (x : ℕ × ℕ) : Ratio := ⟨x.1,x.2,1⟩
def forget (r : Ratio) := bare (r.p,r.q)

lemma ignore_modulus (d T : ℕ) (V : Labels) (l : List Ratio) :
    reward (gain d T V) (keep d) (l.map forget) = reward (gain d T V) (keep d) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,reward,reward,ih]
    rfl

variable {K M d T : ℕ} {P Q : Fin K → ℕ × ℕ} {V : Labels}

lemma forget_plan (M : ℕ) (P : Fin K → ℕ × ℕ) :
    (List.ofFn (plan M P)).map forget = (List.ofFn P).map bare := by
  rw [List.map_ofFn,List.map_ofFn]
  rfl

theorem maximal (hs : Schedule M (plan M P)) (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime)
    (h : (List.ofFn (plan M P)).Pairwise (priority (gain d T V) (keep d)))
    (other : Schedule M (plan M Q)) (qr : ∀ i, (Q i).1.Prime ∧ (Q i).2.Prime)
    (perm : (List.ofFn P).Perm (List.ofFn Q)) :
    (∑ z ∈ indexSet K V T, contribution (plan M Q) d z) ≤
    (∑ z ∈ indexSet K V T, contribution (plan M P) d z) := by
  rw [identify other qr, identify hs pr]
  apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
  rw [← ignore_modulus d T V (List.ofFn (plan M Q)),
    ← ignore_modulus d T V (List.ofFn (plan M P))]
  apply best_order
  · exact List.pairwise_map.mpr h
  · rw [forget_plan,forget_plan]
    exact perm.map bare

/-- The comparison includes recomputing the modulus after each permutation. -/
def IsBest (M d T : ℕ) (V : Labels) (P : Fin K → ℕ × ℕ) : Prop :=
  ∀ Q : Fin K → ℕ × ℕ, Schedule M (plan M Q) → (∀ i, (Q i).1.Prime ∧ (Q i).2.Prime) →
    (List.ofFn P).Perm (List.ofFn Q) →
    (∑ z ∈ indexSet K V T, contribution (plan M Q) d z) ≤
    (∑ z ∈ indexSet K V T, contribution (plan M P) d z)

theorem optimal3 : IsBest 210 2 2 labels3 large :=
  fun _ => maximal big large_primes priority3

theorem optimal4 : IsBest 6 3 2 labels4 pairs :=
  fun _ => maximal small primes priority4

theorem optimal5 : IsBest 6 4 2 labels5 pairs :=
  fun _ => maximal small primes priority5

theorem optimal6 : IsBest 6 5 2 labels6 pairs :=
  fun _ => maximal small primes priority6

theorem same_pairs : (List.ofFn pairs).Perm (List.ofFn old) := by decide +kernel

theorem same_large : (List.ofFn large).Perm (List.ofFn oldBig) := by decide +kernel

end MasterThesis.Simplex.Chains.Lift
