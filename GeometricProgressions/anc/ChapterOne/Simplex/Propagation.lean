module
public import ChapterOne.Simplex.Split
public import ChapterOne.Smooth.Schedule
public import ChapterOne.Simplex.Chains.LiftLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Propagate the improvement of a finite table through all powers of
a new prime. The old table is needed only up to the splice point. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation
open Finset Filter Topology Density SmoothProof
variable {M k p R t : ℕ} {f : ℕ → ℕ} {K L : List ℕ}

structure Lower (M k : ℕ) (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  le : ∀ x, f x ≤ PrimeSet.tau M k x

def series (f : ℕ → ℕ) := ∑' i, 1 / (W f i : ℝ)
def value (l : List ℕ) : ℚ := (l.map fun x : ℕ => 1 / (x : ℚ)).sum
def total (R : ℕ) (f : ℕ → ℕ) (n : ℕ) := ∑ a ∈ seeds R 0 n, f (n/a)

def Mean (R : ℕ) (f : ℕ → ℕ) (s : ℝ) :=
  Tendsto (fun n : ℕ => (total R f n : ℝ) / n) atTop (𝓝 (weight R * s))

lemma cost_mono (L : List ℕ) : Monotone (cost L) := by
  intro x y h
  induction L with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [cost_cons,cost_cons]
    exact Nat.add_le_add (by split_ifs <;> omega) ih

lemma Lower.mean (hf : Lower M k f) (hk : 0 < k) (hr : 0 < R) (hd : M ∣ R) :
    Mean R f (series f) := by
  have h0 := hf.le 0
  rw [PrimeSet.tau_zero M hk] at h0
  apply threshold_limit hr hf.mono (by omega)
  intro n
  obtain ⟨_,_,he⟩ := PrimeSet.cost_attained M hk n
  refine (sum_le_sum (s := seeds R 0 n) (fun a _ => hf.le (n/a))).trans ?_
  refine le_trans (sum_le_sum_of_subset ?_) ((Nat.le_add_left _ _).trans he.le)
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,Nat.Coprime.of_dvd_left hd (mem_filter.mp ha).2⟩

lemma table_mean (hr : 0 < R) (hl : ∀ x ∈ L, 0 < x) :
    Mean R (cost L) (value L) := by
  unfold Mean
  induction L with
  | nil => simp [total,cost,value]
  | cons x l ih =>
    have hx := hl x (by simp)
    have h := (initialLimit R x hr hx).add (ih fun a ha => hl a (by simp [ha]))
    have e (n) : total R (cost (x::l)) n = #(seeds R 0 (n/x)) + total R (cost l) n := by
      simp only [total,cost_cons,sum_add_distrib,← sum_filter, sum_const, smul_eq_mul,
        mul_one, threshold_count R n x hx]
    simp only [e,Nat.cast_add,add_div,value,List.map_cons,List.sum_cons,Rat.cast_add,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,mul_add,mul_one_div]
    exact h

lemma weight_pos (hr : 0 < R) : 0 < weight R := by
  have := Nat.totient_pos.mpr hr
  unfold weight
  positivity

lemma from_table (hm : 0 < M) (hk : 0 < k) (hf : Lower M k (cost L))
    (hl : ∀ x ∈ L, 0 < x) : (value L : ℝ) = series (cost L) :=
  mul_left_cancel₀ (weight_pos hm).ne' (tendsto_nhds_unique
    (table_mean hm hl) (hf.mean hk hm (dvd_refl M)))

lemma upper (hm : 0 < M) (hk : 0 < k) (hf : Lower M k f) :
    series f ≤ series (PrimeSet.tau M k) := by
  have ht : Lower M k (PrimeSet.tau M k) := ⟨PrimeSet.tau_mono M hk, fun _ => le_rfl⟩
  apply le_of_mul_le_mul_left _ (weight_pos hm)
  apply le_of_tendsto_of_tendsto' (hf.mean hk hm (dvd_refl M)) (ht.mean hk hm (dvd_refl M))
  intro n
  exact div_le_div_of_nonneg_right (by exact_mod_cast
    (show total M f n ≤ total M (PrimeSet.tau M k) n from sum_le_sum fun a _ => hf.le (n/a)))
    (by positivity)

def splice (M k t : ℕ) (L : List ℕ) (x : ℕ) :=
  if x ≤ t then cost L x else PrimeSet.tau M k x

lemma splice_lower (hk : 0 < k) (h : Lower M k (cost L)) :
    Lower M k (splice M k t L) := by
  constructor
  · intro x y hxy
    unfold splice
    split_ifs
    · exact h.mono hxy
    · exact (h.le x).trans (PrimeSet.tau_mono M hk hxy)
    · omega
    · exact PrimeSet.tau_mono M hk hxy
  · intro x
    unfold splice
    split
    · exact h.le _
    · exact le_rfl

def removed (p t : ℕ) (K L : List ℕ) :=
  (K ++ L.map (p * ·)).filter (· ≤ t)

lemma cost_removed (hp : 0 < p) (x : ℕ) :
    cost (removed p t K L) x = cost K (min t x) + cost L (min t x/p) := by
  rw [← cost_map hp,← cost_append]
  simp [cost,removed,List.filter_filter,le_min_iff,Bool.and_comm]

theorem pointwise (hp : p.Prime) (hc : p.Coprime M) (hk : 0 < k) (hf : Lower M k f)
    (fit : ∀ x ≤ t, f x = cost K x) (hl : Lower (p*M) k (cost L))
    (balance : L.length = cost K t + cost L (t/p)) (x : ℕ) :
    f x + splice (p*M) k t L (x/p) + cost L x ≤
      splice (p*M) k t L x + cost (removed p t K L) x := by
  rw [cost_removed hp.pos]
  by_cases h : x ≤ t
  · rw [min_eq_right h,fit _ h,splice,ite_eq_left ((Nat.div_le_self x p).trans h),splice,ite_eq_left h]
    omega
  · rw [min_eq_left (le_of_not_ge h),← balance,show splice (p*M) k t L x = _ from ite_eq_right h]
    have hh := Nat.add_le_add ((splice_lower (t := t) hk hl).le (x/p)) (hf.le x)
    have hh' := hh.trans (PrimeSet.split_cost hp hc hk x)
    have : cost L x ≤ L.length := List.length_filter_le _ _
    omega

end MasterThesis.Simplex.Propagation
