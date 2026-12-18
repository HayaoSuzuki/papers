module
public import ChapterOne.Section1_3.«1_4».Progressions
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Density
open Finset Filter Topology

lemma splitSeeds (r a b : ℕ) (h : a ≤ b) :
    #(seeds r 0 b) = #(seeds r 0 a) + #(seeds r a b) := by
  unfold seeds
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) h, filter_union, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro i hi hj
  exact (mem_Ioc.mp (mem_filter.mp hj).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hi).1).2

lemma periods (r t : ℕ) : #(seeds r 0 (t*r)) = t * r.totient := by
  induction t with
  | zero => simp [seeds]
  | succ t ih =>
    rw [Nat.succ_mul, Nat.succ_mul, splitSeeds r (t*r) _ (by omega), ih]
    have he : Ioc (t*r) (t*r+r) = Ico (t*r+1) (t*r+1+r) := by
      ext; simp; omega
    unfold seeds
    rw [he, Nat.filter_Ico_card_eq_of_periodic _ _ _ (fun x => propext Nat.coprime_add_self_right),
      Nat.count_eq_card_filter_range, Nat.totient_eq_card_coprime]

lemma periodBounds (r a n : ℕ) (hr : 0 < r) :
    n/(a*r)*r.totient ≤ #(seeds r 0 (n/a)) ∧
    #(seeds r 0 (n/a)) ≤ (n/(a*r)+1)*r.totient := by
  rw [← Nat.div_div_eq_div_mul, ← periods, ← periods]
  have mono : Monotone (fun t => #(seeds r 0 t)) := by
    intro u v h
    dsimp
    rw [splitSeeds r u v h]
    omega
  exact ⟨mono (Nat.div_mul_le_self _ _), mono (by rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hr).le)⟩

lemma quotientLimit (b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (↑(n/b) : ℝ) / n) atTop (𝓝 (1 / (b : ℝ))) := by
  have e : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ) / b)).sub e :
      Tendsto (fun n : ℕ => (1 : ℝ) / b - 1 / n) atTop _) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (n : ℝ) < b * ((↑(n/b) : ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ n hb
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (b : ℝ) * ↑(n/b) ≤ n := by exact_mod_cast Nat.mul_div_le n b
    field_simp
    linarith

def weight (r : ℕ) : ℝ := (r.totient : ℝ) / r

lemma initialLimit (r a : ℕ) (hr : 0 < r) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (#(seeds r 0 (n/a)) : ℝ) / n) atTop (𝓝 (weight r / a)) := by
  have h := quotientLimit (a*r) (by positivity)
  have e : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have eq : weight r / a = 1 / (↑(a*r) : ℝ) * r.totient := by
    unfold weight; push_cast; field_simp
  rw [eq]
  have h' := h.add e
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.mul_const _) (h'.mul_const _) ?_ ?_
  · filter_upwards with n
    have := (periodBounds r a n hr).1
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast this
  · filter_upwards with n
    have := (periodBounds r a n hr).2
    rw [← add_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast this

def dyadic (d l : ℕ) := weight 2 / (↑(2^(l*(d+1)+d) : ℕ) : ℝ)
def row (d m : ℕ) := weight (modulus m) / (↑(p (m+1)^d) : ℝ) -
  weight (modulus m) / (↑(stop m ^ d) : ℝ)

lemma modpos (m : ℕ) : 0 < modulus m := by
  unfold modulus
  split
  · decide
  · exact primorial_pos _

lemma rowLimit (d m : ℕ) :
    Tendsto (fun n : ℕ => (#(S n d m) : ℝ) / n) atTop (𝓝 (row d m)) := by
  have hp := (prime (m+1)).pos
  have ht := hp.trans (stops m).1
  have h := (initialLimit (modulus m) (p (m+1)^d) (modpos m) (by positivity)).sub
    (initialLimit (modulus m) (stop m ^ d) (modpos m) (by positivity))
  apply h.congr'
  filter_upwards with n
  have le : n / stop m ^ d ≤ n / p (m+1)^d :=
    Nat.div_le_div_left (Nat.pow_le_pow_left (stops m).1.le d) (by positivity)
  dsimp [S]
  rw [splitSeeds _ _ _ le, Nat.cast_add, add_div, add_sub_cancel_left]

def countA (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact #((Ioc 0 n).filter (fun a => a ∈ A))

def upperDensity (A : Set ℕ) : ℝ := limsup (fun n : ℕ => (countA A n : ℝ) / n) atTop

lemma finiteBound {A : Set ℕ} {d : ℕ} (hf : GPFree A (d+1)) (hd : 0 < d) (L M : ℕ) :
    upperDensity A ≤ 1 - ((∑ l ∈ range L, dyadic d l) + ∑ m ∈ range M, row d m) := by
  classical
  have hx : Tendsto (fun n : ℕ => ∑ l ∈ range L, (#(X n d l) : ℝ) / n)
      atTop (𝓝 (∑ l ∈ range L, dyadic d l)) :=
    tendsto_finsetSum _ (fun l _ => initialLimit 2 (2^(l*(d+1)+d)) (by decide) (by positivity))
  have hy : Tendsto (fun n : ℕ => ∑ m ∈ range M, (#(S n d m) : ℝ) / n)
      atTop (𝓝 (∑ m ∈ range M, row d m)) :=
    tendsto_finsetSum _ (fun m _ => rowLimit d m)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hx.add hy)
  rw [← h.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) h.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not, Nat.card_Ioc, Nat.sub_zero]
  have hpack := Nat.add_le_add_left (packing hf hd n L M) (countA A n)
  rw [hc] at hpack
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  rw [ le_sub_iff_add_le, ← add_div, ← add_div,
    div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hpack

end MasterThesis.Density
