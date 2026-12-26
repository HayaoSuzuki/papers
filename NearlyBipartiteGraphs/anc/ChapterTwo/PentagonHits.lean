module

public import ChapterTwo.PentagonWalks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace MasterThesis.PentagonHits

open MasterThesis.ExteriorWeights MasterThesis.PentagonWalks Finset

variable {V : Type*} [Fintype V]

abbrev Weight (V : Type*) := V → V → V → V → V → ℝ

def total (f : Weight V) := ∑ u, ∑ v, ∑ i, ∑ j, ∑ k, f u v i j k

def rotate (f : Weight V) : Weight V := fun u v i j k => f v i j k u

theorem rotate_total (f : Weight V) : total (rotate f) = total f := by
  unfold total rotate
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem total_add (f g : Weight V) :
    total (fun u v i j k => f u v i j k + g u v i j k) = total f + total g := by
  simp only [total, sum_add_distrib]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)

def cycle : Weight V := fun u v i j k =>
  x u * x v * entry G u v * term G x v u i j k

omit [Fintype V] in
theorem rotate_cycle : rotate (cycle G x) = cycle G x := by
  funext u v i j k
  unfold rotate cycle term near
  rw [entry_symm G j k, entry_symm G v u]
  ring

variable (d : V → V → Bool)

def first (f : Weight V) : Weight V :=
  fun u v i j k => if d u v then f u v i j k else 0

def removed := ∑ u, ∑ v, if d u v then x u * x v * entry G u v else 0

private theorem hit {a : ℝ} (ha : 0 ≤ a) {p q r s t : Bool}
    (h : a ≠ 0 → p ∨ q ∨ r ∨ s ∨ t) :
    a ≤ (if p then a else 0) + (if q then a else 0) + (if r then a else 0) +
      (if s then a else 0) + (if t then a else 0) := by
  by_cases z : a = 0
  · simp [z]
  have nonneg (v : Bool) : 0 ≤ (if v then a else 0) := by split <;> simp [ha]
  rcases h z with h | h | h | h | h <;>
    linarith only [nonneg p, nonneg q, nonneg r, nonneg s, nonneg t,
      show (if _ then a else 0) = a from ite_eq_left h]

/-- A five-cycle may be charged to several deleted edges. The five
positions give the same total charge even for unequal vertex masses. -/
theorem all_hits (hx : ∀ i, 0 ≤ x i)
    (cover : ∀ u v i j k, cycle G x u v i j k ≠ 0 →
      d u v ∨ d v i ∨ d i j ∨ d j k ∨ d k u) :
    total (cycle G x) ≤ 5 * total (first d (cycle G x)) := by
  let f := first d (cycle G x)
  let g := rotate f
  let h := rotate g
  let l := rotate h
  let m := rotate l
  have rot (a b c e w : V) : cycle G x b c e w a = cycle G x a b c e w := by
    exact congrFun (congrFun (congrFun (congrFun (congrFun (rotate_cycle G x) a) b) c) e) w
  have bound : total (cycle G x) ≤ total (fun u v i j k =>
      f u v i j k + g u v i j k + h u v i j k + l u v i j k + m u v i j k) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun i _ =>
      sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    simp only [f, g, h, l, m, rotate, first]
    rw [rot j k u v i, rot i j k u v, rot v i j k u, rot u v i j k]
    apply hit _ (cover u v i j k)
    have en (a b : V) : 0 ≤ entry G a b := by unfold entry; split <;> simp
    unfold cycle term near
    exact mul_nonneg (mul_nonneg (mul_nonneg (hx u) (hx v)) (en u v))
      (mul_nonneg (mul_nonneg (mul_nonneg (hx i) (en v i))
        (mul_nonneg (mul_nonneg (hx j) (en i j)) (en k j))) (mul_nonneg (hx k) (en u k)))
  rw [total_add, total_add, total_add, total_add] at bound
  simp only [m, l, h, g, rotate_total] at bound
  change total (cycle G x) ≤ 5 * total f
  linarith only [bound]

theorem charge_bound (hx : ∀ i, 0 ≤ x i)
    (tf : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) :
    total (first d (cycle G x)) ≤ removed G x d * ((∑ i, x i)^3 / 27) := by
  rw [removed, sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  by_cases hd : d u v
  · by_cases uv : G.Adj u v
    · simp only [first, cycle, hd, ite_true, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (edge_bound tf hx uv.symm)
        (by simp [entry, uv, mul_nonneg (hx u) (hx v)])
    simp [first, cycle, hd, entry, uv]
  simp [first, hd]

variable (hx : ∀ i, 0 ≤ x i)
  (tf : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c)
include hx tf

/-- The mass of deleted edges is counted in both directions. -/
theorem cover_cost
    (cover : ∀ u v i j k, cycle G x u v i j k ≠ 0 →
      d u v ∨ d v i ∨ d i j ∨ d j k ∨ d k u) :
    total (cycle G x) ≤ 5 * removed G x d * ((∑ i, x i)^3 / 27) := by
  linarith only [all_hits G x d hx cover, charge_bound G x d hx tf]

/-- A positive term remains when the bound for the deleted mass falls
strictly below the ordered five-cycle count. -/
theorem survives {W L E : ℝ} (mass : ∑ i, x i = W)
    (lower : L < total (cycle G x)) (budget : removed G x d ≤ 2 * E)
    (gap : 10 * E * (W^3 / 27) ≤ L) :
    ∃ u v i j k, cycle G x u v i j k ≠ 0 ∧
      ¬(d u v ∨ d v i ∨ d i j ∨ d j k ∨ d k u) := by
  by_contra failure
  have cover : ∀ u v i j k, cycle G x u v i j k ≠ 0 →
      d u v ∨ d v i ∨ d i j ∨ d j k ∨ d k u := by
    intro u v i j k h
    by_contra nope
    exact failure ⟨u, v, i, j, k, h, nope⟩
  have h := cover_cost G x d hx tf cover
  rw [mass] at h
  have hw : 0 ≤ W := mass ▸ sum_nonneg (s := univ) fun i _ => hx i
  linarith only [lower, gap, h, mul_le_mul_of_nonneg_right budget
    (show 0 ≤ W^3 / 27 by positivity)]

/-- (deleted vertex mass, ordered cycle threshold, deleted edge mass).
The thresholds themselves are checked by the finite sample computation. -/
def budgets : List (ℝ × ℝ × ℝ) :=
  [(4/25, 1/54000, 1/12000), (1/6, 43/4000000, 1/20000),
    (17/100, 1/150000, 1/32000), (7/40, 3/2000000, 1/140000),
    (9/50, 1/3000000, 1/625000)]

omit hx tf in
theorem budget_gap {s L E : ℝ} (row : (s, L, E) ∈ budgets) :
    10 * E * ((1-s)^3 / 27) < L := by
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
  rcases row with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    norm_num

theorem mixed_deletion {s L E : ℝ} (row : (s, L, E) ∈ budgets)
    (mass : ∑ i, x i = 1-s) (lower : L < total (cycle G x))
    (budget : removed G x d ≤ 2 * E) :
    ∃ u v i j k, cycle G x u v i j k ≠ 0 ∧
      ¬(d u v ∨ d v i ∨ d i j ∨ d j k ∨ d k u) :=
  survives G x d hx tf mass lower budget (budget_gap row).le

end MasterThesis.PentagonHits
