module

public import ChapterTwo.ExteriorWeights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace MasterThesis.PentagonWalks

open MasterThesis.ExteriorWeights Finset

theorem three_masses {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a + b + c)^3 / 27 := by
  have h : 0 ≤ 4*(a+b)+c := by positivity
  linarith only [mul_nonneg (sq_nonneg (a+b-2*c)) h, mul_nonneg (sq_nonneg (a-b)) hc]

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)

def near (u i : V) := x i * entry G u i

def far (u v j : V) := if G.Adj u j ∨ G.Adj v j then 0 else x j

def term (u v i j k : V) :=
  near G x u i * (x j * entry G i j * entry G k j) * near G x v k

def walks (u v : V) := ∑ i, ∑ j, ∑ k, term G x u v i j k

variable {G x}

omit [Fintype V] in
theorem near_nonneg (hx : ∀ i, 0 ≤ x i) (G : SimpleGraph V) [DecidableRel G.Adj]
    (u i : V) : 0 ≤ near G x u i := by
  unfold near entry
  split <;> simp [hx]

omit [Fintype V] in
theorem far_nonneg (hx : ∀ i, 0 ≤ x i) (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v j : V) : 0 ≤ far G x u v j := by
  unfold far
  split <;> simp [hx]

variable (tf : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c)
include tf

theorem partition (x : V → ℝ) {u v} (uv : G.Adj u v) :
    (∑ i, near G x u i) + (∑ i, far G x u v i) + (∑ i, near G x v i) = ∑ i, x i := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases vi : G.Adj v i
  · simp [near, far, entry, vi, tf uv vi]
  by_cases ui : G.Adj u i <;> simp [near, far, entry, ui, vi]

omit [Fintype V] in
/-- The middle vertex of a four-step walk is outside both neighborhoods. -/
theorem bound_term (hx : ∀ i, 0 ≤ x i) (u v i j k : V) :
    term G x u v i j k ≤ near G x u i * far G x u v j * near G x v k := by
  have pos := mul_nonneg (mul_nonneg (near_nonneg hx G u i) (far_nonneg hx G u v j))
    (near_nonneg hx G v k)
  by_cases a : G.Adj u i
  · by_cases b : G.Adj i j
    · by_cases c : G.Adj k j
      · by_cases d : G.Adj v k
        · simp [term, far, entry, b, c, tf a b, tf d c]
        · simp [term, near, entry, d]
      · simpa [term, entry, c] using pos
    · simpa [term, entry, b] using pos
  simp [term, near, entry, a]

theorem edge_bound (hx : ∀ i, 0 ≤ x i) {u v} (uv : G.Adj u v) :
    walks G x u v ≤ (∑ i, x i)^3 / 27 := by
  have h := three_masses (sum_nonneg (s := univ) fun i _ => near_nonneg hx G u i)
    (sum_nonneg (s := univ) fun j _ => far_nonneg hx G u v j)
    (sum_nonneg (s := univ) fun k _ => near_nonneg hx G v k)
  rw [partition tf x uv] at h
  apply le_trans _ h
  rw [walks, sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [show near G x u i * (∑ j, far G x u v j) =
    ∑ j, near G x u i * far G x u v j by rw [mul_sum], sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun k _ => bound_term tf hx u v i j k

end MasterThesis.PentagonWalks
