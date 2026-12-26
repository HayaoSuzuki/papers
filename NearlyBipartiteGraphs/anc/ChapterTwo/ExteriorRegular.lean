module

public import ChapterTwo.ExteriorWeights
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

@[expose] public section
noncomputable section
namespace MasterThesis.ExteriorRegular

open MasterThesis.ExteriorBalance MasterThesis.ExteriorWeights Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x : V → ℝ}

/-- A positive codegree propagates along walks outside a neighborhood. -/
theorem diameter_two (hx : ∀ u, 0 < x u) (h : Local G (codegree G x) 0)
    {u v} (path : G.Reachable u v) (uv : Apart G u v) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  apply (positive_iff hx u v).mp
  rw [SimpleGraph.reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact (uv.1 rfl).elim
  | @tail a b _ e ih =>
    by_cases ua : G.Adj u a
    · exact (positive_iff hx _ _).mpr ⟨a, ua, e.symm⟩
    have neq : u ≠ a := fun f => uv.2 (f.symm ▸ e)
    exact lt_of_lt_of_le (ih ⟨neq, ua⟩) (by simpa using h e ua uv.2)

theorem degree_count (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    (h : ∀ i j, x i = x j) (a i : V) :
    degree G x i = (G.degree i : ℝ) * x a := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← nsmul_eq_mul, ← sum_const]
  rw [show G.neighborFinset i = univ.filter (G.Adj i) by ext; simp, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : G.Adj i z <;> simp [entry, e, h z a]

theorem common_count (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    (h : ∀ i j, x i = x j) (a i j : V) :
    codegree G x i j = (Fintype.card (G.commonNeighbors i j) : ℝ) * x a := by
  classical
  rw [← Set.toFinset_card, ← nsmul_eq_mul, ← sum_const]
  rw [show (G.commonNeighbors i j).toFinset = univ.filter (fun z => G.Adj i z ∧ G.Adj j z)
    by ext; rw [Set.mem_toFinset]; simp [SimpleGraph.commonNeighbors], sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : G.Adj i z <;> by_cases f : G.Adj j z <;> simp [entry, e, f, h z a]

/-- The nontrivial connected twin-free case of the classification. -/
theorem strongly_regular (hx : ∀ u, 0 < x u) (h : Local G (codegree G x) 0)
    (conn : G.Preconnected)
    (tf : ∀ {u v w}, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (distinct : ∀ {u v}, (∀ w, G.Adj u w ↔ G.Adj v w) → u = v)
    (third : ∀ u v : V, ∃ w, w ≠ u ∧ w ≠ v) {a b : V} (ab : Apart G a b) :
    (∀ i j, x i = x j) ∧
      G.IsSRGWith (Fintype.card V) (G.degree a) 0 (Fintype.card (G.commonNeighbors a b)) := by
  have g : Reduced G := ⟨tf, fun uv => diameter_two hx h (conn _ _) uv, distinct⟩
  obtain ⟨reg, equal⟩ := uniform g hx h third ab
  have counts := common_count G x equal a
  refine ⟨equal, rfl, ?_, ?_, ?_⟩
  · intro i
    have eq := reg i a
    rw [degree_count G x equal a i, degree_count G x equal a a] at eq
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (hx a).ne' eq)
  · intro i j ij
    have eq := edge_zero g x ij
    rw [counts i j] at eq
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (hx a).ne')
  · intro i j ne na
    have eq := constant_codegree g (profile G fun i => (hx i).le) h
      (show Apart G i j from ⟨ne,na⟩) ab
    rw [counts i j, counts a b] at eq
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (hx a).ne' eq)

end MasterThesis.ExteriorRegular
