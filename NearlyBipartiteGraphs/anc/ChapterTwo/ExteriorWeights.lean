module

public import ChapterTwo.ExteriorBalance
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.ExteriorWeights

open MasterThesis.ExteriorBalance Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def entry (u v : V) : ℝ := if G.Adj u v then 1 else 0

def degree (x : V → ℝ) (u : V) : ℝ := ∑ z, x z * entry G u z

def codegree (x : V → ℝ) (u v : V) : ℝ :=
  ∑ z, x z * entry G u z * entry G v z

omit [Fintype V] in
theorem entry_symm (u v : V) : entry G u v = entry G v u := by
  simp only [entry, show G.Adj u v ↔ G.Adj v u from ⟨fun e => e.symm, fun e => e.symm⟩]

theorem codegree_symm (x : V → ℝ) (u v : V) : codegree G x u v = codegree G x v u :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem profile {x : V → ℝ} (hx : ∀ u, 0 ≤ x u) :
    Profile G (codegree G x) := by
  refine ⟨codegree_symm G x, ?_⟩
  intro u v w incl
  refine sum_le_sum fun z _ => ?_
  by_cases a : G.Adj u z
  · by_cases b : G.Adj v z
    · simp [entry, a, b, incl z a b]
    · by_cases c : G.Adj w z <;> simp [entry, a, b, c, hx z]
  · simp [entry, a]

theorem diagonal (x : V → ℝ) (u : V) : codegree G x u u = degree G x u := by
  refine sum_congr rfl fun z _ => ?_
  by_cases uz : G.Adj u z <;> simp [entry, uz]

variable {G} {x : V → ℝ}

theorem edge_zero (g : Reduced G) (x : V → ℝ) {u v : V} (e : G.Adj u v) :
    codegree G x u v = 0 := by
  refine sum_eq_zero fun z _ => ?_
  by_cases vz : G.Adj v z
  · simp [entry, g.triangle e vz]
  · simp [entry, vz]

theorem positive_iff (hx : ∀ u, 0 < x u) (u v : V) :
    0 < codegree G x u v ↔ ∃ w, G.Adj u w ∧ G.Adj v w := by
  constructor
  · intro pos
    by_contra no
    have zero : codegree G x u v = 0 := by
      refine sum_eq_zero fun w _ => ?_
      by_cases a : G.Adj u w
      · simp [entry, show ¬ G.Adj v w from fun b => no ⟨w, a, b⟩]
      · simp [entry, a]
    exact (ne_of_gt pos) zero
  · rintro ⟨w,a,b⟩
    refine sum_pos' (fun z _ => ?_) ⟨w, mem_univ w, ?_⟩
    · by_cases zu : G.Adj u z <;> by_cases zv : G.Adj v z <;>
        simp [entry, zu, zv, (hx z).le]
    · simp [entry, a, b, hx w]

theorem private_gap (g : Reduced G) (hx : ∀ u, 0 < x u)
    {u v : V} (uv : Apart G u v) : codegree G x u v < degree G x u := by
  obtain ⟨w, uw, vw⟩ := g.private_neighbor uv
  refine sum_lt_sum (fun z _ => ?_) ⟨w, mem_univ w, ?_⟩
  · by_cases zu : G.Adj u z <;> by_cases zv : G.Adj v z <;>
      simp [entry, zu, zv, (hx z).le]
  · simp [entry, uw, vw, hx w]

/-- The weighted length-three walk matrix is symmetric. -/
theorem walk_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (u v : V) :
    ∑ z, x z * entry G u z * codegree G x z v =
      ∑ z, x z * entry G v z * codegree G x z u := by
  simp only [codegree, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [entry_symm G j i]
  ring

theorem walk_formula (g : Reduced G) {q : ℝ}
    (common : ∀ {i j}, Apart G i j → codegree G x i j = q) (u v : V) :
    ∑ z, x z * entry G u z * codegree G x z v =
      q * (degree G x u - codegree G x u v) +
        entry G u v * x v * (degree G x v - q) := by
  classical
  have f : ∀ z, codegree G x z v = q * (1 - entry G v z) +
      if v = z then degree G x v - q else 0 := by
    intro z
    by_cases vz : v = z
    · subst z
      rw [diagonal]
      simp [entry]
    · by_cases e : G.Adj v z
      · simp [entry, e, edge_zero g x e.symm, vz]
      · simp [entry, e, vz, common (show Apart G z v from ⟨Ne.symm vz, fun a => e a.symm⟩)]
  conv_lhs =>
    simp only [f, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  unfold degree codegree
  rw [← sum_sub_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring

/-- Under zero local variation, every nonedge has the same positive
codegree q. On nonedges the walk identity cancels q and on edges
it cancels the common degree minus q. -/
theorem uniform (g : Reduced G) (hx : ∀ u, 0 < x u)
    (h : Local G (codegree G x) 0) (third : ∀ u v : V, ∃ w, w ≠ u ∧ w ≠ v)
    {a b : V} (ab : Apart G a b) :
    (∀ u v, degree G x u = degree G x v) ∧ (∀ u v, x u = x v) := by
  let q := codegree G x a b
  have pos : 0 < q := (positive_iff hx _ _).mpr (g.common ab)
  have common : ∀ {i j}, Apart G i j → codegree G x i j = q :=
    fun ij => constant_codegree g (profile G fun i => (hx i).le) h ij ab
  have identity (u v : V) := walk_symm G x u v
  have on_nonedge {u v} (e : Apart G u v) : degree G x u = degree G x v := by
    have w := identity u v
    rw [walk_formula g common, walk_formula g common, codegree_symm G x v u] at w
    simp only [entry, ite_eq_right e.2, ite_eq_right e.symm.2, zero_mul, add_zero] at w
    exact sub_left_inj.mp (mul_left_cancel₀ pos.ne' w)
  have regular (u v) : degree G x u = degree G x v := by
    by_cases same : u = v
    · exact congrArg _ same
    by_cases e : G.Adj u v
    · obtain ⟨w, wu, wv⟩ := third u v
      obtain ⟨z, uz, vz⟩ := outside g e wu wv
      exact (on_nonedge uz).trans (on_nonedge vz).symm
    exact on_nonedge ⟨same, e⟩
  have on_edge {u v} (e : G.Adj u v) : x u = x v := by
    have gap : q < degree G x a := private_gap g hx ab
    have w := identity u v
    rw [walk_formula g common, walk_formula g common, codegree_symm G x v u,
      regular u a, regular v a, entry_symm G v u] at w
    simp only [entry, ite_eq_left e, one_mul, add_right_inj] at w
    exact mul_right_cancel₀ (sub_pos.mpr gap).ne' w.symm
  refine ⟨regular, fun u v => ?_⟩
  by_cases e : G.Adj u v
  · exact on_edge e
  by_cases same : u = v
  · exact congrArg _ same
  obtain ⟨w, uw, vw⟩ := g.common (show Apart G u v from ⟨same, e⟩)
  exact (on_edge uw).trans (on_edge vw).symm

end MasterThesis.ExteriorWeights
