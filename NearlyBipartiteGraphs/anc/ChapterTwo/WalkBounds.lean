module

public import ChapterTwo.WalkRainbow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.WalkBounds
open WalkOrder WalkMoments WalkPacking DiagonalCount

def c : ℝ := 263 / 2000

/-- The largest symmetrized integer sums in the two density intervals. -/
theorem two_intervals (u : ℝ) (h : u * 907200000000000000000000000 ≤
    max (-787926897636964081608000000 : ℝ) (-789215818418235209068800000)) :
    1 + u < c := by
  norm_num [max_def] at h
  unfold c
  linarith

/-- A single path at a time. The grouped selection improves these sizes. -/
theorem greedy_sizes : Threshold 6 1360 27 c ∧ Threshold 7 2200 27 c ∧
    Threshold 8 8000 27 c := by
  refine ⟨?_,?_,?_⟩ <;> intro d hd hd' <;>
    interval_cases d <;> norm_num [room,c]

def limit (k : ℕ) (n : ℝ) (a b : ℕ) : Prop :=
  let z : ℝ := 27 * ((k-3 + k*a/2 + k*b/2 : ℕ) : ℝ) / n
  z ≤ 1 ∧ (k-1 : ℝ)*c ≤ (a+1 : ℝ)*(1-z)^2

def groups (k : ℕ) (n : ℝ) : Prop :=
  limit k n 0 1 ∧ limit k n 1 2 ∧ limit k n 2 (k-1) ∧
    4 * ((k*(k-1)/2 : ℕ) : ℝ) ≤ 3 * n / 25

theorem group_sizes : groups 6 1220 ∧ groups 7 1780 ∧ groups 8 6000 := by
  norm_num [groups,limit,c]

variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {x : V → V → V → ℝ}

theorem eight (h : Controlled G x 27) (sym : ∀ u v, x u v = x v u)
    (cost : ∑ u, ∑ v, raw G x u v < (Fintype.card V : ℝ)^2 * c) :
    ∃ f : Fin 8 → V, Function.Injective f ∧
      ∀ i j, i ≠ j → G.Adj (f i) (f j) ∨ (middles G (f i,f j)).Nonempty := by
  obtain ⟨f,inj,rows⟩ := select_vertices (Fin 8) h sym cost (by norm_num [c])
  refine ⟨f,inj,fun i j ne => linked h _ _ ?_⟩
  exact (WalkSelection.entry_le _ (loss_nn G x) f ne.symm).trans_lt
    ((rows i).trans_le (by norm_num [c]))

theorem odd_paths (h : Controlled G x 27) (sym : ∀ u v, x u v = x v u)
    (cost : ∑ u, ∑ v, raw G x u v < (Fintype.card V : ℝ)^2 * c)
    {r : ℕ} (hr : 1 ≤ r) (large : 8000*r ≤ Fintype.card V) :
    ∃ f : Fin 8 → V, Function.Injective f ∧ Pack G f r :=
  subdivision _ h sym cost (by norm_num [c]) (by norm_num) hr (by norm_num : 0 < 8000)
    (by norm_num) (by simpa using greedy_sizes.2.2) large

end MasterThesis.WalkBounds
