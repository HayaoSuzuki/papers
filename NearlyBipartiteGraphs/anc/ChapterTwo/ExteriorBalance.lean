module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace MasterThesis.ExteriorBalance

variable {V : Type*} {G : SimpleGraph V} {c : V → V → ℝ} {δ : ℝ}

def Apart (G : SimpleGraph V) (u v : V) : Prop := u ≠ v ∧ ¬ G.Adj u v

theorem Apart.symm {u v : V} (h : Apart G u v) : Apart G v u :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

/-- These hypotheses hold on a maximal triangle-free graph after
identifying vertices with equal open neighborhoods. -/
structure Reduced (G : SimpleGraph V) : Prop where
  triangle : ∀ {u v w}, G.Adj u v → G.Adj v w → ¬ G.Adj u w
  common : ∀ {u v}, Apart G u v → ∃ w, G.Adj u w ∧ G.Adj v w
  distinct : ∀ {u v}, (∀ w, G.Adj u w ↔ G.Adj v w) → u = v

theorem Reduced.private_neighbor (g : Reduced G) {u v} (h : Apart G u v) :
    ∃ w, G.Adj u w ∧ ¬ G.Adj v w := by
  by_contra hn
  have incl : ∀ w, G.Adj u w → G.Adj v w :=
    fun w uw => by_contradiction fun vw => hn ⟨w, uw, vw⟩
  apply h.1
  refine g.distinct fun w => ⟨incl w, fun vw => ?_⟩
  by_contra nw
  have uw : Apart G u w := ⟨fun e => h.2 (e.symm ▸ vw.symm), nw⟩
  obtain ⟨a, ua, wa⟩ := g.common uw
  exact g.triangle vw wa (incl a ua)

/-- Only symmetry and monotonicity under inclusion of the common
neighborhood are needed to propagate the local estimate. -/
structure Profile (G : SimpleGraph V) (c : V → V → ℝ) : Prop where
  symm : ∀ u v, c u v = c v u
  mono : ∀ {u v w}, (∀ z, G.Adj u z → G.Adj v z → G.Adj w z) → c u v ≤ c u w

def Local (G : SimpleGraph V) (c : V → V → ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃i u v⦄, G.Adj u v → ¬ G.Adj i u → ¬ G.Adj i v → c i u ≤ c i v + δ

/-- At most three applications of the local inequality suffice even
when the two nonneighbors have no common neighbor outside N(i). -/
theorem fixed_vertex (g : Reduced G) (p : Profile G c) (h : Local G c δ)
    (d : 0 ≤ δ) {i u v} (iu : Apart G i u) (iv : Apart G i v) :
    c i u ≤ c i v + 3*δ := by
  by_contra bad
  have uv : Apart G u v := by
    constructor
    · rintro rfl
      linarith
    · intro e
      linarith [h e iu.2 iv.2]
  have all_i : ∀ z, G.Adj u z → G.Adj v z → G.Adj i z := by
    intro z uz vz
    by_contra iz
    linarith [h uz iu.2 iz, h vz.symm iz iv.2]
  have small : c u v ≤ c i v := by
    rw [p.symm u v, p.symm i v]
    exact p.mono (fun z vz uz => all_i z uz vz)
  have all_u : ∀ z, G.Adj i z → G.Adj v z → G.Adj u z := by
    intro z iz vz
    by_contra uz
    linarith [p.symm u i, h iz iu.symm.2 uz, h vz.symm uz uv.2]
  obtain ⟨w, uw, iw⟩ := g.private_neighbor iu.symm
  have vw : Apart G v w :=
    ⟨fun eq => uv.2 (eq.symm ▸ uw), fun e => iw (all_i w uw e)⟩
  obtain ⟨z, vz, wz⟩ := g.common vw
  have iz : ¬G.Adj i z := fun e => g.triangle uw wz (all_u z e vz)
  linarith [h uw iu.2 iw, h wz iw iz, h vz.symm iz iv.2]

theorem all_pairs (g : Reduced G) (p : Profile G c) (h : Local G c δ)
    (d : 0 ≤ δ) {u v i j} (uv : Apart G u v) (ij : Apart G i j) :
    c u v ≤ c i j + 9*δ := by
  have step := @fixed_vertex V G c δ g p h d
  by_cases eq : u = i
  · subst u
    linarith [step uv ij]
  by_cases ui : G.Adj u i
  · by_cases vi : G.Adj v i
    · obtain ⟨w, uw, vw⟩ := g.private_neighbor uv
      have b : Apart G v w := ⟨fun e => uv.2 (e.symm ▸ uw), vw⟩
      have t : Apart G w i := ⟨fun e => vw (e.symm ▸ vi), g.triangle uw.symm ui⟩
      linarith [p.symm u v, step uv.symm b, p.symm v w, step b.symm t,
        p.symm w i, step t.symm ij]
    · have b : Apart G v i := ⟨fun e => uv.2 (e.symm ▸ ui), vi⟩
      linarith [p.symm u v, step uv.symm b, p.symm v i, step b.symm ij]
  · have b : Apart G u i := ⟨eq, ui⟩
    linarith [step uv b, p.symm u i, step b.symm ij]

theorem constant_codegree (g : Reduced G) (p : Profile G c) (h : Local G c 0)
    {u v i j} (uv : Apart G u v) (ij : Apart G i j) : c u v = c i j := by
  apply le_antisymm
  · simpa using all_pairs g p h le_rfl uv ij
  · simpa using all_pairs g p h le_rfl ij uv

/-- A reduced graph on at least three vertices cannot have a
dominating edge. -/
theorem outside (g : Reduced G) {u v w} (e : G.Adj u v) (wu : w ≠ u) (wv : w ≠ v) :
    ∃ z, Apart G u z ∧ Apart G v z := by
  by_cases a : G.Adj u w
  · have b : Apart G w v := ⟨wv, g.triangle a.symm e⟩
    obtain ⟨z, wz, vz⟩ := g.private_neighbor b
    exact ⟨z, ⟨fun f => vz (f ▸ e.symm), g.triangle a wz⟩,
      ⟨fun f => b.2 (f.symm ▸ wz), vz⟩⟩
  by_cases b : G.Adj v w
  · obtain ⟨z, wz, uz⟩ := g.private_neighbor (show Apart G w u from
      ⟨wu, fun a' => a a'.symm⟩)
    exact ⟨z, ⟨fun f => a (f.symm ▸ wz.symm), uz⟩,
      ⟨fun f => uz (f ▸ e), g.triangle b wz⟩⟩
  exact ⟨w, ⟨wu.symm, a⟩, ⟨wv.symm, b⟩⟩

end MasterThesis.ExteriorBalance
