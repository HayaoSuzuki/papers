module

public import ChapterTwo.IndependentSets
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.RootExtension

open MasterThesis.IndependentSets

variable {V U I : Type*} (G : SimpleGraph V)

/-- Every nonedge between distinct vertices has a witness of length two. -/
def Filled := ∀ ⦃u v⦄, u ≠ v → ¬ G.Adj u v → ∃ r, G.Adj u r ∧ G.Adj v r

def Outside (v r : V) := r ≠ v ∧ ¬ G.Adj v r

theorem independent (tf : Free G) {v x y : V} (hx : G.Adj v x) (hy : G.Adj v y) :
    ¬ G.Adj x y := tf hx.symm hy

/-- A neighbor w of v meets the residual graph in a maximal independent set. -/
theorem maximal (tf : Free G) (fill : Filled G) {v w r : V}
    (vw : G.Adj v w) (out : Outside G v r) (miss : ¬ G.Adj w r) :
    ∃ z, Outside G v z ∧ G.Adj w z ∧ G.Adj r z := by
  have ne : w ≠ r := by rintro rfl; exact out.2 vw
  obtain ⟨z,wz,rz⟩ := fill ne miss
  have zv : z ≠ v := by rintro rfl; exact out.2 rz.symm
  exact ⟨z,⟨zv,tf vw wz⟩,wz,rz⟩

/-- For an adjacent pair, the residual sets decide every edge across the two sides. -/
theorem across (tf : Free G) (fill : Filled G) {u v i j : V} (uv : G.Adj u v)
    (ui : G.Adj u i) (vj : G.Adj v j) :
    G.Adj i j ↔ ¬ ∃ r, Outside G u r ∧ Outside G v r ∧ G.Adj i r ∧ G.Adj j r := by
  constructor
  · rintro ij ⟨r,_,_,ir,jr⟩
    exact tf ij jr ir
  intro none
  by_contra miss
  have ne : i ≠ j := by rintro rfl; exact tf uv vj ui
  obtain ⟨r,ir,jr⟩ := fill ne miss
  have ru : r ≠ u := by rintro rfl; exact tf uv.symm jr.symm vj
  have rv : r ≠ v := by rintro rfl; exact tf uv ir.symm ui
  exact none ⟨r,⟨ru,tf ui ir⟩,⟨rv,tf vj jr⟩,ir,jr⟩

/-- Identifying distinct vertices would create a loop or a triangle. -/
theorem injective (fill : Filled G)
    (sep : ∀ u v, u ≠ v → ∃ r, G.Adj u r ∧ ¬ G.Adj v r)
    (H : SimpleGraph U) (tf : Free H) (f : V → U)
    (map : ∀ ⦃a b⦄, G.Adj a b → H.Adj (f a) (f b)) : Function.Injective f := by
  intro u v eq
  by_contra ne
  obtain ⟨r,ur,vr⟩ := sep u v ne
  have rv : r ≠ v := by
    rintro rfl
    have loop := map ur
    rw [eq] at loop
    exact H.irrefl loop
  obtain ⟨s,vs,rs⟩ := fill rv.symm vr
  have edge := map vs
  rw [← eq] at edge
  exact tf (map ur) (map rs) edge

/-- Vertices on the independent side may use arbitrary allowed neighborhoods.
The old graph can contain an isolated vertex for the apex. -/
theorem map_iff [Nonempty U] [Nonempty I] (F : SimpleGraph U) (N : I → Set U) :
    (∃ f : V → U ⊕ I, ∀ ⦃u v⦄, G.Adj u v → (extend F N).Adj (f u) (f v)) ↔
    ∃ (W : Set V) (g : V → U),
      (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) ∧
      (∀ u ∉ W, ∀ v ∉ W, G.Adj u v → F.Adj (g u) (g v)) ∧
      (∀ u ∈ W, ∃ i, ∀ v, G.Adj u v → g v ∈ N i) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    let W := {u | ∃ i, f u = Sum.inr i}
    let g (u) := Sum.elim id (fun _ => Classical.arbitrary U) (f u)
    have left (u) (hu : u ∉ W) : f u = Sum.inl (g u) := by
      unfold g
      cases h : f u with
      | inl a => rfl
      | inr i => exact (hu ⟨i,h⟩).elim
    have ind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := by
      rintro u ⟨i,hi⟩ v ⟨j,hj⟩ uv
      have e := hf uv
      rw [hi,hj] at e
      exact e
    refine ⟨W,g,ind,?_,?_⟩
    · intro u hu v hv uv
      have e := hf uv
      rw [left u hu,left v hv] at e
      exact e
    · rintro u ⟨i,hi⟩
      refine ⟨i,fun v uv => ?_⟩
      have hv : v ∉ W := fun h => ind u ⟨i,hi⟩ v h uv
      have e := hf uv
      rw [hi,left v hv] at e
      exact e
  rintro ⟨W,g,ind,base,extra⟩
  let t (u) := if hu : u ∈ W then Classical.choose (extra u hu) else Classical.arbitrary I
  have edge (u) (hu : u ∈ W) (v) (uv : G.Adj u v) : g v ∈ N (t u) := by
    simpa [t,hu] using Classical.choose_spec (extra u hu) v uv
  refine ⟨fun u => if u ∈ W then Sum.inr (t u) else Sum.inl (g u), ?_⟩
  intro u v uv
  by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> simp only [hu,hv,ite_true,ite_false]
  · exact (ind u hu v hv uv).elim
  · exact edge u hu v uv
  · exact edge v hv u uv.symm
  · exact base u hu v hv uv

theorem budget {M e : ℝ} (lo : 0 ≤ e) (he : e ≤ M)
    (err : e ≤ 1/2500) (density : M ≤ 3197/20000) :
    ∃ t : ℝ, 0 ≤ t ∧ e ≤ t ∧ t ≤ M ∧ M-t ≤ 15945/100000 ∧ t ≤ 1/2500 := by
  refine ⟨max e (M-15945/100000),lo.trans (le_max_left _ _),le_max_left _ _,
    max_le he (by linarith), ?_,max_le err (by linarith)⟩
  linarith only [le_max_right e (M-15945/100000)]

theorem restore {covered extra : ℝ} (cut : covered < 3960/100000)
    (bound : extra ≤ 1/2500) : covered + extra < 1/25 := by
  linarith

end MasterThesis.RootExtension
