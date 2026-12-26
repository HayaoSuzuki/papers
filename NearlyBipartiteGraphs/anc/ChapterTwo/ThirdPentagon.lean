module

public import ChapterTwo.ThirdHit
public import ChapterTwo.ExteriorRegular

@[expose] public section
namespace MasterThesis.ThirdPentagon

open MasterThesis.ThirdHit MasterThesis.ExteriorBalance MasterThesis.ExteriorWeights

variable {V : Type*} {G : SimpleGraph V}

def NoMatching (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v i j⦄, G.Adj u v → miss G u v i → miss G u v j → ¬ G.Adj i j

theorem independent_outside [Fintype V] (g : Reduced G) {x : V → ℝ} (hx : ∀ i, 0 < x i)
    (zero : ∀ u v w z, G.Adj u v → G.Adj u w → G.Adj u z → interaction G x u v w z = 0) :
    NoMatching G := by
  intro u v i j uv mi mj ij
  obtain ⟨w,z,uw,uz,h⟩ :=
    witness G hx (fun _ _ _ ab bc => g.triangle ab bc)
      (fun _ _ ab e => g.common ⟨ab,e⟩) uv mi mj ij
  exact h.ne' (zero u v w z uv uw uz)

theorem meet (h : NoMatching G) {u v i j} (uv : G.Adj u v)
    (mi : miss G u v i) (ij : G.Adj i j) (vj : ¬ G.Adj v j) : G.Adj u j := by
  by_contra uj
  exact h uv mi ⟨uj,vj⟩ ij

/-- A common neighbor on the first side forces every private neighbor there too. -/
theorem side (g : Reduced G) (h : NoMatching G) {u v i j w x}
    (uv : G.Adj u v) (mi : miss G u v i) (mj : miss G u v j)
    (uw : G.Adj u w) (iw : G.Adj i w) (jw : G.Adj j w)
    (ix : G.Adj i x) (jx : ¬ G.Adj j x) : G.Adj u x := by
  apply meet h uv mi ix
  exact h jw ⟨fun e => mj.2 e.symm,g.triangle uw.symm uv⟩ ⟨jx,g.triangle iw.symm ix⟩

theorem same_side (g : Reduced G) (h : NoMatching G) {u v i j w}
    (uv : G.Adj u v) (mi : miss G u v i) (mj : miss G u v j)
    (uw : G.Adj u w) (iw : G.Adj i w) (jw : G.Adj j w) : i = j := by
  by_contra ne
  have a : Apart G i j := ⟨ne,h uv mi mj⟩
  obtain ⟨x,ix,jx⟩ := g.private_neighbor a
  obtain ⟨y,jy,iy⟩ := g.private_neighbor a.symm
  have ux := side g h uv mi mj uw iw jw ix jx
  have uy := side g h uv mj mi uw jw iw jy iy
  exact h ix ⟨a.2, fun e => jx e.symm⟩ ⟨iy,g.triangle ux.symm uy⟩ jy

theorem unique (g : Reduced G) (h : NoMatching G) {u v i j}
    (uv : G.Adj u v) (mi : miss G u v i) (mj : miss G u v j) : i = j := by
  by_contra ne
  obtain ⟨w,iw,jw⟩ := g.common (show Apart G i j from ⟨ne,h uv mi mj⟩)
  by_cases vw : G.Adj v w
  · exact ne (same_side g h uv.symm ⟨mi.2,mi.1⟩ ⟨mj.2,mj.1⟩ vw iw jw)
  exact ne (same_side g h uv mi mj (meet h uv mi iw vw) iw jw)

/-- On the five-cycle u v w i z, u has exactly the two cycle neighbors. -/
theorem neighborhood (g : Reduced G) (h : NoMatching G) {u v w i z x}
    (uv : G.Adj u v) (vw : G.Adj v w) (wi : G.Adj w i) (iz : G.Adj i z)
    (zu : G.Adj z u) (ux : G.Adj u x) : x = v ∨ x = z := by
  by_cases ix : G.Adj i x
  · exact .inr (unique g h vw ⟨g.triangle uv.symm ux,g.triangle wi ix⟩
      ⟨g.triangle uv.symm zu.symm,g.triangle wi iz⟩)
  exact .inl (unique g h iz ⟨ix,g.triangle zu ux⟩
    ⟨g.triangle wi.symm vw.symm,g.triangle zu uv⟩)

def FiveCycle (G : SimpleGraph V) : Prop :=
  ∃ u v w i z, G.Adj u v ∧ G.Adj v w ∧ G.Adj w i ∧ G.Adj i z ∧ G.Adj z u ∧
    [u,v,w,i,z].Nodup ∧ (∀ x, x = u ∨ x = v ∨ x = w ∨ x = i ∨ x = z)

theorem spanning (g : Reduced G) (h : NoMatching G) {u v i} (uv : G.Adj u v)
    (ui : Apart G u i) (vi : Apart G v i) : FiveCycle G := by
  obtain ⟨w,vw,iw⟩ := g.common vi
  obtain ⟨z,uz,iz⟩ := g.common ui
  have uw : u ≠ w := by rintro rfl; exact ui.2 iw.symm
  have vz : v ≠ z := by rintro rfl; exact vi.2 iz.symm
  have wz : w ≠ z := by rintro rfl; exact g.triangle uv vw uz
  refine ⟨u,v,w,i,z,uv,vw,iw.symm,iz,uz.symm,?_,fun x => ?_⟩
  · simp [uv.ne,uw,ui.1,uz.ne,vw.ne,vi.1,vz,iw.ne.symm,wz,iz.ne]
  by_cases ux : G.Adj u x
  · rcases neighborhood g h uv vw iw.symm iz uz.symm ux with e | e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr (.inr e)))
  by_cases vx : G.Adj v x
  · rcases neighborhood g h uv.symm uz iz.symm iw vw.symm vx with e | e
    · exact .inl e
    · exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr (.inl (unique g h uv ⟨ux,vx⟩ ⟨ui.2,vi.2⟩))))

/-- Apply this on a component after identifying vertices with equal neighborhoods. -/
theorem classification [Fintype V] [DecidableRel G.Adj] (g : Reduced G) {x : V → ℝ}
    (hx : ∀ i, 0 < x i) (localZero : Local G (codegree G x) 0)
    (zero : ∀ u v w z, G.Adj u v → G.Adj u w → G.Adj u z → interaction G x u v w z = 0)
    (enough : ∀ u v : V, ∃ w, w ≠ u ∧ w ≠ v) {u v} (uv : G.Adj u v) :
    FiveCycle G ∧ (∀ a b, x a = x b) := by
  obtain ⟨w,wu,wv⟩ := enough u v
  obtain ⟨i,ui,vi⟩ := outside g uv wu wv
  exact ⟨spanning g (independent_outside g hx zero) uv ui vi,
    (uniform g hx localZero enough ui).2⟩

end MasterThesis.ThirdPentagon
