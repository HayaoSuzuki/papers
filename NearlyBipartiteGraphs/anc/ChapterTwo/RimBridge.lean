module
public import ChapterTwo.RimCuts
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k n : ℕ} {C : ℤ → V}

lemma on_band (h : Circuit G m C) (hm : 0 < m) (i : ℤ) : C i ∈ band G C m 1 := by
  have per : Function.Periodic C (m:ℤ) := h.period
  have lo := Int.emod_nonneg i (by omega : (m:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos i (by omega : (0:ℤ) < m)
  let j : Fin m := ⟨(i%m).toNat,by omega⟩
  have eq : C i = C j.val := by
    have id : (j.val:ℤ) = i - (i/m) • (m:ℤ) := by
      rw [zsmul_eq_mul,Int.cast_id,mul_comm,← Int.emod_def]
      exact Int.toNat_of_nonneg lo
    rw [id,per.sub_zsmul_eq]
  rw [eq,mem_band]
  refine ⟨j,?_,?_⟩
  · have e := h.step (j.val-1)
    rw [sub_add_cancel] at e
    simpa using one e.symm
  simpa using one (h.step j.val)

omit [Fintype V] in
lemma induced_girth (hg : OddGirthAtLeast G m) (S : Set V) :
    OddGirthAtLeast (G.induce S) m := by
  let e : G.induce S ↪g G := .induce _
  intro x w hw ho
  have hl := Walk.length_map e.toHom w
  exact hl ▸ hg _ (w.map e.toHom) (hw.map e.injective) (by rwa [hl])

/-- An induced side lying between the first band and its closed neighborhood. -/
def Side (G : SimpleGraph V) (m : ℕ) (C : ℤ → V) (S : Set V) :=
  (∀ x ∈ band G C m 1, x ∈ S) ∧
    ∀ x ∈ S, x ∉ band G C m 1 → ∃ y ∈ band G C m 1, G.Adj x y

lemma count_band (G : SimpleGraph V) (C : ℤ → V) (m : ℕ) :
    #(band G C m 1) + leftOver G C m 1 = Fintype.card V :=
  card_add_card_compl _

lemma restrict_band (h : Circuit G m C) (hm : 0 < m) {S : Set V}
    (side : Side G m C S) :
    ∃ D : ℤ → ↥S, Circuit (G.induce S) m D ∧
      dominates (G.induce S) (band (G.induce S) D m 2) ∧
      leftOver (G.induce S) D m 1 + Fintype.card V ≤
        leftOver G C m 1 + Fintype.card ↥S := by
  let D : ℤ → ↥S := fun i => ⟨C i,side.1 _ (on_band h hm i)⟩
  have hd : Circuit (G.induce S) m D := ⟨fun i => h.step i,fun i => Subtype.ext (h.period i)⟩
  have incl (x : ↥S) (hx : x.val ∈ band G C m 1) : x ∈ band (G.induce S) D m 1 := by
    obtain ⟨j,⟨u,hu⟩,⟨v,hv⟩⟩ := mem_band.mp hx
    exact mem_band.mpr ⟨j,one (induce_adj.mpr (Walk.adj_of_length_eq_one hu)),
      one (induce_adj.mpr (Walk.adj_of_length_eq_one hv))⟩
  refine ⟨D,hd,dominates.mono ?_ (nested hd),?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := side.2 x x.property (fun a => hx (incl x a))
    exact ⟨⟨y,side.1 y hy⟩,incl _ hy,e⟩
  have le : #(band G C m 1) ≤ #(band (G.induce S) D m 1) := by
    apply le_trans _ (card_image_le (f:=fun x : ↥S => x.val))
    apply card_le_card
    intro x hx
    exact mem_image.mpr ⟨⟨x,side.1 _ hx⟩,incl _ hx,rfl⟩
  have a := count_band G C m
  have b := count_band (G.induce S) D m
  omega

theorem side_bound (h : Circuit G (2*k+1) C) (hg : OddGirthAtLeast G (2*k+1))
    (hm : 41 ≤ 2*k+1) {S : Set V} (side : Side G (2*k+1) C S)
    (few : 10*(2*k+1)*leftOver G C (2*k+1) 1 ≤ 13*Fintype.card V) :
    Sharp (G.induce S) k := by
  obtain ⟨D,hd,dom,le⟩ := restrict_band h (by omega) side
  apply near_cycle hd (induced_girth hg S) ⟨k,rfl⟩ hm dom
  have size : Fintype.card ↥S ≤ Fintype.card V := Fintype.card_subtype_le (fun v => v ∈ S)
  have more : 3*Fintype.card ↥S + 20*k*Fintype.card V ≥
      3*Fintype.card V + 20*k*Fintype.card ↥S := by
    have inc := Nat.mul_le_mul_left (20*k-3) size
    have eq : 20*k = (20*k-3)+3 := by omega
    rw [eq]
    linarith only [inc]
  linarith only [few,Nat.mul_le_mul_left (10*(2*k+1)) le,more]

theorem forced_cut (h : Circuit G (2*k+1) C) (hg : OddGirthAtLeast G (2*k+1))
    (hm : 41 ≤ 2*k+1) (he : Expands G k n)
    (few : 10*(2*k+1)*leftOver G C (2*k+1) 1 ≤ 13*Fintype.card V)
    {S : Set V} (side : Side G (2*k+1) C S) {r : ℝ} (cut : Cut G S r) :
    2*(Fintype.card ↥S:ℝ)*(n-Fintype.card ↥S) < ((2*k+1:ℕ):ℝ)^2*r := by
  have ne : S.Nonempty := ⟨C 0,side.1 _ (on_band h (by omega) 0)⟩
  exact sharp_boundary he ne (side_bound h hg hm side few) cut

lemma remote {S : Finset V} (no : ¬dominates G S) :
    ∃ x ∉ S, (∀ y ∈ S, ¬G.Adj x y) ∧ G.degree x < #Sᶜ := by
  unfold dominates at no
  push Not at no
  obtain ⟨x,hx,out⟩ := no
  refine ⟨x,hx,out,?_⟩
  rw [← card_neighborFinset_eq_degree]
  apply card_lt_card
  constructor
  · intro y hy
    exact mem_compl.mpr fun a => out y a (by simpa only [mem_neighborFinset] using hy)
  intro sub
  have e : G.Adj x x := by simpa only [mem_neighborFinset] using sub (mem_compl.mpr hx)
  exact e.ne rfl

theorem split (hm : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : DenseInput k)
    (test : ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W), (H ↪g G) →
      (∃ v, ¬Fast H v k (Fintype.card V)) ∨
      ∃ S : Set W, S.Nonempty ∧
        ((∀ v, 4*Fintype.card ↥S < (6*k-1)*(H.induce S).degree v) ∨
          ∃ D : ℤ → W, Circuit H (2*k+1) D ∧ Side H (2*k+1) D S ∧
            10*(2*k+1)*leftOver H D (2*k+1) 1 ≤ 13*Fintype.card W) ∧
        ∃ r, Cut H S r ∧ ((2*k+1:ℕ):ℝ)^2*r ≤
          2*(Fintype.card ↥S:ℝ)*(Fintype.card V-Fintype.card ↥S)) : Sharp G k := by
  by_contra bad
  unfold Sharp budget at bad
  rw [div_pow,sq (Fintype.card V:ℝ)] at bad
  obtain ⟨W,i,H,ne,⟨e⟩,hh,_,he⟩ := linear_witness hg le_rfl bad
  rcases test H e with ⟨v,hv⟩|⟨S,hs,large,r,hc,le⟩
  · exact hv (expand_fast he hh v)
  rcases large with dense|⟨D,circ,side,few⟩
  · exact (dense_boundary (by omega) hh hd he hs dense hc).not_ge le
  exact (forced_cut circ hh hm he few side hc).not_ge le

omit [Fintype V] in
lemma outer_index {g : ℕ} (hg : 41 ≤ g) :
    1 ≤ (g-36)/4 ∧ 4*((g-36)/4+8)+3 < g := by omega

theorem deep_remote (h : Circuit G (2*k+1) C) (hg : OddGirthAtLeast G (2*k+1))
    (hm : 41 ≤ 2*k+1) (bad : ¬Sharp G k)
    (few : 10*(2*k+1)*leftOver G C (2*k+1) 1 ≤ 13*Fintype.card V) :
    let t := (2*k+1-36)/4+1
    ∃ x ∉ band G C (2*k+1) t,
      (∀ y ∈ band G C (2*k+1) t, ¬G.Adj x y) ∧
      G.degree x < leftOver G C (2*k+1) t := by
  let g := 2*k+1
  let q := (g-36)/4
  have incl (j : ℕ) (hj : 1 ≤ j) : band G C g 1 ⊆ band G C g j := by
    induction j, hj using Nat.le_induction with
    | base => exact Subset.refl _
    | succ j _ ih => exact ih.trans (nested h)
  have le : leftOver G C g q ≤ leftOver G C g 1 :=
    card_le_card (compl_subset_compl.mpr (incl q (outer_index hm).1))
  have no : ¬dominates G (band G C g (q+1)) := by
    intro dom
    apply bad
    apply iterated (q:=q) (L:=8) h hg ⟨k,rfl⟩ (by decide) (outer_index hm).2 dom
    have lim := (Nat.mul_le_mul_left (10*g) le).trans few
    unfold g at lim
    norm_num
    linarith only [lim,Nat.zero_le (Fintype.card V)]
  exact remote no

lemma geometric_room {L : ℕ} (hl : 26 ≤ L) : 2*(8*L+15)*3^L ≤ 4^L := by
  induction L, hl using Nat.le_induction with
  | base => norm_num
  | succ L le ih =>
    rw [pow_succ,pow_succ]
    linarith only [ih,Nat.mul_le_mul_right (3^L) le,Nat.zero_le (3^L)]

theorem deep_sparse (h : Circuit G (2*k+1) C) (hg : OddGirthAtLeast G (2*k+1))
    (hm : 221 ≤ 2*k+1) {d : ℕ} (lim : 11*(2*k+1)*d ≤ 3*Fintype.card V)
    (dom : dominates G (band G C (2*k+1) ((2*k+1)/8)))
    (sparse : ∀ U ⊆ (band G C (2*k+1) ((2*k+1)/8-1))ᶜ,
      U.Nonempty → ∃ x ∈ U, #(row G U x) ≤ d) : Sharp G k := by
  let L := (2*k+1)/8-1
  have long : 2*(2*k+1)*3^L ≤ 4^L := by
    apply le_trans _ (geometric_room (by unfold L; omega))
    exact Nat.mul_le_mul_right _ (by unfold L; omega)
  have eq : (2*k+1)/8 = L+1 := by unfold L; omega
  rw [eq] at dom
  exact sparse_after (q:=L) (L:=L) (b:=3) h hg ⟨k,rfl⟩
    (by unfold L; omega) (by decide) long dom lim sparse

end MasterThesis.Layers.Bridge.Rim
