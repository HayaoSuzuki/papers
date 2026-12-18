module
public import ChapterTwo.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- The real-valued target also makes sense on subgraphs of arbitrary order. -/
def budget (k n : ℕ) : ℝ := ((n:ℝ)/((2*k+1:ℕ):ℝ))^2

def Sharp (G : SimpleGraph V) (k : ℕ) := Covered G true (budget k (Fintype.card V))

def Critical (G : SimpleGraph V) (k : ℕ) :=
  ¬Sharp G k ∧ ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
    (H ↪g G) → Fintype.card W < Fintype.card V → Sharp H k

theorem minimal (hg : OddGirthAtLeast G (2*k+1)) (bad : ¬Sharp G k) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Nonempty (H ↪g G) ∧
      OddGirthAtLeast H (2*k+1) ∧ Critical H k := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases h : Critical G k
    · exact ⟨V,_,G,⟨SimpleGraph.Embedding.refl⟩,hg,h⟩
    unfold Critical at h
    push Not at h
    obtain ⟨W,inst,H,e,lt,hb⟩ := h bad
    have hh : OddGirthAtLeast H (2*k+1) := by
      intro x w hw ho
      have he := Walk.length_map e.toHom w
      exact he ▸ hg _ (w.map e.toHom) (hw.map e.injective) (by rwa [he])
    obtain ⟨X,i,J,⟨f⟩,hj,hc⟩ := ih _ (lt.trans_eq hn) hh hb rfl
    exact ⟨X,i,J,⟨f.trans e⟩,hj,hc⟩

omit [Fintype V] in
lemma attach {S : Set V} {r b : ℝ} (hs : (G.induce S).IsBipartite)
    (hcut : Cut G S r) (houtside : Covered (G.induce Sᶜ) true b) :
    Covered G true (r/2 + b) := by
  obtain ⟨s⟩ := hs
  obtain ⟨F,hF,hcross⟩ := hcut
  obtain ⟨c,D,hD,hc⟩ := houtside
  obtain ⟨f,T,hT,hinside,hout,hrest⟩ := flip (G:=G) S s c F hcross
  let lift : (↥(Sᶜ : Set V) × ↥(Sᶜ : Set V)) → V × V := fun p => (p.1.val,p.2.val)
  refine ⟨f,T ∪ D.image lift,?_,?_⟩
  · have h1 := (card_union_le T (D.image lift)).trans (Nat.add_le_add_left card_image_le _)
    apply le_trans (Nat.cast_le.mpr h1)
    rw [Nat.cast_add]
    have ht' : 2*(#T:ℝ) ≤ #F := by exact_mod_cast hT
    linarith only [ht',hF,hD]
  intro a b e he
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact (hinside a b e ha hb he).elim
  · exact Or.inl (mem_union_left _ (hout a b e ha hb he))
  · exact Or.inr (mem_union_left _ (hout b a e.symm hb ha he.symm))
  · rcases hc ⟨a,ha⟩ ⟨b,hb⟩ (induce_adj.mpr e) (hrest ⟨a,ha⟩ ⟨b,hb⟩ he) with h|h
    · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))
    · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))

lemma smaller {S : Set V} (h : S.Nonempty) :
    Fintype.card ↥(Sᶜ : Set V) < Fintype.card V := by
  obtain ⟨v,hv⟩ := h
  exact Fintype.card_subtype_lt (x:=v) (by exact not_not.mpr hv)

lemma expensive (hc : Critical G k) {S : Set V} (hne : S.Nonempty)
    (hs : (G.induce S).IsBipartite) {r : ℝ} (hcut : Cut G S r) :
    budget k (Fintype.card V) < r/2 + budget k (Fintype.card ↥(Sᶜ : Set V)) := by
  by_contra! h
  exact hc.1 ((attach hs hcut (hc.2 _ (.induce _) (smaller hne))).weaken h)

/-- After the cut one may discard a union of bipartite components at no cost. -/
lemma discounted (hc : Critical G k) {S : Set V} (hne : S.Nonempty)
    (hs : (G.induce S).IsBipartite) {r : ℝ} (hcut : Cut G S r)
    (T : Set ↥(Sᶜ : Set V)) (ht : ((G.induce Sᶜ).induce T).IsBipartite)
    (hz : Cut (G.induce Sᶜ) T 0) :
    budget k (Fintype.card V) < r/2 + budget k (Fintype.card ↥(Tᶜ : Set ↥(Sᶜ : Set V))) := by
  let e : G.induce Sᶜ ↪g G := .induce _
  let f : (G.induce Sᶜ).induce Tᶜ ↪g G.induce Sᶜ := .induce _
  have h := hc.2 _ (f.trans e) ((Fintype.card_le_of_injective f f.injective).trans_lt (smaller hne))
  have rest := attach ht hz h
  rw [zero_div,zero_add] at rest
  by_contra! h'
  exact hc.1 ((attach hs hcut rest).weaken h')

lemma order_compl (S : Set V) :
    (Fintype.card ↥(Sᶜ : Set V):ℝ) = Fintype.card V - (Fintype.card ↥S:ℝ) := by
  have hh : Fintype.card ↥(Sᶜ : Set V) = Fintype.card V - Fintype.card ↥S :=
    Fintype.card_subtype_compl (fun a => a ∈ S)
  rw [hh,Nat.cast_sub (Fintype.card_subtype_le _)]

lemma ball_cut (G : SimpleGraph V) (v : V) (i : ℕ) :
    Cut G (distanceBall G v i) (#(crossing G v i):ℝ) := by
  refine ⟨crossing G v i,le_rfl,?_⟩
  intro x y e hx hy
  obtain ⟨hx',hy'⟩ := boundaryEdge hx hy e
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx.1,hx'⟩,
    mem_filter.mpr ⟨mem_univ _,hx.1.trans e.reachable,hy'⟩⟩,e⟩

lemma hard_balls (hc : Critical G k) (hg : OddGirthAtLeast G (2*k+1)) (v : V) :
    HardBalls G v k := by
  intro i hi
  have cut := ball_cut G v i
  have h := expensive (S:=distanceBall G v i) hc ⟨v,⟨.rfl,by simp⟩⟩ (inside hg hi v) cut
  have co : (Fintype.card ↥((distanceBall G v i)ᶜ : Set V):ℝ) =
      Fintype.card V - size G v (i+1) := by
    rw [ball_card,order_compl]
  unfold budget at h
  rw [co] at h
  field_simp at h
  unfold drop
  linarith only [h]

lemma minimum (hc : Critical G k) (v : V) :
    4*Fintype.card V < (2*k+1)^2*G.degree v + 2 := by
  have hcut : Cut G {v} (G.degree v:ℝ) := by
    refine ⟨(G.neighborFinset v).image (fun y => (v,y)),?_,?_⟩
    · exact Nat.cast_le.mpr (card_image_le.trans (card_neighborFinset_eq_degree _ _).le)
    · intro x y e hx _
      obtain rfl : x = v := hx
      exact mem_image.mpr ⟨y,(mem_neighborFinset _ _ _).mpr e,rfl⟩
  have hs : (G.induce {v}).IsBipartite := by
    refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    intro x y h
    exact (h.ne (Subsingleton.elim _ _)).elim
  have h := expensive hc (Set.singleton_nonempty v) hs hcut
  unfold budget at h
  rw [order_compl] at h
  simp only [Fintype.card_unique,Nat.cast_one] at h
  field_simp at h
  have hr : 4*(Fintype.card V:ℝ) < ((2*k+1:ℕ):ℝ)^2*(G.degree v:ℝ) + 2 := by linarith only [h]
  exact_mod_cast hr

/-- The only external input, used to produce a map in the dense case. -/
def DenseInput (k : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W), OddGirthAtLeast H (2*k+1) →
    (∀ v, 4*Fintype.card W < (6*k-1)*H.degree v) →
    ∃ f : W → Fin (2*(2*k)), Ladder.Valid H f

lemma mapped (hk : 2 ≤ k) {f : V → Fin (2*(2*k))} (hf : Ladder.Valid G f) :
    Sharp G k := by
  unfold Sharp budget
  rw [Nat.cast_add,Nat.cast_one]
  exact Ladder.sharp (by omega : 4 ≤ 2*k) (even_two_mul k) hf

theorem obstruction (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (bad : ¬Sharp G k) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Nonempty (H ↪g G) ∧
      OddGirthAtLeast H (2*k+1) ∧ Critical H k ∧
      (¬∃ f : W → Fin (2*(2*k)), Ladder.Valid H f) ∧
      ∀ w, 4*Fintype.card W < (2*k+1)^2*H.degree w + 2 ∧
        3*(2*k+1) < 20*#(peaks H w k) + 80 := by
  obtain ⟨W,i,H,e,hh,hc⟩ := minimal hg bad
  refine ⟨W,i,H,e,hh,hc,?_,fun w => ⟨minimum hc w,many_peaks hk (hard_balls hc hh w)⟩⟩
  rintro ⟨f,hf⟩
  exact hc.1 (mapped (by omega) hf)

/-- Test only induced subgraphs which fail the minimum degree criterion. -/
theorem hybrid (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : DenseInput k)
    (low : ∀ {W : Type} [Fintype W] (H : SimpleGraph W), (H ↪g G) →
      (∃ v, (6*k-1)*H.degree v ≤ 4*Fintype.card W) →
      ∃ w, (2*k+1)^2*H.degree w + 2 ≤ 4*Fintype.card W ∨
        20*#(peaks H w k) + 80 ≤ 3*(2*k+1)) :
    Sharp G k := by
  by_contra bad
  obtain ⟨W,i,H,⟨e⟩,hh,_,no,large⟩ := obstruction hk hg bad
  have small : ∃ v, (6*k-1)*H.degree v ≤ 4*Fintype.card W := by
    by_contra! h
    exact no (hd H hh h)
  obtain ⟨w,hw⟩ := low H e small
  exact hw.elim (not_le.mpr (large w).1) (not_le.mpr (large w).2)

end MasterThesis.Layers.Bridge
