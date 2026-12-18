module
public import ChapterTwo.Sparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k n : ℕ}

omit [Fintype V] in
lemma combine {S : Set V} {r a b : ℝ} (hs : Covered (G.induce S) true a)
    (hcut : Cut G S r) (houtside : Covered (G.induce Sᶜ) true b) :
    Covered G true (a + r/2 + b) := by
  obtain ⟨s,A,hA,hs⟩ := hs
  obtain ⟨F,hF,hcross⟩ := hcut
  obtain ⟨c,D,hD,hc⟩ := houtside
  obtain ⟨f,T,hT,hinside,hout,hrest⟩ := flip_parts (G:=G) S s c F hcross
  let lift : (↥(Sᶜ : Set V) × ↥(Sᶜ : Set V)) → V × V := fun p => (p.1.val,p.2.val)
  let up : (↥S × ↥S) → V × V := fun p => (p.1.val,p.2.val)
  refine ⟨f,A.image up ∪ (T ∪ D.image lift),?_,?_⟩
  · have h1 := (card_union_le T (D.image lift)).trans (Nat.add_le_add_left card_image_le _)
    have h2 := (card_union_le (A.image up) _).trans (Nat.add_le_add card_image_le h1)
    apply le_trans (Nat.cast_le.mpr h2)
    rw [Nat.cast_add,Nat.cast_add]
    have ht' : 2*(#T:ℝ) ≤ #F := by exact_mod_cast hT
    linarith only [ht',hF,hD,hA]
  intro a b e he
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · rcases hs ⟨a,ha⟩ ⟨b,hb⟩ (induce_adj.mpr e) (hinside ⟨a,ha⟩ ⟨b,hb⟩ he) with h|h
    · exact Or.inl (mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩))
    · exact Or.inr (mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩))
  · exact Or.inl (mem_union_right _ (mem_union_left _ (hout a b e ha hb he)))
  · exact Or.inr (mem_union_right _ (mem_union_left _ (hout b a e.symm hb ha he.symm)))
  · rcases hc ⟨a,ha⟩ ⟨b,hb⟩ (induce_adj.mpr e) (hrest ⟨a,ha⟩ ⟨b,hb⟩ he) with h|h
    · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)))
    · exact Or.inr (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)))

/-- The cost of solving one side and reattaching it always exceeds its share. -/
def Expands (G : SimpleGraph V) (k n : ℕ) :=
  ∀ (S : Set V), S.Nonempty → ∀ a r : ℝ, Covered (G.induce S) true a → Cut G S r →
    2*(n:ℝ)*Fintype.card ↥S < ((2*k+1:ℕ):ℝ)^2*(2*a+r)

lemma sharp_boundary (he : Expands G k n) {S : Set V} (hne : S.Nonempty)
    (hs : Sharp (G.induce S) k) {r : ℝ} (hc : Cut G S r) :
    2*(Fintype.card ↥S:ℝ)*(n-Fintype.card ↥S) < ((2*k+1:ℕ):ℝ)^2*r := by
  have h := he S hne _ _ hs hc
  unfold budget at h
  field_simp at h
  linarith only [h]

lemma dense_boundary (hk : 2 ≤ k) (hg : OddGirthAtLeast G (2*k+1)) (hd : DenseInput k)
    (he : Expands G k n) {S : Set V} (hne : S.Nonempty)
    (large : ∀ v, 4*Fintype.card ↥S < (6*k-1)*(G.induce S).degree v)
    {r : ℝ} (hc : Cut G S r) :
    2*(Fintype.card ↥S:ℝ)*(n-Fintype.card ↥S) < ((2*k+1:ℕ):ℝ)^2*r := by
  let e : G.induce S ↪g G := .induce _
  have hh : OddGirthAtLeast (G.induce S) (2*k+1) := by
    intro x w hw ho
    have hl := Walk.length_map e.toHom w
    exact hl ▸ hg _ (w.map e.toHom) (hw.map e.injective) (by rwa [hl])
  obtain ⟨f,hf⟩ := hd _ hh large
  exact sharp_boundary he hne (mapped hk hf) hc

lemma expand_fast (he : Expands G k n) (hg : OddGirthAtLeast G (2*k+1)) (v : V) :
    Fast G v k n := by
  intro i hi
  obtain ⟨c⟩ := inside hg hi v
  have hs : Covered (G.induce (distanceBall G v i)) true 0 :=
    ⟨c,∅,by simp,fun a b e h => (c.valid e h).elim⟩
  have le := he (distanceBall G v i) ⟨v,⟨.rfl,by simp⟩⟩ _ _ hs (ball_cut G v i)
  rw [ball_card]
  simpa only [mul_zero,zero_add] using le

theorem linear_witness (hg : OddGirthAtLeast G (2*k+1)) (hn : Fintype.card V ≤ n)
    (bad : ¬Covered G true (linearCost k n (Fintype.card V))) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧ Nonempty (H ↪g G) ∧
      OddGirthAtLeast H (2*k+1) ∧ ¬Sharp H k ∧ Expands H k n := by
  generalize hm : Fintype.card V = m
  induction m using Nat.strong_induction_on generalizing V with
  | ind m ih =>
    subst m
    cases isEmpty_or_nonempty V with
    | inl h => exact (bad ⟨fun _ => 0,∅,by simp [linearCost],fun a => isEmptyElim a⟩).elim
    | inr h =>
      by_cases done : Expands G k n
      · refine ⟨V,_,G,h,⟨.refl⟩,hg,?_,done⟩
        intro good
        apply bad
        apply Covered.weaken good
        unfold budget linearCost
        rw [div_pow,sq (Fintype.card V:ℝ)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)) (sq_nonneg _)
      unfold Expands at done
      push Not at done
      obtain ⟨S,hne,a,r,hs,hc,le⟩ := done
      let H := G.induce Sᶜ
      let e : H ↪g G := .induce _
      have lt := smaller hne
      have hh : OddGirthAtLeast H (2*k+1) := by
        intro x w hw ho
        have hl := Walk.length_map e.toHom w
        exact hl ▸ hg _ (w.map e.toHom) (hw.map e.injective) (by rwa [hl])
      have rest : ¬Covered H true (linearCost k n (Fintype.card ↥(Sᶜ : Set V))) := by
        intro good
        apply bad
        apply Covered.weaken (combine hs hc good)
        unfold linearCost
        rw [order_compl]
        field_simp
        linarith only [le]
      obtain ⟨X,i,J,hx,⟨f⟩,hj,fail,large⟩ := ih _ lt hh (lt.le.trans hn) rest rfl
      exact ⟨X,i,J,hx,⟨f.trans e⟩,hj,fail,large⟩

theorem split_dense (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : DenseInput k)
    (test : ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W), (H ↪g G) →
      (∃ v, ¬Fast H v k (Fintype.card V)) ∨
      ∃ S : Set W, S.Nonempty ∧
        (∀ v, 4*Fintype.card ↥S < (6*k-1)*(H.induce S).degree v) ∧
        ∃ r, Cut H S r ∧ ((2*k+1:ℕ):ℝ)^2*r ≤
          2*(Fintype.card ↥S:ℝ)*(Fintype.card V-Fintype.card ↥S)) : Sharp G k := by
  by_contra bad
  unfold Sharp budget at bad
  rw [div_pow,sq (Fintype.card V:ℝ)] at bad
  obtain ⟨W,i,H,ne,⟨e⟩,hh,_,he⟩ := linear_witness hg le_rfl bad
  rcases test H e with ⟨v,hv⟩|⟨S,hs,large,r,hc,le⟩
  · exact hv (expand_fast he hh v)
  · exact (dense_boundary (by omega) hh hd he hs large hc).not_ge le

end MasterThesis.Layers.Bridge
