module
public import ChapterTwo.LayerPositions
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset
open scoped Classical
variable {V W : Type} {G J : SimpleGraph V} {H : SimpleGraph W}
  {d w k n p j s : ℕ} {A B : Finset W}

lemma Linked.map (e : H ↪g G) (h : Linked H d A B) :
    Linked G d (A.image e) (B.image e) := by
  refine ⟨h.1.image _,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have sub : (mates H d A B x).image e ⊆ mates G d (A.image e) (B.image e) (e x) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨mem,many⟩ := mem_filter.mp ha
    obtain ⟨ne,ma⟩ := mem_erase.mp mem
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨e.injective.ne ne,mem_image_of_mem _ ma⟩,many.trans_le ?_⟩
    have inc : (row H B x ∩ row H B a).image e ⊆
        row G (B.image e) (e x) ∩ row G (B.image e) (e a) := by
      intro z hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      obtain ⟨l,r⟩ := mem_inter.mp hb
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp l).1,
        e.map_adj_iff.mpr (mem_filter.mp l).2⟩,mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp r).1,
        e.map_adj_iff.mpr (mem_filter.mp r).2⟩⟩
    simpa only [card_image_of_injective _ e.injective] using card_le_card inc
  exact (h.2 x hx).trans (by simpa only [card_image_of_injective _ e.injective] using card_le_card sub)

lemma StablePair.map (e : H ↪g G) (h : StablePair H d w A B) :
    StablePair G d w (A.image e) (B.image e) := by
  have trim (S : Finset W) (X : Finset V) (hx : #X ≤ w) :
      ∃ Y : Finset W, #Y ≤ w ∧ ∀ T ⊆ S \ Y, T.image e ⊆ S.image e \ X := by
    let Y := S.filter fun x => e x ∈ X
    have sub : Y.image e ⊆ X := by
      intro z hz
      obtain ⟨x,mem,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp mem).2
    refine ⟨Y,le_trans ?_ hx,?_⟩
    · simpa only [card_image_of_injective _ e.injective] using card_le_card sub
    intro T inc z hz
    obtain ⟨x,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨sx,out⟩ := mem_sdiff.mp (inc mem)
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ sx,fun a => out (mem_filter.mpr ⟨sx,a⟩)⟩
  intro X Y hx hy
  obtain ⟨x,l,f⟩ := trim A X hx
  obtain ⟨y,r,g⟩ := trim B Y hy
  obtain ⟨a,ha,b,hb,left,right⟩ := h x y l r
  exact ⟨_,f a ha,_,g b hb,left.map e,right.map e⟩

/-- Pair supports are disjoint even across the two directions. -/
def PairPacking (G : SimpleGraph V) (d w p : ℕ) :=
  ∃ (I : Finset ℕ) (A B : ℕ → Finset V), p ≤ #I ∧
    (∀ i ∈ I, Disjoint (A i) (B i) ∧ StablePair G d w (A i) (B i)) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)

variable [Fintype V] [Fintype W]

lemma layer_separation (G : SimpleGraph V) (v : V) {I : Finset ℕ} (sep : Spaced I)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) :
    Disjoint (layer G v i ∪ layer G v (i+1)) (layer G v j ∪ layer G v (j+1)) := by
  have h : i+1 ≠ j := fun eq => sep i hi (eq.symm ▸ hj)
  have h' : j+1 ≠ i := fun eq => sep j hj (eq.symm ▸ hi)
  apply Finset.disjoint_left.mpr
  intro z hx hy
  simp only [mem_union,layer,mem_filter] at hx hy
  omega

lemma layer_disjoint (G : SimpleGraph V) (v : V) (i : ℕ) :
    Disjoint (layer G v i) (layer G v (i+1)) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  simp only [layer,mem_filter] at hx hy
  omega

theorem pair_packing_bound (hk : 128 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hd : 0 < d) (lim : 864*(2*k+1)*(4*d+w) ≤ Fintype.card V)
    (cover : Bicliques G J p)
    (few : ¬PairPacking J d w ((k-1)/2+1-((2*k+1+7)/8+p))) : Sharp G k := by
  by_contra bad
  unfold Sharp budget at bad
  rw [div_pow,sq (Fintype.card V:ℝ)] at bad
  obtain ⟨W,i,H,⟨v⟩,⟨e⟩,hh,_,exp⟩ := linear_witness hg le_rfl bad
  let f : J.comap e ↪g J := ⟨e.toEmbedding,Iff.rfl⟩
  obtain ⟨I,sep,count,good⟩ := placed_pairs hk (Fintype.card_le_of_injective e e.injective)
    (expand_fast exp hh v) (restrict_cover e cover) hd lim
  have dis {S T : Finset W} (h : Disjoint S T) : Disjoint (S.image f) (T.image f) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp ht
    exact Finset.disjoint_left.mp h hx (f.injective eq ▸ hy)
  apply few
  refine ⟨I,fun a => (layer H v a).image f,fun a => (layer H v (a+1)).image f,by omega,?_,?_⟩
  · exact fun a ha => ⟨dis (layer_disjoint H v a),(good a ha).2.2.2.map f⟩
  intro a ha b hb ne
  rw [← image_union,← image_union]
  exact dis (layer_separation H v sep ha hb ne)

end MasterThesis.Layers.Bridge
