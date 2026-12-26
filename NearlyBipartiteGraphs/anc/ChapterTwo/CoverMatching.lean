module

public import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace MasterThesis.CoverMatching
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The coordinates refer to different shores, even when their type is the same. -/
def Covers (E : Finset (V × V)) (L R : Finset V) : Prop :=
  ∀ e ∈ E, e.1 ∈ L ∨ e.2 ∈ R

def Least (E : Finset (V × V)) (L R : Finset V) : Prop :=
  Covers E L R ∧ ∀ A B, Covers E A B → L.card + R.card ≤ A.card + B.card

def Matching (M : Finset (V × V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f

variable {E M : Finset (V × V)} {L R A B : Finset V}

omit [DecidableEq V] in
theorem least_exists (E : Finset (V × V)) : ∃ L R, Least E L R := by
  classical
  let s := univ.filter fun c : Finset V × Finset V => Covers E c.1 c.2
  have m (X Y : Finset V) : (X,Y) ∈ s ↔ Covers E X Y := by simp [s]
  have h : s.Nonempty := ⟨(univ,∅), (m _ _).mpr fun e _ => .inl (mem_univ _)⟩
  obtain ⟨⟨L,R⟩,hl,low⟩ := exists_min_image s (fun c => c.1.card + c.2.card) h
  exact ⟨L,R,(m _ _).mp hl,fun X Y hxy => low (X,Y) ((m _ _).mpr hxy)⟩

/-- Minimality forces Hall's condition into the uncovered vertices
on the opposite shore. -/
theorem hall_side (r : V → V → Prop)
    (low : ∀ X Y : Finset V, (∀ x y, r x y → x ∈ X ∨ y ∈ Y) →
        L.card + R.card ≤ X.card + Y.card)
    (cov : ∀ x y, r x y → x ∈ L ∨ y ∈ R) :
    ∃ f : L → V, Function.Injective f ∧ ∀ x : L, r x (f x) ∧ f x ∉ R := by
  classical
  let t (i : L) := univ.filter fun y => r i y ∧ y ∉ R
  have hall (s : Finset L) : s.card ≤ (s.biUnion t).card := by
    let U := s.image Subtype.val
    have u : U ⊆ L := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    have w := low (L \ U) (R ∪ s.biUnion t) (by
      intro x y e
      by_cases hy : y ∈ R
      · exact .inr (mem_union_left _ hy)
      by_cases hx : x ∈ U
      · obtain ⟨i,m,rfl⟩ := mem_image.mp hx
        exact .inr (mem_union_right _ (mem_biUnion.mpr
          ⟨i,m,mem_filter.mpr ⟨mem_univ _,e,hy⟩⟩))
      · exact .inl (mem_sdiff.mpr ⟨(cov _ _ e).resolve_right hy,hx⟩))
    have ucard : U.card = s.card := card_image_of_injective _ Subtype.val_injective
    have a := card_sdiff_add_card_eq_card u
    have b := card_union_le R (s.biUnion t)
    omega
  obtain ⟨f,hf,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun i => (mem_filter.mp (ok i)).2⟩

/-- The two matchings given by Hall have disjoint ends. -/
theorem konig (h : Least E L R) :
    ∃ M ⊆ E, Matching M ∧ M.card = L.card + R.card := by
  obtain ⟨f,fi,hf⟩ := hall_side (L := L) (R := R) (fun x y => (x,y) ∈ E)
    (fun X Y hxy => h.2 X Y fun e he => hxy e.1 e.2 he) (fun x y => h.1 (x,y))
  obtain ⟨g,gi,hg⟩ := hall_side (L := R) (R := L) (fun y x => (x,y) ∈ E)
    (by
      intro Y X hxy
      rw [Nat.add_comm R.card, Nat.add_comm Y.card]
      exact h.2 X Y fun e he => (hxy e.2 e.1 he).symm)
    (fun y x e => (h.1 (x,y) e).symm)
  let a (x : L) : V × V := (x,f x)
  let b (y : R) : V × V := (g y,y)
  let M := univ.image a
  let N := univ.image b
  have split (e : V × V) : e ∈ M ∪ N ↔ (∃ x, a x = e) ∨ ∃ y, b y = e := by
    simp [M,N]
  have far (x : L) (y : R) : ¬ ((a x).1 = (b y).1 ∨ (a x).2 = (b y).2) := by
    rintro (p|p)
    · change x.val = g y at p
      exact (hg y).2 (p ▸ x.property : g y ∈ L)
    · change f x = y.val at p
      exact (hf x).2 (p.symm ▸ y.property : f x ∈ R)
  refine ⟨M ∪ N, ?_, ?_, ?_⟩
  · intro e he
    rcases (split e).mp he with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (hf x).1
    · exact (hg y).1
  · intro e he d hd h0
    rcases (split e).mp he with ⟨x,rfl⟩|⟨y,rfl⟩ <;>
      rcases (split d).mp hd with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact congrArg a (h0.elim Subtype.ext (@fi x i))
    · exact (far _ _ h0).elim
    · exact (far i y (h0.imp Eq.symm Eq.symm)).elim
    · exact congrArg b (h0.elim (@gi y j) Subtype.ext)
  · have dis : Disjoint M N := by
      apply disjoint_left.mpr
      intro e hm hn
      obtain ⟨x,_,rfl⟩ := mem_image.mp hm
      obtain ⟨y,_,hy⟩ := mem_image.mp hn
      exact far x y (.inl (congrArg Prod.fst hy.symm))
    have ai : Function.Injective a := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
    have bi : Function.Injective b := fun _ _ e => Subtype.ext (congrArg Prod.snd e)
    rw [card_union_of_disjoint dis]
    simp [M,N,card_image_of_injective _ ai,card_image_of_injective _ bi]

end MasterThesis.CoverMatching
