module

public import ChapterTwo.WalkOrder
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.WalkPacking
open Finset WalkSelection WalkMoments WalkOrder DiagonalCount
open scoped Classical

variable {V I : Type*} [Fintype V] [LinearOrder I] [Fintype I] {r : ℕ}
variable {G : SimpleGraph V} {f : I → V}

/-- A middle edge supplies the two distinct internal vertices of the path. -/
def ends (a : V × V) : Finset V := {a.1,a.2}

def requests (G : SimpleGraph V) (f : I → V) (r : ℕ) : Finset (Slot I r) :=
  univ.filter fun e => e.1.1 < e.1.2 ∧ ¬ G.Adj (f e.1.1) (f e.1.2)

def usable (G : SimpleGraph V) (f : I → V) (p : I × I) (a : V × V) : Prop :=
  a ∈ middles G (f p.1,f p.2) ∧ ∀ i, f i ∉ ends a

def outside (f : I → V) (p : I × I) : Finset V :=
  (((univ.erase p.1).erase p.2).image f)

def used {A : Type*} (s : Finset A) (g : A → V × V) : Finset V :=
  s.biUnion fun a => ends (g a)

omit [Fintype V] in
theorem earlier {A : Type*} (s : Finset A) (g : A → V × V) :
    (used s g).card ≤ 2 * s.card := by
  have h (a) (_ : a ∈ s) : (ends (g a)).card ≤ 2 := by
    unfold ends
    exact (card_insert_le _ _).trans (by simp)
  have z := card_biUnion_le.trans (sum_le_sum h)
  simpa only [used,sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm 2] using z

omit [Fintype V] in
theorem others (f : I → V) (p : I × I) (lt : p.1 < p.2) :
    (outside f p).card ≤ Fintype.card I - 2 := by
  apply card_image_le.trans
  have a := card_erase_add_one (mem_univ p.1)
  have b := card_erase_add_one
    (show p.2 ∈ univ.erase p.1 from mem_erase.mpr ⟨lt.ne', mem_univ _⟩)
  rw [card_univ] at a
  omega

theorem avoids {p : I × I} (na : ¬G.Adj (f p.1) (f p.2))
    {a : V × V} (path : a ∈ middles G (f p.1,f p.2))
    (h : Disjoint (ends a) (outside f p)) : usable G f p a := by
  obtain ⟨_, _,u,v,_,_⟩ := mem_filter.mp path
  refine ⟨path,?_⟩
  intro i hi
  by_cases l : i = p.1
  · subst i
    rcases mem_insert.mp hi with eq|eq
    · exact u.ne eq.symm
    exact na ((mem_singleton.mp eq).symm ▸ v)
  by_cases w : i = p.2
  · subst i
    rcases mem_insert.mp hi with eq|eq
    · exact na (eq.symm ▸ u.symm)
    exact v.ne (mem_singleton.mp eq).symm
  exact disjoint_left.mp h hi (mem_image_of_mem _
    (mem_erase.mpr ⟨w,mem_erase.mpr ⟨l,mem_univ _⟩⟩))

/-- Nonedges have r paths outside the branches, all simultaneously
disjoint in their interiors. Adjacent pairs use the edge itself. -/
def Pack (G : SimpleGraph V) (f : I → V) (r : ℕ) :=
  ∃ g : Slot I r → V × V,
    (∀ a ∈ requests G f r, usable G f a.1 (g a)) ∧
    ∀ a ∈ requests G f r, ∀ b ∈ requests G f r, a ≠ b → Disjoint (ends (g a)) (ends (g b))

variable [Nonempty V] [Nonempty I] {J : Type*} [Fintype J] [Nonempty J]
    {x : V → V → J → ℝ} {c K : ℝ} {N : ℕ}

theorem next_slot (h : Controlled G x K) (sym : ∀ u v, x u v = x v u)
    (hk : 4 ≤ Fintype.card I) (hr : 1 ≤ r) (hN : 0 < N) (kpos : 0 ≤ K)
    (lim : Threshold (Fintype.card I) N K c) (large : N*r ≤ Fintype.card V)
    (rows : ∀ i, row (loss G x) f i (f i) < (Fintype.card I - 1 : ℝ) * c)
    (s : Finset (Slot I r)) (sub : s ⊆ requests G f r)
    (p : Slot I r) (hp : p ∈ s)
    (low : ∀ e ∈ s, loss G x (f p.1.1) (f p.1.2) ≤ loss G x (f e.1.1) (f e.1.2))
    (g : Slot I r → V × V) :
    ∃ a, usable G f p.1 a ∧ ∀ e ∈ s.erase p, Disjoint (ends a) (ends (g e)) := by
  have pair := (mem_filter.mp (sub hp)).2
  obtain ⟨d,dl,dh,ct,z⟩ := WalkOrder.bound _ (loss_nn G x) (loss_symm G sym)
    f rows s ⟨p,hp⟩ (fun _ q => (mem_filter.mp (sub q)).2.1) low
  let Z := outside f p.1 ∪ used (s.erase p) g
  have few : Z.card ≤ room (Fintype.card I) d * r :=
    (card_union_le _ _).trans ((Nat.add_le_add (others _ _ pair.1)
      (earlier _ _)).trans (WalkOrder.size s hp hk hr ct))
  obtain ⟨t,l,u,b,v⟩ := charge lim kpos hN large dl dh z few
  obtain ⟨a,ha,y,w⟩ := free h _ _ pair.2 Z l u b v
  have safe : Disjoint (ends a) Z := by
    refine disjoint_left.mpr ?_
    intro i hi
    rcases mem_insert.mp hi with m|m
    · exact m.symm ▸ y
    exact (mem_singleton.mp m).symm ▸ w
  refine ⟨a,avoids pair.2 ha (safe.mono_right subset_union_left),?_⟩
  intro e he
  exact safe.mono_right fun _ m => mem_union_right _ (mem_biUnion.mpr ⟨e,he,m⟩)

/-- Insert the pair of least loss last. This is the reverse of processing
the most constrained pair first. -/
theorem pack (h : Controlled G x K) (sym : ∀ u v, x u v = x v u)
    (hk : 4 ≤ Fintype.card I) (hr : 1 ≤ r) (hN : 0 < N) (kpos : 0 ≤ K)
    (lim : Threshold (Fintype.card I) N K c) (large : N*r ≤ Fintype.card V)
    (rows : ∀ i, row (loss G x) f i (f i) < (Fintype.card I - 1 : ℝ) * c) :
    Pack G f r := by
  have one (s : Finset (Slot I r)) (sub : s ⊆ requests G f r) :
      ∃ g : Slot I r → V × V,
      (∀ a ∈ s, usable G f a.1 (g a)) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (ends (g a)) (ends (g b)) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with e|ne
      · exact ⟨fun _ => Classical.arbitrary _,by simp [e],by simp [e]⟩
      obtain ⟨p,hp,low⟩ := exists_min_image s
        (fun p => loss G x (f p.1.1) (f p.1.2)) ne
      obtain ⟨g,ok,sep⟩ := ih (s.erase p) (erase_ssubset hp) ((erase_subset _ _).trans sub)
      obtain ⟨t,usable',safe⟩ := next_slot h sym hk hr hN kpos lim large rows s sub p hp low g
      refine ⟨Function.update g p t, ?_, ?_⟩
      · intro a ha
        by_cases m : a = p
        · subst a
          rw [Function.update_self]
          exact usable'
        rw [Function.update_of_ne m]
        exact ok a (mem_erase.mpr ⟨m,ha⟩)
      intro a ha b hb diff
      by_cases m : a = p
      · subst a
        rw [Function.update_self,Function.update_of_ne diff.symm]
        exact safe b (mem_erase.mpr ⟨diff.symm,hb⟩)
      rw [Function.update_of_ne m]
      by_cases t' : b = p
      · subst b
        rw [Function.update_self]
        exact (safe a (mem_erase.mpr ⟨m,ha⟩)).symm
      rw [Function.update_of_ne t']
      exact sep a (mem_erase.mpr ⟨m,ha⟩) b (mem_erase.mpr ⟨t',hb⟩) diff
  exact one _ (Subset.refl _)

theorem subdivision (I : Type*) [LinearOrder I] [Fintype I] [Nontrivial I]
    (h : Controlled G x K) (sym : ∀ u v, x u v = x v u)
    (cost : ∑ u, ∑ v, raw G x u v < (Fintype.card V : ℝ)^2 * c)
    (threshold : (Fintype.card I - 1 : ℝ) * c ≤ 1)
    (hk : 4 ≤ Fintype.card I) (hr : 1 ≤ r) (hN : 0 < N) (kpos : 0 ≤ K)
    (lim : Threshold (Fintype.card I) N K c) (large : N*r ≤ Fintype.card V) :
    ∃ f : I → V, Function.Injective f ∧ Pack G f r := by
  obtain ⟨f,inj,rows⟩ := select_vertices I h sym cost threshold
  exact ⟨f,inj,pack h sym hk hr hN kpos lim large rows⟩

end MasterThesis.WalkPacking
