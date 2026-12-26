module

public import ChapterTwo.PentagonPalette
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace MasterThesis.PentagonProfiles

open PentagonGrid PentagonPalette

variable {V : Type*} (G : SimpleGraph V)

def Far (x y a b : V) : Prop :=
  ¬G.Adj x a ∧ ¬G.Adj x b ∧ ¬G.Adj y a ∧ ¬G.Adj y b

/-- In a simple graph the six endpoints are automatically distinct. -/
def NoThree : Prop :=
  ∀ ⦃x y a b c d⦄, G.Adj x y → G.Adj a b → G.Adj c d →
    Far G x y a b → Far G x y c d → Far G a b c d → False

def TriangleFree : Prop := ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → ¬ G.Adj x z

def Cycle (P : Index → V) : Prop := ∀ i j, G.Adj (P i) (P j) ↔ Near i j

def Apart (P Q : Index → V) : Prop := ∀ i j, ¬ G.Adj (P i) (Q j)

def Blank (P : Index → V) (x : V) : Prop := ∀ j, ¬ G.Adj x (P j)

def Profile (P : Index → V) (x : V) (i : Index) : Prop :=
  ∀ j, G.Adj x (P j) ↔ Near i j

def Label (P : Index → V) (x : V) : Option Index → Prop
  | none => Blank G P x
  | some i => Profile G P x i

variable {G} {P Q : Index → V} {x y : V}

theorem Apart.swap (pq : Apart G P Q) : Apart G Q P :=
  fun i j e => pq j i e.symm

theorem next (i : Index) : Near i (i+1) := Or.inl rfl

theorem common : ∀ i j, ¬ Near i j → ∃ k, Near i k ∧ Near j k := by decide

theorem Profile.force (tf : TriangleFree G) {i j}
    (hi : Profile G P x i) (hj : Profile G P y j) (xy : G.Adj x y) : Near i j := by
  by_contra h
  obtain ⟨k,u,v⟩ := common i j h
  exact tf xy ((hj k).mpr v) ((hi k).mpr u)

theorem away (tf : TriangleFree G) (p : Cycle G P) (x : V) :
    ∃ i j, G.Adj (P i) (P j) ∧ ¬G.Adj x (P i) ∧ ¬G.Adj x (P j) := by
  by_cases h : ∃ i, G.Adj x (P i)
  · obtain ⟨i,h⟩ := h
    by_cases a : G.Adj x (P (i+2))
    · exact ⟨i+3,i+4,(p _ _).mpr ((shift_near ..).mpr (by decide)),
        tf a ((p _ _).mpr ((shift_near ..).mpr (by decide))),
        tf h ((p _ _).mpr ((show ∀ i, Near i (i+4) by decide) i))⟩
    · exact ⟨i+1,i+2,(p _ _).mpr ((shift_near ..).mpr (by decide)),
        tf h ((p _ _).mpr (next i)),a⟩
  · have hn : Blank G P x := fun i hi => h ⟨i,hi⟩
    exact ⟨0,1,(p _ _).mpr (by decide),hn _,hn _⟩

theorem opposite (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q)
    {i} (h : G.Adj x (P i)) : G.Adj x (P (i+2)) ∨ G.Adj x (P (i+3)) := by
  by_contra bad
  obtain ⟨j,k,e,a,b⟩ := away tf q x
  exact no h ((p (i+2) (i+3)).mpr ((shift_near ..).mpr (by decide))) e
    ⟨fun u => bad (.inl u),fun u => bad (.inr u),
      fun u => (show ∀ i, ¬Near i (i+2) by decide) i ((p _ _).mp u),
      fun u => (show ∀ i, ¬Near i (i+3) by decide) i ((p _ _).mp u)⟩
    ⟨a,b,pq _ _,pq _ _⟩ ⟨pq _ _,pq _ _,pq _ _,pq _ _⟩

theorem two_hits : ∀ i j, j = i + 2 ∨ j = i + 3 →
    ∃ a, ∀ k, (Near a k → k = i ∨ k = j) ∧ (¬ Near a k → Near i k ∨ Near j k) := by
  decide

theorem classify (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q) (x : V) :
    ∃ i, Label G P x i := by
  by_cases h : ∃ i, G.Adj x (P i)
  · obtain ⟨i,h⟩ := h
    have w : ∃ j, (j = i + 2 ∨ j = i + 3) ∧ G.Adj x (P j) := by
      rcases opposite tf no p q pq h with z | z
      · exact ⟨_,.inl rfl,z⟩
      · exact ⟨_,.inr rfl,z⟩
    obtain ⟨j,e,hj⟩ := w
    obtain ⟨a,f⟩ := two_hits i j e
    refine ⟨some a,?_⟩
    change Profile G P x a
    intro k
    constructor
    · intro u
      by_contra bad
      rcases (f k).2 bad with v | v
      · exact tf h ((p _ _).mpr v) u
      · exact tf hj ((p _ _).mpr v) u
    · intro u
      rcases (f k).1 u with rfl | rfl
      · exact h
      · exact hj
  · exact ⟨none,show Blank G P x from fun i hi => h ⟨i,hi⟩⟩

/-- The endpoints of an edge have at least one pentagon in common. -/
theorem shared (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q)
    (e : G.Adj x y) (hp : Blank G P x ∨ Blank G P y)
    (hq : Blank G Q x ∨ Blank G Q y) : False := by
  have f : ∀ {A : Index → V}, Cycle G A → (Blank G A x ∨ Blank G A y) →
      ∃ a b, G.Adj (A a) (A b) ∧ Far G x y (A a) (A b) := by
    rintro A ha (u|v)
    · obtain ⟨i,j,r,s,t⟩ := away tf ha y
      exact ⟨i,j,r,u _,u _,s,t⟩
    · obtain ⟨i,j,r,s,t⟩ := away tf ha x
      exact ⟨i,j,r,s,t,v _,v _⟩
  obtain ⟨i,j,r,s⟩ := f p hp
  obtain ⟨k,l,t,u⟩ := f q hq
  exact no e r t s u ⟨pq _ _,pq _ _,pq _ _,pq _ _⟩

theorem Label.missed {i j} {f : Index → Index}
    (u : Label G P x i) (v : Label G P y j)
    (h : misses (i.map f) (j.map f)) : Blank G P x ∨ Blank G P y := by
  cases i <;> cases j <;> simp [misses] at h
  · exact .inl u
  · exact .inl u
  · exact .inr v

theorem Label.adjacent (tf : TriangleFree G)
    {i j} (u : Label G P x i) (v : Label G P y j) (e : G.Adj x y)
    {f : Index → Index} (hf : ∀ i j, Near i j → Near (f i) (f j)) :
    compatible (i.map f) (j.map f) := by
  cases i <;> cases j
  · trivial
  · trivial
  · trivial
  · exact hf _ _ (Profile.force tf u v e)

theorem shift (a : Index) (p : Cycle G P) : Cycle G (fun i => P (a+i)) :=
  fun i j => (p _ _).trans (shift_near a i j)

theorem origin {a} (h : Profile G P x a) : Profile G (fun i => P (a+i)) x 0 := by
  intro j
  apply (h (a+j)).trans
  simpa using shift_near a 0 j

end MasterThesis.PentagonProfiles
