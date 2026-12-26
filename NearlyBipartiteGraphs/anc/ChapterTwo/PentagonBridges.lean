module

public import ChapterTwo.PentagonPair
import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace MasterThesis.PentagonBridges

open PentagonGrid PentagonPalette PentagonProfiles PentagonPair

/-- The five additional pairs for each of the four tables. -/
def bridge : Fin 4 → Index → Cell
  | 0, 0 => (1,2)
  | 0, 1 => (1,4)
  | 0, 2 => (2,0)
  | 0, 3 => (2,3)
  | 0, _ => (3,4)
  | 1, 0 => (2,0)
  | 1, 1 => (2,2)
  | 1, 2 => (3,1)
  | 1, 3 => (4,0)
  | 1, _ => (4,2)
  | 2, 0 => (0,3)
  | 2, 1 => (1,4)
  | 2, 2 => (2,0)
  | 2, 3 => (2,3)
  | 2, _ => (3,1)
  | _, 0 => (0,3)
  | _, 1 => (1,4)
  | _, 2 => (2,0)
  | _, 3 => (3,1)
  | _, _ => (4,2)

theorem distinct : ∀ r i j, bridge r i = bridge r j → i = j := by decide

theorem independent : ∀ r i j, ¬ Conflict (bridge r i) (bridge r j) := by decide

theorem different : ∀ r i, first (bridge r i).1 ≠ second (bridge r i).2 := by decide

theorem excluded : ∀ r i k l, Near (bridge r i).1 k → Near (bridge r i).2 l →
    (k,l) ∈ blocked r := by decide

def Cross (r : Fin 4) (u v : Pos) : Prop :=
  ∃ i, u = left (bridge r i).1 ∧ v = right (bridge r i).2

def Extra (r : Fin 4) (u v : Pos) : Prop := Cross r u v ∨ Cross r v u

theorem cross_color {r x y} (e : Cross r x y) : color x ≠ color y := by
  obtain ⟨i,rfl,rfl⟩ := e
  exact different r i

theorem avoid_old {r x y z} (h : activeCell r z) (e : Cross r x y)
    (xz : Link x z) (yz : Link y z) : False := by
  obtain ⟨i,rfl,rfl⟩ := e
  rcases z with ⟨_|a,_|b⟩
  · exact xz.2.2 ⟨.inr rfl,.inl rfl⟩
  · exact xz.2.2 ⟨.inr rfl,.inl rfl⟩
  · exact yz.2.2 ⟨.inl rfl,.inr rfl⟩
  · exact h (excluded r i a b xz.1 yz.2.1)

theorem bridge_fork {r x y z} (e : Extra r x y) (f : Extra r x z) : ¬ Link y z := by
  rcases e with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;>
    rcases f with ⟨j,u,rfl⟩ | ⟨j,rfl,u⟩ <;> simp [left,right] at u
  · exact fun h => independent r i j (.inl ⟨u,h.2.1⟩)
  · exact fun h => independent r i j (.inr ⟨u,h.1⟩)

theorem no_three_new {r x y z} (e : Extra r x y) (f : Extra r x z) : ¬Extra r y z := by
  rcases e with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;>
    rcases f with ⟨j,u,rfl⟩ | ⟨j,rfl,u⟩ <;> simp [left,right,Extra,Cross] at u ⊢

theorem extra_symm {r x y} (e : Extra r x y) : Extra r y x := e.symm

variable {V : Type*} {G : SimpleGraph V} {P Q : Index → V}

/-- The new relation adds the five complete joins between margin classes. -/
def augmented (d : Chart G P Q) (x y : V) : Prop :=
  G.Adj x y ∨ Extra d.r (d.lab x) (d.lab y)

theorem extra_triangle (d : Chart G P Q) {x y z}
    (e : Extra d.r (d.lab x) (d.lab y))
    (f : augmented d x z) (g : augmented d y z) : False := by
  rcases f with f|f <;> rcases g with g|g
  · rcases e with e|e
    · exact avoid_old (d.inside z) e (d.maps f) (d.maps g)
    · exact avoid_old (d.inside z) e (d.maps g) (d.maps f)
  · exact bridge_fork (extra_symm e) g (d.maps f)
  · exact bridge_fork e f (d.maps g)
  · exact no_three_new e f g

theorem augmented_tf (tf : TriangleFree G) (d : Chart G P Q) {x y z}
    (e : augmented d x y) (f : augmented d y z) (g : augmented d x z) : False := by
  rcases e with e|e
  · rcases f with f|f
    · rcases g with g|g
      · exact tf e f g
      · exact extra_triangle d g (.inl e) (.inl f.symm)
    · rcases g with g|g
      · exact extra_triangle d f (.inl e.symm) (.inl g.symm)
      · exact extra_triangle d f (.inl e.symm) (.inr (extra_symm g))
  · exact extra_triangle d e g f

theorem augmented_color (d : Chart G P Q) {x y} (e : augmented d x y) :
    color (d.lab x) ≠ color (d.lab y) := by
  rcases e with e | e | e
  · exact link_color (d.inside x) (d.inside y) (d.maps e)
  · exact cross_color e
  · exact (cross_color e).symm

theorem new_pairs (d : Chart G P Q) :
    ∃ i j : Index → Index, (∀ t, augmented d (P (i t)) (Q (j t))) ∧
      (∀ t u, P (i t) = P (i u) → Q (j t) = Q (j u) → t = u) := by
  obtain ⟨i,hi⟩ := Classical.axiomOfChoice (fun t => d.firstCycle (bridge d.r t).1)
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice (fun t => d.secondCycle (bridge d.r t).2)
  refine ⟨i,j,fun t => .inr (.inl ⟨t,hi t,hj t⟩),?_⟩
  intro t u h k
  have a := (hi t).symm.trans ((congrArg d.lab h).trans (hi u))
  have b := (hj t).symm.trans ((congrArg d.lab k).trans (hj u))
  simp only [left, right, Prod.mk.injEq, Option.some.injEq, and_true, true_and] at a b
  exact distinct _ _ _ (Prod.ext a b)

/-- A simultaneous extension with five distinct pairs between the cycles.
The first endpoint always lies on P and the second on Q. -/
theorem extension (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q) :
    ∃ (H : SimpleGraph V) (c : V → Fin 3) (i j : Index → Index),
      G ≤ H ∧ TriangleFree H ∧
      (∀ ⦃x y⦄, H.Adj x y → c x ≠ c y) ∧
      (∀ t, H.Adj (P (i t)) (Q (j t)) ∧ ¬G.Adj (P (i t)) (Q (j t))) ∧
      (∀ t u, P (i t) = P (i u) → Q (j t) = Q (j u) → t = u) := by
  obtain ⟨d⟩ := representation tf no p q pq
  obtain ⟨i,j,adj,inj⟩ := new_pairs d
  let H : SimpleGraph V := {
    Adj := augmented d
    symm := by
      constructor
      rintro x y (h|h)
      · exact .inl h.symm
      · exact .inr (extra_symm h)
    loopless := ⟨fun x h => augmented_color d h rfl⟩ }
  exact ⟨H,fun x => color (d.lab x),i,j,fun _ _ e => .inl e,
    fun _ _ _ e f => augmented_tf tf d e f,fun _ _ e => augmented_color d e,
    fun t => ⟨adj t,pq _ _⟩,inj⟩

end MasterThesis.PentagonBridges
