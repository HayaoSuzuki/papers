module

public import ChapterTwo.PentagonProfiles
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace MasterThesis.RemotePentagon
open PentagonGrid PentagonProfiles

variable {V : Type*} {G : SimpleGraph V} {P : Index → V}

/-- A cycle of five diagonals cannot be covered by two matchings. -/
theorem uncovered (A B : Index → Prop)
    (ha : ∀ i, A i → ¬ A (i+2)) (hb : ∀ i, B i → ¬ B (i+2)) :
    ∃ i, ¬ A i ∧ ¬ B i := by
  classical
  by_contra h
  have ab (i : Index) (a : A i) : B (i+2) := by
    by_contra b
    exact h ⟨i+2, ha i a, b⟩
  have ba (i : Index) (b : B i) : A (i+2) := by
    by_contra a
    exact h ⟨i+2, a, hb i b⟩
  by_cases a : A 0
  · exact ha 3 (ba 1 (ab 4 (ba 2 (ab 0 a)))) a
  · have b : B 0 := Classical.byContradiction fun k => h ⟨0,a,k⟩
    exact hb 3 (ab 1 (ba 4 (ab 2 (ba 0 b)))) b

/-- A choice of common neighbors, indexed by the pentagon. -/
def Via (G : SimpleGraph V) (P : Index → V) (x : V) (a : Index → V) :=
  ∀ i, G.Adj x (a i) ∧ G.Adj (a i) (P i)

theorem consecutive {a : Index → V} {x : V} (tf : TriangleFree G)
    (p : Cycle G P) (h : Via G P x a) {i j} (e : Near i j) : a i ≠ a j := by
  intro same
  have u := (h i).2
  rw [same] at u
  exact tf u ((p i j).mpr e) (h j).2

theorem collision {a : Index → V} {x : V} (tf : TriangleFree G)
    (p : Cycle G P) (h : Via G P x a) (i : Index) :
    a i = a (i+2) → a (i+2) ≠ a (i+2+2) := by
  intro u v
  exact consecutive tf p h ((show ∀ j : Index, Near j (j+2+2) by decide) i) (u.trans v)

def col (i : Fin 3) : Index := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

theorem three {a : Index → V} {x : V} (tf : TriangleFree G)
    (p : Cycle G P) (h : Via G P x a) (i : Index) (ok : a i ≠ a (i+2)) :
    Function.Injective fun j => a (i + col j) := by
  intro j k eq
  by_contra bad
  have cases3 : ∀ (q : Index) (u v : Fin 3), u ≠ v →
      Near (q + col u) (q + col v) ∨
      (q + col u = q ∧ q + col v = q + 2) ∨
      (q + col u = q + 2 ∧ q + col v = q) := by decide
  change a (i + col j) = a (i + col k) at eq
  rcases cases3 i j k bad with h₀ | ⟨a₀,b₀⟩ | ⟨a₀,b₀⟩
  · exact consecutive tf p h h₀ eq
  · rw [a₀,b₀] at eq
    exact ok eq
  · rw [a₀,b₀] at eq
    exact ok eq.symm

theorem unique_cycle (p : Cycle G P) : Function.Injective P := by
  intro i j e
  by_contra ne
  have sep : ∀ u v : Index, u ≠ v → ∃ k, Near u k ∧ ¬ Near v k := by decide
  obtain ⟨k,hu,hv⟩ := sep i j ne
  have h := (p _ _).mpr hu
  rw [e] at h
  exact hv ((p _ _).mp h)

/-- The pentagon, two extra branch vertices, and two rows of three
internal vertices. -/
abbrev Slot := Index ⊕ Bool ⊕ (Bool × Fin 3)

def cyclePt (i : Index) : Slot := .inl i
def branch (b : Bool) : Slot := .inr (.inl b)
def middle (b : Bool) (j : Fin 3) : Slot := .inr (.inr (b,j))

/-- The eighteen required edges on the thirteen positions.
The arcs of the pentagon have lengths 1, 1 and 3. -/
def Pattern (G : SimpleGraph V) (f : Slot → V) : Prop :=
  (∀ i, G.Adj (f (cyclePt i)) (f (cyclePt (i+1)))) ∧
    G.Adj (f (branch false)) (f (branch true)) ∧
    ∀ b j, G.Adj (f (branch b)) (f (middle b j)) ∧
      G.Adj (f (middle b j)) (f (cyclePt (col j)))

theorem join_injective {α β : Type*} {a : α → V} {b : β → V}
    (left : Function.Injective a) (right : Function.Injective b)
    (apart : ∀ i j, a i ≠ b j) : Function.Injective (Sum.elim a b) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (left h)
    | inr j => exact False.elim (apart i j h)
  | inr i =>
    cases y with
    | inl j => exact False.elim (apart j i (Eq.symm h))
    | inr j => exact congrArg Sum.inr (right h)

theorem outside {x : V} (p : Cycle G P) (h : Blank G P x) (i) : P i ≠ x := by
  intro e
  have a := (p _ _).mpr (next i)
  rw [e] at a
  exact h _ a

/-- It suffices to have a common neighbor at each of ten pairs.
No maximality is required elsewhere. -/
theorem from_witnesses (tf : TriangleFree G) (p : Cycle G P) (u : Bool → V)
    (uv : G.Adj (u false) (u true)) (away : ∀ b, Blank G P (u b))
    (a : Bool → Index → V) (h : ∀ b, Via G P (u b) (a b)) :
    ∃ f : Slot → V, Function.Injective f ∧ Pattern G f ∧
      (∀ b, f (branch b) = u b) ∧ ∃ i, ∀ j, f (cyclePt j) = P (i+j) := by
  obtain ⟨i,hl,hr⟩ := uncovered _ _ (collision tf p (h false)) (collision tf p (h true))
  let q (j : Index) := P (i+j)
  let v (w : Bool × Fin 3) := a w.1 (i + col w.2)
  let f := Sum.elim q (Sum.elim u v)
  have edge : ∀ b c, b ≠ c → G.Adj (u b) (u c) := by
    intro b c e
    cases b <;> cases c
    · exact False.elim (e rfl)
    · exact uv
    · exact uv.symm
    · exact False.elim (e rfl)
  have hv : Function.Injective v := by
    rintro ⟨b,j⟩ ⟨c,k⟩ eq
    change a b (i + col j) = a c (i + col k) at eq
    by_cases bc : b = c
    · subst c
      have ok : a b i ≠ a b (i+2) := by cases b <;> assumption
      exact congrArg (Prod.mk b) (three tf p (h b) i ok eq)
    · have w := (h b (i + col j)).1
      rw [eq] at w
      exact False.elim (tf (edge b c bc) (h c _).1 w)
  have hu : Function.Injective u := by
    intro b c eq
    by_contra bc
    exact (edge b c bc).ne eq
  have join : Function.Injective (Sum.elim u v) := by
    apply join_injective hu hv
    rintro b ⟨c,k⟩ eq
    have w := (h c (i + col k)).2
    change u b = a c (i + col k) at eq
    rw [← eq] at w
    exact away b _ w
  have hq : Function.Injective q := fun _ _ eq => add_left_cancel (unique_cycle p eq)
  refine ⟨f,join_injective hq join ?_,?_,fun _ => rfl,i,fun _ => rfl⟩
  · rintro j (b|⟨b,k⟩)
    · exact outside p (away b) (i+j)
    · intro eq
      change P (i+j) = a b (i + col k) at eq
      have w := (h b (i + col k)).1
      rw [← eq] at w
      exact away b _ w
  · refine ⟨fun j => (p (i+j) (i+(j+1))).mpr (Or.inl (add_assoc ..)),uv,?_⟩
    exact fun b j => h b (i + col j)

def Saturated (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y⦄, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj z y

theorem saturated_pattern (tf : TriangleFree G) (sat : Saturated G)
    (p : Cycle G P) {x y : V} (uv : G.Adj x y) (hx : Blank G P x)
    (hy : Blank G P y) :
    ∃ f : Slot → V, Function.Injective f ∧ Pattern G f ∧
      f (branch false) = x ∧ f (branch true) = y ∧
      ∃ i, ∀ j, f (cyclePt j) = P (i+j) := by
  let u (b : Bool) := if b then y else x
  have miss (b : Bool) : Blank G P (u b) := by
    cases b
    · exact hx
    · exact hy
  have common' (b : Bool) (j : Index) :
      ∃ z, G.Adj (u b) z ∧ G.Adj z (P j) :=
    sat (Ne.symm (outside p (miss b) j)) (miss b j)
  obtain ⟨a,h⟩ := Classical.axiomOfChoice
    (fun b => Classical.axiomOfChoice (common' b))
  obtain ⟨f,inj,pat,endpoints,rot⟩ := from_witnesses tf p u uv miss a h
  exact ⟨f,inj,pat,endpoints false,endpoints true,rot⟩

/-- Select just the pattern edges, in both directions. -/
def step : Slot → Slot → Bool
  | .inl i, .inl j => decide (Near i j)
  | .inr (.inl b), .inr (.inl c) => b != c
  | .inr (.inl b), .inr (.inr (c,_)) => b == c
  | .inr (.inr (c,_)), .inr (.inl b) => b == c
  | .inl i, .inr (.inr (_,j)) => i == col j
  | .inr (.inr (_,j)), .inl i => i == col j
  | _, _ => false

theorem lift_step {f : Slot → V} (p : Pattern G f) {s t} (e : step s t = true) :
    G.Adj (f s) (f t) := by
  rcases s with i | b | ⟨b,j⟩ <;> rcases t with k | c | ⟨c,l⟩ <;> simp [step] at e
  · rcases e with rfl | rfl
    · exact p.1 _
    · exact (p.1 _).symm
  · subst i
    exact (p.2.2 c l).2.symm
  · cases b <;> cases c <;> simp_all only [not_true_eq_false, Bool.false_eq_true,
      Bool.true_eq_false, not_false_eq_true]
    · exact p.2.1
    · exact p.2.1.symm
  · subst c
    exact (p.2.2 b l).1
  · subst k
    exact (p.2.2 b j).2
  · subst c
    exact (p.2.2 b j).1.symm

def label : Slot → Index
  | .inl i => if i < 2 then i else 2
  | .inr (.inl b) | .inr (.inr (b,_)) => if b then 4 else 3

def switchAt : Slot → Bool
  | .inl i => i == 3
  | .inr (.inl _) => true
  | _ => false

def center : Index → Slot
  | 0 => cyclePt 0
  | 1 => cyclePt 1
  | 2 => cyclePt 3
  | 3 => branch false
  | _ => branch true

/-- Each branch set is a star of edges made even by switching.
Every two stars are joined by an edge that stays odd. -/
theorem odd_model {f : Slot → V} (p : Pattern G f) :
    (∀ i, label (center i) = i) ∧
    (∀ s, s ≠ center (label s) →
      G.Adj (f s) (f (center (label s))) ∧ switchAt s ≠ switchAt (center (label s))) ∧
    (∀ i j, i ≠ j → ∃ s t, label s = i ∧ label t = j ∧
      G.Adj (f s) (f t) ∧ switchAt s = switchAt t) := by
  refine ⟨by decide,?_,?_⟩
  · have stars : ∀ s, s ≠ center (label s) →
        step s (center (label s)) = true ∧ switchAt s ≠ switchAt (center (label s)) := by
      decide
    intro s hs
    exact ⟨lift_step p (stars s hs).1,(stars s hs).2⟩
  · have links : ∀ i j, i ≠ j → ∃ s t, label s = i ∧ label t = j ∧
        step s t = true ∧ switchAt s = switchAt t := by decide
    intro i j h
    obtain ⟨s,t,u,v,e,w⟩ := links i j h
    exact ⟨s,t,u,v,lift_step p e,w⟩

end MasterThesis.RemotePentagon
