module

public import ChapterTwo.RootExtension
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace MasterThesis.BipartiteRemainder

open MasterThesis.IndependentSets
open scoped Classical

variable {V U : Type*} (R : SimpleGraph U)

/-- The empty set is allowed on both sides. -/
abbrev Label := {S : Set U // ∀ u v, u ∈ S → v ∈ S → ¬ R.Adj u v}

def first : SimpleGraph (U ⊕ Label R) := extend R (fun i : Label R => i.val)

def other (j : Label R) : Set (U ⊕ Label R) :=
  {a | match a with
    | .inl u => u ∈ j.val
    | .inr i => ∀ v, v ∈ i.val → v ∈ j.val → False}

/-- Two independent sides, adjacent precisely for disjoint labels. -/
def double : SimpleGraph ((U ⊕ Label R) ⊕ Label R) := extend (first R) (other R)

theorem triangle_free (tf : Free R) : Free (double R) := by
  have h : Free (first R) :=
    IndependentSets.triangle_free R _ tf (fun i => i.property)
  apply IndependentSets.triangle_free _ _ h
  rintro j (u|i) (v|k) a b e
  · exact j.property u v a b e
  · exact b u e a
  · exact a v e b
  · exact e

variable (G : SimpleGraph V) (S : Set V)

/-- Only edges outside S have to respect this coloring. -/
def Sides (c : V → Bool) :=
  ∀ ⦃u v⦄, u ∉ S → v ∉ S → G.Adj u v → c u ≠ c v

def mark (tf : Free G) (v : V) : Label (G.induce S) :=
  ⟨{u | G.Adj v u.val}, fun _ _ a b => tf (SimpleGraph.Adj.symm a) b⟩

def locate (tf : Free G) (c : V → Bool) (v : V) :
    (S ⊕ Label (G.induce S)) ⊕ Label (G.induce S) :=
  if h : v ∈ S then .inl (.inl ⟨v,h⟩)
  else if c v then .inr (mark G S tf v) else .inl (.inr (mark G S tf v))

/-- No maximality of the source graph is required. -/
theorem maps (tf : Free G) (c : V → Bool) (hc : Sides G S c)
    {u v : V} (e : G.Adj u v) :
    (double (G.induce S)).Adj (locate G S tf c u) (locate G S tf c v) := by
  unfold locate
  by_cases a : u ∈ S <;> by_cases b : v ∈ S
  · rw [dite_eq_left a,dite_eq_left b]
    exact e
  · rw [dite_eq_left a,dite_eq_right b]
    split <;> exact e.symm
  · rw [dite_eq_right a,dite_eq_left b]
    split <;> exact e
  rw [dite_eq_right a,dite_eq_right b]
  have diff := hc a b e
  cases cu : c u <;> cases cv : c v
  · exact (diff (cu.trans cv.symm)).elim
  · exact fun _ d f => tf e f d
  · exact fun _ d f => tf e d f
  · exact (diff (cu.trans cv.symm)).elim

/-- The two empty labels distinguish the two sides. -/
def empty : Label R := ⟨∅, fun _ _ a => False.elim a⟩

def singleton (v : U) : Label R :=
  ⟨{u | u = v}, by
    rintro u w (a : u = v) (b : w = v)
    rw [a,b]
    exact R.irrefl⟩

theorem filled : RootExtension.Filled (double R) := by
  rintro ((u|i)|j) ((v|k)|l) _ h
  · change ¬ R.Adj u v at h
    let t : Label R := ⟨{w | w = u ∨ w = v}, by
      rintro a b (ha : a = u ∨ a = v) (hb : b = u ∨ b = v)
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact R.irrefl
      · exact h
      · exact fun e => h e.symm
      · exact R.irrefl⟩
    exact ⟨.inl (.inr t), Or.inl rfl, Or.inr rfl⟩
  · refine ⟨.inr (singleton R u), rfl, ?_⟩
    exact fun w a (b : w = u) => h (b ▸ a)
  · refine ⟨.inl (.inr (singleton R u)), rfl, ?_⟩
    exact fun w (a : w = u) b => h (a ▸ b)
  · refine ⟨.inr (singleton R v), ?_, rfl⟩
    exact fun w a (b : w = v) => h (b ▸ a)
  · exact ⟨.inr (empty R), fun _ _ f => f, fun _ _ f => f⟩
  · change ¬ (∀ v, v ∈ i.val → v ∈ l.val → False) at h
    by_contra none
    exact h (fun v a b => none ⟨.inl (.inl v), a, b⟩)
  · refine ⟨.inl (.inr (singleton R v)), ?_, rfl⟩
    exact fun w (a : w = v) b => h (a ▸ b)
  · change ¬ (∀ v, v ∈ k.val → v ∈ j.val → False) at h
    by_contra none
    exact h (fun v a b => none ⟨.inl (.inl v), b, a⟩)
  · exact ⟨.inl (.inr (empty R)), fun _ f _ => f, fun _ f _ => f⟩

theorem determined {x y : (U ⊕ Label R) ⊕ Label R}
    (h : ∀ w, (double R).Adj x w ↔ (double R).Adj y w) : x = y := by
  rcases x with (u|i)|j <;> rcases y with (v|k)|l
  · have e : v = u := (h (.inl (.inr (singleton R u)))).mp rfl
    rw [e]
  · exact False.elim ((h (.inr (empty R))).mpr (fun _ _ f => f))
  · exact False.elim ((h (.inl (.inr (empty R)))).mpr (fun _ f _ => f))
  · exact False.elim ((h (.inr (empty R))).mp (fun _ _ f => f))
  · have e : i = k := Subtype.ext (Set.ext (fun w => h (.inl (.inl w))))
    rw [e]
  · exact False.elim ((h (.inr (empty R))).mp (fun _ _ f => f))
  · exact False.elim ((h (.inl (.inr (empty R)))).mp (fun _ f _ => f))
  · exact False.elim ((h (.inr (empty R))).mpr (fun _ _ f => f))
  · have e : j = l := Subtype.ext (Set.ext (fun w => h (.inl (.inl w))))
    rw [e]

/-- The target cannot be compressed into a smaller triangle-free graph. -/
theorem injective (tf : Free R) (hg : Free G) (f : ((U ⊕ Label R) ⊕ Label R) → V)
    (map : ∀ ⦃a b⦄, (double R).Adj a b → G.Adj (f a) (f b)) : Function.Injective f := by
  apply RootExtension.injective _ (filled R) _ G hg f map
  intro u v ne
  by_contra none
  have sub : ∀ w, (double R).Adj u w → (double R).Adj v w := by
    intro w e
    by_contra miss
    exact none ⟨w,e,miss⟩
  apply ne
  apply determined R
  intro w
  refine ⟨sub w, ?_⟩
  intro e
  have uw : u ≠ w := by
    rintro rfl
    exact (double R).irrefl (sub v e.symm)
  by_contra miss
  obtain ⟨z,uz,wz⟩ := filled R uw miss
  exact triangle_free R tf e wz (sub z uz)

def rest (u v : V) : Set V := {w | ¬ G.Adj u w ∧ ¬ G.Adj v w}

theorem sides_at (tf : Free G) (u v : V) :
    Sides G (rest G u v) (fun w => decide (G.Adj u w)) := by
  intro a b ha hb e eq
  have h : G.Adj u a ↔ G.Adj u b := by simpa using eq
  have ua : ¬ G.Adj u a := fun p => tf p e (h.mp p)
  have ub : ¬ G.Adj u b := fun p => ua (h.mpr p)
  have va : G.Adj v a := by
    by_contra m
    exact ha ⟨ua,m⟩
  exact hb ⟨ub,tf va e⟩

/-- It suffices that the two neighborhoods cover the vertices outside the residue.
Adjacency of the roots is needed only for the stronger disjointness description. -/
theorem at_roots (tf : Free G) (u v : V) :
    ∃ f : V → ((rest G u v ⊕ Label (G.induce (rest G u v))) ⊕
        Label (G.induce (rest G u v))), ∀ ⦃a b⦄, G.Adj a b →
        (double (G.induce (rest G u v))).Adj (f a) (f b) :=
  ⟨_, fun _ _ e => maps G _ tf _ (sides_at G tf u v) e⟩

open Finset MasterThesis.OptimalCuts

section Transfer
variable [Fintype V] [Fintype U] (x : V → ℝ) (f : V → U)

def push (a : U) := ∑ v, if f v = a then x v else 0

theorem sum_push (h : U → ℝ) :
    ∑ a, push x f a * h a = ∑ v, x v * h (f v) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem push_weights (hx : ∀ v, 0 ≤ x v) (one : ∑ v, x v = 1) :
    (∀ a, 0 ≤ push x f a) ∧ ∑ a, push x f a = 1 := by
  constructor
  · intro a
    exact sum_nonneg fun v _ => by split <;> simp [hx]
  · simpa [one] using sum_push x f (fun _ => 1)

/-- The cost on the target can count edges missing between two fibers. -/
theorem pull_cost (hx : ∀ v, 0 ≤ x v)
    (map : ∀ ⦃i j⦄, G.Adj i j → R.Adj (f i) (f j)) (c : U → Bool) :
    price G x (c ∘ f) ≤ price R (push x f) c := by
  unfold price cost exposure
  rw [sum_push x f]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx i)
  rw [sum_push x f]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hx j)
  unfold mono
  split
  · next h => rw [ite_eq_left ⟨map h.1,h.2⟩]
  · split <;> simp

def Bound {W : Type*} [Fintype W] (H : SimpleGraph W) :=
  ∀ y : W → ℝ, (∀ w, 0 ≤ y w) → ∑ w, y w = 1 → ∃ c, price H y c ≤ 1/25

theorem pull_bound (map : ∀ ⦃i j⦄, G.Adj i j → R.Adj (f i) (f j))
    (bound : Bound R) : Bound G := by
  intro y hy one
  obtain ⟨pos,total⟩ := push_weights y f hy one
  obtain ⟨c,hc⟩ := bound _ pos total
  exact ⟨c ∘ f, (pull_cost R G y f hy map c).trans hc⟩

end Transfer

theorem from_double [Fintype V] [Fintype U] [Fintype S]
    [Fintype (Label (G.induce S))]
    (tf : Free G) (c : V → Bool) (hc : Sides G S c)
    (bound : Bound (double (G.induce S)))
    (f : U → V) (map : ∀ ⦃i j⦄, R.Adj i j → G.Adj (f i) (f j)) : Bound R :=
  pull_bound _ R (locate G S tf c ∘ f) (fun _ _ e => maps G S tf c hc (map e)) bound

end MasterThesis.BipartiteRemainder
