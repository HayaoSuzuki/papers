module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace MasterThesis.PentagonGrid

abbrev Index := Fin 5
abbrev Cell := Index × Index

abbrev Near (i j : Index) : Prop := i + 1 = j ∨ j + 1 = i

abbrev Conflict (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ Near p.2 q.2) ∨ (p.2 = q.2 ∧ Near p.1 q.1)

def turn (a : Index) (s : Bool) (i : Index) := if s then a - i else a + i

def back (a : Index) (s : Bool) (i : Index) := if s then a - i else i - a

def holes : List Cell :=
  [(0,0), (0,1), (0,3), (1,1), (1,2), (1,4), (2,0), (3,1), (4,0), (4,2)]

def blocked (q : Fin 4) : List Cell :=
  holes ++ match q with
    | 0 => [(2,1), (2,3), (3,2), (3,4), (4,3)]
    | 1 => [(0,4), (1,3), (2,2), (3,3), (3,4)]
    | 2 => [(2,2), (2,3), (3,2), (3,4), (4,4)]
    | _ => [(2,2), (2,3), (3,3), (3,4), (4,4)]

theorem covers_holes (q : Fin 4) {i j} (h : (i,j) ∉ blocked q) : (i,j) ∉ holes :=
  fun e => h (List.mem_append_left _ e)

def inverse (a b : Index) (s : Bool) (p : Cell) : Cell := (back a s p.1, p.2 - b)

def Fits (P : Cell → Prop) : Prop :=
  ∃ (a b : Index) (s : Bool) (q : Fin 4), ∀ i j, P (i,j) → (turn a s i, b + j) ∉ blocked q

/-- Three specified entries in a transversal of slope 2 or -2. -/
def triple (b : Index) (s : Bool) : List Cell :=
  [(0,b), (1,turn b s 2), (2,turn b s 4)]

inductive Tree
  | accept (a b : Index) (s : Bool) (q : Fin 4)
  | reject (b : Index) (s : Bool)
  | split (i j : Index) (occupied empty : Tree)

/-- A leaf either clears a set of fifteen cells, or exhibits the forbidden triple. -/
def Tree.valid (T : Tree) (yes no : List Cell) : Bool :=
  match T with
  | .accept a b s z => (blocked z).all fun p =>
      let q := inverse a b s p
      no.contains q || yes.any fun c => decide (Conflict c q)
  | .reject b s => (triple b s).all (fun p => yes.contains p)
  | .split i j l r => l.valid ((i,j)::yes) no && r.valid yes ((i,j)::no)

theorem back_turn : ∀ a s i, back a s (turn a s i) = i := by decide

theorem sound (P : Cell → Prop) (sep : ∀ p q, P p → P q → ¬ Conflict p q)
    (ban : ∀ b s, ¬ ∀ p ∈ triple b s, P p) (T : Tree) (yes no : List Cell)
    (hy : ∀ p ∈ yes, P p) (hn : ∀ p ∈ no, ¬ P p)
    (cert : T.valid yes no = true) : Fits P := by
  induction T generalizing yes no with
  | accept a b s z =>
    refine ⟨a,b,s,z,?_⟩
    intro i j hp h
    change ((blocked z).all _) = true at cert
    have w := List.all_eq_true.mp cert _ h
    have eq : inverse a b s (turn a s i, b+j) = (i,j) := by
      simp [inverse, back_turn]
    simp only [eq, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
      decide_eq_true_eq] at w
    rcases w with w | ⟨q,hq,e⟩
    · exact hn _ w hp
    · exact sep _ _ (hy _ hq) hp e
  | reject b s =>
    apply False.elim
    apply ban b s
    intro p hp
    change ((triple b s).all _) = true at cert
    exact hy _ (List.contains_iff_mem.mp (List.all_eq_true.mp cert _ hp))
  | split i j l r hl hr =>
    rw [Tree.valid, Bool.and_eq_true] at cert
    by_cases h : P (i,j)
    · apply hl _ _ _ hn cert.1
      simpa only [List.forall_mem_cons] using And.intro h hy
    · apply hr _ _ hy _ cert.2
      simpa only [List.forall_mem_cons] using And.intro h hn

def cover : Tree :=
  (.split 2 1
    (.split 3 4
      (.split 1 3
        (.reject 0 true)
        (.split 4 2
          (.accept 2 3 false 1)
          (.split 0 2 (.accept 0 2 true 2) (.accept 4 1 true 0))))
      (.split 1 3
        (.reject 0 true)
        (.split 4 2
          (.split 2 3 (.accept 2 1 true 2) (.accept 1 0 true 0))
          (.split 3 3
            (.split 0 2
              (.split 1 4 (.reject 2 false) (.accept 4 4 false 0))
              (.split 1 4 (.accept 1 0 true 2) (.accept 0 4 true 0)))
            (.split 2 4
              (.split 0 2
                (.split 4 3 (.accept 3 3 false 2) (.accept 3 3 false 0))
                (.split 0 3 (.accept 0 4 true 2) (.accept 1 0 true 1)))
              (.split 0 3
                (.accept 0 4 true 3)
                (.split 4 4
                  (.split 1 2 (.accept 0 4 true 3) (.accept 1 3 true 0))
                  (.accept 0 2 true 0))))))))
    (.split 1 2
      (.split 2 4
        (.reject 0 false)
        (.split 4 3
          (.split 3 0
            (.accept 0 2 true 0)
            (.split 4 1 (.accept 4 1 true 2) (.accept 0 2 true 1)))
          (.split 3 3
            (.split 3 1
              (.accept 2 1 false 2)
              (.split 3 0
                (.split 4 1 (.accept 1 0 true 2) (.accept 1 0 true 0))
                (.accept 3 2 false 1)))
            (.split 3 0
              (.split 3 2 (.accept 0 4 true 3) (.accept 3 2 true 1))
              (.split 4 1
                (.accept 3 0 true 0)
                (.split 3 2 (.accept 3 0 true 0) (.accept 1 0 false 0)))))))
      (.split 2 4
        (.split 3 1
          (.split 4 3
            (.accept 4 4 true 1)
            (.split 0 2 (.accept 0 2 false 2) (.accept 4 1 false 0)))
          (.split 4 2
            (.split 1 3 (.accept 4 1 false 2) (.accept 3 0 false 0))
            (.split 0 3
              (.split 2 2 (.accept 3 0 false 2) (.accept 4 1 false 1))
              (.split 3 3
                (.accept 0 2 false 3)
                (.split 4 4
                  (.split 2 2 (.accept 0 2 false 3) (.accept 3 3 false 0))
                  (.accept 2 2 false 0))))))
        (.split 4 3
          (.split 3 1
            (.split 1 3
              (.accept 3 3 true 2)
              (.split 2 3 (.accept 4 4 true 0) (.accept 3 3 true 0)))
            (.split 3 0
              (.split 2 3
                (.accept 1 3 true 2)
                (.split 1 4
                  (.split 3 2 (.accept 1 3 true 2) (.accept 3 0 false 1))
                  (.accept 2 2 false 0)))
              (.split 2 3
                (.accept 0 2 true 3)
                (.split 1 4
                  (.split 3 2 (.accept 0 2 true 3) (.accept 3 3 true 0))
                  (.accept 2 2 true 0)))))
          (.split 3 4
            (.split 1 3
              (.split 4 2
                (.accept 1 0 false 1)
                (.split 3 1 (.accept 3 3 true 2) (.accept 2 2 true 0)))
              (.split 4 2
                (.split 2 2 (.accept 0 4 false 2) (.accept 0 4 false 0))
                (.split 3 1
                  (.split 0 2
                    (.split 2 3 (.accept 4 4 true 0) (.accept 3 3 true 0))
                    (.split 2 2 (.accept 0 4 false 2) (.accept 0 4 false 0)))
                  (.split 3 2
                    (.split 0 3 (.accept 3 0 true 2) (.accept 2 4 true 2))
                    (.accept 4 1 true 1)))))
            (.split 3 2
              (.split 1 3
                (.split 2 0 (.accept 3 0 true 1) (.accept 3 3 false 0))
                (.split 0 2
                  (.split 2 0 (.accept 2 4 true 2) (.accept 1 3 true 0))
                  (.accept 2 4 true 0)))
              (.split 2 3
                (.split 3 1
                  (.split 4 2 (.accept 1 0 false 2) (.accept 2 1 false 1))
                  (.split 4 2
                    (.split 2 0 (.accept 1 0 false 2) (.accept 3 2 true 1))
                    (.split 0 2
                      (.split 2 0 (.accept 2 4 true 2) (.accept 1 3 true 0))
                      (.accept 2 4 true 0))))
                (.split 3 0
                  (.split 4 2
                    (.split 1 3 (.accept 4 1 false 2) (.accept 3 0 false 0))
                    (.split 1 3
                      (.accept 1 3 false 2)
                      (.split 0 2 (.accept 2 4 false 2) (.accept 2 4 false 0))))
                  (.split 4 1
                    (.split 0 3
                      (.accept 2 4 false 0)
                      (.split 1 3 (.accept 1 3 false 2) (.accept 1 3 false 0)))
                    (.split 0 3
                      (.accept 0 4 false 3)
                      (.split 1 4
                        (.split 4 2 (.accept 0 4 false 3) (.accept 1 3 false 0))
                        (.accept 0 2 false 0))))))))))))

theorem anchored (P : Cell → Prop) (p : P (0,0))
    (sep : ∀ i j, P i → P j → ¬ Conflict i j)
    (ban : ∀ b s, ¬ ∀ q ∈ triple b s, P q) : Fits P := by
  exact sound P sep ban cover [(0,0)] [] (by simpa using p) (by simp) (by decide +kernel)

end MasterThesis.PentagonGrid
