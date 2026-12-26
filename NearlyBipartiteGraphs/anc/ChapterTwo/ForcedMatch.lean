module

public import ChapterTwo.CoverMatching
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace MasterThesis.ForcedMatch
open Finset CoverMatching

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {E : Finset (V × V)} {L R A B : Finset V}

/-- A least cover can use both endpoints. -/
def Double (E : Finset (V × V)) (e : V × V) : Prop :=
  ∃ L R, Least E L R ∧ e.1 ∈ L ∧ e.2 ∈ R

omit [Fintype V] in
theorem lattice (h : Least E L R) (g : Least E A B) :
    Least E (L ∪ A) (R ∩ B) ∧ Least E (L ∩ A) (R ∪ B) := by
  have p : Covers E (L ∪ A) (R ∩ B) := by
    intro e he
    rw [mem_union,mem_inter]
    rcases h.1 e he with l|r
    · exact .inl (.inl l)
    rcases g.1 e he with a|b
    · exact .inl (.inr a)
    exact .inr ⟨r,b⟩
  have q : Covers E (L ∩ A) (R ∪ B) := by
    intro e he
    rw [mem_inter,mem_union]
    rcases h.1 e he with l|r
    · rcases g.1 e he with a|b
      · exact .inl ⟨l,a⟩
      exact .inr (.inr b)
    exact .inr (.inl r)
  have o := card_union_add_card_inter L A
  have r := card_union_add_card_inter R B
  have z := g.2 _ _ p
  have y := g.2 _ _ q
  exact ⟨⟨p, fun X Y a => by have := h.2 X Y a; omega⟩,
    ⟨q, fun X Y a => by have := h.2 X Y a; omega⟩⟩

omit [DecidableEq V] in
theorem select (E : Finset (V × V)) (P : Finset V → Finset V → Prop)
    (w : ∃ X Y, Least E X Y ∧ P X Y) (size : Finset V → Finset V → ℕ) :
    ∃ X Y, Least E X Y ∧ P X Y ∧
      ∀ A B, Least E A B → P A B → size X Y ≤ size A B := by
  classical
  let s := univ.filter fun c : Finset V × Finset V => Least E c.1 c.2 ∧ P c.1 c.2
  have m (X Y : Finset V) : (X,Y) ∈ s ↔ Least E X Y ∧ P X Y := by simp [s]
  obtain ⟨X,Y,h⟩ := w
  obtain ⟨⟨L,R⟩,hl,low⟩ := exists_min_image s (fun c => size c.1 c.2)
    ⟨(X,Y), (m _ _).mpr h⟩
  exact ⟨L,R,((m _ _).mp hl).1,((m _ _).mp hl).2,
    fun A B g p => low (A,B) ((m _ _).mpr ⟨g,p⟩)⟩

/-- All double edges at one left endpoint can be covered twice at once. -/
theorem star {x y : V} (d : Double E (x,y)) :
    ∃ A B, Least E A B ∧ x ∈ A ∧ ∀ z, Double E (x,z) → z ∈ B := by
  obtain ⟨L,R,h,l,_⟩ := d
  obtain ⟨A,B,g,a,low⟩ := select E (fun X _ => x ∈ X)
    ⟨L,R,h,l⟩ (fun X _ => X.card)
  refine ⟨A,B,g,a,?_⟩
  rintro z ⟨U,W,u,i,j⟩
  have b := (lattice g u).2
  have k : A.card ≤ (A ∩ U).card := low _ _ b (mem_inter.mpr ⟨a,i⟩)
  have t := eq_of_subset_of_card_le (subset_union_left : B ⊆ B ∪ W)
    (by have := b.2 _ _ g.1; omega)
  exact t.symm ▸ (mem_union_right B j : z ∈ B ∪ W)

/-- Among least covers using a right vertex, minimize their right size.
All possible left ends of double edges must be in this cover. -/
theorem sources {e : V × V} (d : Double E e) (h : Least E L R) :
    ∃ X : Finset V, X.card < L.card + R.card ∧ ∀ f ∈ E, Double E f → f.1 ∈ X := by
  obtain ⟨U,W,u,_,j⟩ := d
  obtain ⟨A,B,g,b,low⟩ := select E (fun _ Y => Y.Nonempty)
    ⟨U,W,u,e.2,j⟩ (fun _ Y => Y.card)
  have pos := card_pos.mpr b
  refine ⟨A,by have := g.2 _ _ h.1; omega,?_⟩
  rintro f fe ⟨X,Y,a,i,m⟩
  by_contra no
  have p := (lattice g a).1
  have k : B.card ≤ (B ∩ Y).card :=
    low _ _ p ⟨f.2,mem_inter.mpr ⟨(g.1 _ fe).resolve_left no,m⟩⟩
  have t := eq_of_subset_of_card_le (subset_union_left : A ⊆ A ∪ X)
    (by have := p.2 _ _ g.1; omega)
  exact no (t.symm ▸ (mem_union_right A i : f.1 ∈ A ∪ X))

/-- Deleting both ends of a prescribed edge reduces the cover number
by at most two, or by at most one if no least cover uses both. -/
theorem rooted {e : V × V} (he : e ∈ E) (h : Least E L R) :
    ∃ M ⊆ E, Matching M ∧ e ∈ M ∧ L.card + R.card ≤ M.card + 1 ∧
      (¬ Double E e → L.card + R.card ≤ M.card) := by
  let F := E.filter fun d => d.1 ≠ e.1 ∧ d.2 ≠ e.2
  obtain ⟨A,B,g⟩ := least_exists F
  obtain ⟨M,sub,m,mc⟩ := konig g
  have far (d) (hd : d ∈ M) : d.1 ≠ e.1 ∧ d.2 ≠ e.2 := (mem_filter.mp (sub hd)).2
  have free : e ∉ M := fun i => (far e i).1 rfl
  have cov : Covers E (insert e.1 A) (insert e.2 B) := by
    intro d hd
    rw [mem_insert,mem_insert]
    by_cases a : d.1 = e.1
    · exact .inl (.inl a)
    by_cases b : d.2 = e.2
    · exact .inr (.inl b)
    exact (g.1 d (mem_filter.mpr ⟨hd,a,b⟩)).imp .inr .inr
  have upper := h.2 _ _ cov
  have l := card_insert_le e.1 A
  have r := card_insert_le e.2 B
  have out : (insert e M).card = M.card + 1 := card_insert_of_notMem free
  refine ⟨insert e M,insert_subset he (sub.trans (filter_subset ..)),?_,
    mem_insert_self ..,by omega,?_⟩
  · intro p hp q hq eq
    rcases mem_insert.mp hp with rfl|a <;> rcases mem_insert.mp hq with rfl|b
    · rfl
    · exact (eq.elim (fun k => (far _ b).1 k.symm) (fun k => (far _ b).2 k.symm)).elim
    · exact (eq.elim (far _ a).1 (far _ a).2).elim
    exact m _ a _ b eq
  · intro no
    by_contra bad
    exact no ⟨_,_,⟨cov,fun X Y z => by have := h.2 _ _ z; omega⟩,
      mem_insert_self ..,mem_insert_self ..⟩

end MasterThesis.ForcedMatch
