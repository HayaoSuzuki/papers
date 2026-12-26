module

public import ChapterTwo.RemotePentagon
public import ChapterTwo.DisjointChoices
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace MasterThesis.PentagonDiagonals
open PentagonGrid PentagonProfiles CoverMatching Finset

variable {V : Type*} {G : SimpleGraph V} {P : Index → V}

def tip (i : Index) (b : Bool) : Index := if b then i+2 else i

def old (P : Index → V) (i : Index) : V × V := (P (i+4),P (i+3))

def point (e : V × V) (b : Bool) : V := if b then e.2 else e.1

def Touch (e f : V × V) : Prop := ∃ a b, point e a = point f b

def Middle (G : SimpleGraph V) (P : Index → V) (i : Index) (e : V × V) : Prop :=
  G.Adj e.1 e.2 ∧ ∀ b, G.Adj (point e b) (P (tip i b))

variable {i j : Index} {e f g : V × V}

theorem original (p : Cycle G P) (i) : Middle G P i (old P i) := by
  have h : ∀ a : Index, Near (a+4) (a+3) ∧ Near (a+4) a ∧ Near (a+3) (a+2) := by decide
  refine ⟨(p _ _).mpr (h i).1, ?_⟩
  rintro (_|_)
  · exact (p _ _).mpr (h i).2.1
  · exact (p _ _).mpr (h i).2.2

theorem swap {e f : V × V} (h : Touch e f) : Touch f e := by
  obtain ⟨a,b,w⟩ := h
  exact ⟨b,a,w.symm⟩

theorem other (h : Middle G P i e) (a : Bool) :
    G.Adj (point e a) (point e (!a)) := by
  cases a
  · exact h.1
  exact h.1.symm

theorem side (tf : TriangleFree G) (p : Cycle G P) (h : Middle G P i e) (a : Bool)
    {l} (k : point e a = P l) :
    point e a = point (old P i) a := by
  have u := h.2 a
  rw [k] at u
  have v : ¬ Near l (tip i (!a)) := by
    intro r
    apply tf (other h a) (h.2 (!a))
    rw [k]
    exact (p _ _).mpr r
  have z : ∀ a i l, Near l (tip i a) → ¬ Near l (tip i (!a)) →
      l = if a then i+3 else i+4 := by decide
  rw [k,z _ _ _ ((p _ _).mp u) v]
  cases a <;> rfl

/-- If two adjacent vertices both belonged to the intersection, they
would either see a common tip or one of them would see consecutive tips. -/
theorem unique_diagonal (tf : TriangleFree G) (p : Cycle G P)
    (u : Middle G P i e) (v : Middle G P j e) : i = j := by
  by_contra ne
  have split : ∀ a b, a ≠ b →
      Near (tip a false) (tip b false) ∨ Near (tip a true) (tip b true) ∨
        tip a false = tip b true ∨ tip a true = tip b false := by decide
  rcases split i j ne with z|z|z|z
  · exact tf (u.2 false).symm (v.2 false) ((p _ _).mpr z)
  · exact tf (u.2 true).symm (v.2 true) ((p _ _).mpr z)
  · have w := u.2 false
    rw [z] at w
    exact tf u.1 (v.2 true) w
  · have w := u.2 true
    rw [z] at w
    exact tf u.1.symm (v.2 false) w

theorem intersection (tf : TriangleFree G) (p : Cycle G P) (ne : i ≠ j)
    (h : Middle G P j f) (a b : Bool)
    (u : G.Adj f.1 (P (tip i a))) (v : G.Adj f.2 (P (tip i b))) : False := by
  cases a <;> cases b
  · exact tf h.1 v u
  · exact ne (unique_diagonal tf p (e := f) ⟨h.1,fun z => by cases z; exact u; exact v⟩ h)
  · have split : ∀ a b, a ≠ b →
        Near (tip a true) (tip b false) ∨ Near (tip a false) (tip b true) ∨
          tip a true = tip b true ∨ tip a false = tip b false := by decide
    rcases split i j ne with z|z|z|z
    · exact tf u.symm (h.2 false) ((p _ _).mpr z)
    · exact tf v.symm (h.2 true) ((p _ _).mpr z)
    · rw [z] at u
      exact tf h.1 (h.2 true) u
    · rw [z] at v
      exact tf h.1.symm (h.2 false) v
  · exact tf h.1 v u

def ListAt (G : SimpleGraph V) (P : Index → V) (M : Index → Finset (V × V)) :=
  ∀ i, Matching (M i) ∧ old P i ∈ M i ∧ ∀ e ∈ M i, Middle G P i e

variable {M : Index → Finset (V × V)}

theorem same (tf : TriangleFree G) (h : ListAt G P M)
    (he : e ∈ M i) (hf : f ∈ M i) (t : Touch e f) : e = f := by
  obtain ⟨a,b,w⟩ := t
  by_cases b' : a = b
  · subst b
    apply (h i).1 _ he _ hf
    cases a
    · exact Or.inl w
    · exact Or.inr w
  have alt : a = !b := by cases a <;> cases b <;> simp_all
  have hv := ((h i).2.2 e he).2 a
  rw [w] at hv
  have hk := ((h i).2.2 f hf).2 (!b)
  rw [alt] at hv
  exact (tf (other ((h i).2.2 f hf) b) hk hv).elim

theorem sparse (tf : TriangleFree G) (p : Cycle G P) (h : ListAt G P M)
    (hf : f ∈ M j) (he : e ∈ M i) (hg : g ∈ M i) (t : Touch e f) (w : Touch g f) :
    e = g := by
  by_cases ij : i = j
  · subst j
    exact (same tf h he hf t).trans (same tf h hg hf w).symm
  obtain ⟨a,b,k⟩ := t
  obtain ⟨c,d,l⟩ := w
  by_cases bd : b = d
  · subst d
    exact same tf h he hg ⟨a,c,k.trans l.symm⟩
  have u := ((h i).2.2 e he).2 a
  have v := ((h i).2.2 g hg).2 c
  rw [k] at u
  rw [l] at v
  cases b <;> cases d
  · exact (bd rfl).elim
  · exact (intersection tf p ij ((h j).2.2 f hf) a c u v).elim
  · exact (intersection tf p ij ((h j).2.2 f hf) c a v u).elim
  · exact (bd rfl).elim

/-- Each diagonal gets r paths with two new internal vertices per path.
The injection certifies disjointness across all five lists. -/
theorem subdivision (tf : TriangleFree G) (p : Cycle G P) (h : ListAt G P M)
    (r : ℕ) (cost : (r : ℝ) * (∑ i, 1 / ((M i).card : ℝ)) < 1) :
    ∃ F : Index ⊕ ((Index × Fin r) × Bool) → V, Function.Injective F ∧
      (∀ i, F (.inl i) = P i) ∧
      ∀ q : Index × Fin r, G.Adj (P q.1) (F (.inr (q,false))) ∧
        G.Adj (F (.inr (q,false))) (F (.inr (q,true))) ∧
        G.Adj (F (.inr (q,true))) (P (q.1+2)) := by
  classical
  let R (q : Index × Fin r) := M q.1
  have small : (∑ q, 1/((R q).card : ℝ)) < 1 := by
    simpa only [Fintype.sum_prod_type, R, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum] using cost
  obtain ⟨f,ok,sep⟩ := DisjointChoices.select (s := univ) (M := R)
    (fun q => old P q.1) Touch swap (fun q => (h q.1).2.1)
    (fun _ _ _ _ a _ b _ c => sparse tf p h a b c) small
  have hit (q : Index × Fin r) := (h q.1).2.2 _ (ok q (mem_univ q)).1
  let Q (v : (Index × Fin r) × Bool) := point (f v.1) v.2
  have qi : Function.Injective Q := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    change point (f i) a = point (f j) b at e
    have ij : i = j := Classical.byContradiction fun ne =>
      sep i (mem_univ _) j (mem_univ _) ne ⟨a,b,e⟩
    subst j
    cases a <;> cases b
    · rfl
    · exact ((hit i).1.ne e).elim
    · exact ((hit i).1.ne e.symm).elim
    · rfl
  have away (i : Index) (v : (Index × Fin r) × Bool) : P i ≠ Q v := by
    intro e
    have b := side tf p (hit v.1) v.2 e.symm
    exact (ok _ (mem_univ _)).2 (same tf h (ok _ (mem_univ _)).1
      (h v.1.1).2.1 ⟨v.2,v.2,b⟩)
  exact ⟨Sum.elim P Q,RemotePentagon.join_injective (RemotePentagon.unique_cycle p)
    qi away,fun _ => rfl,fun q => ⟨((hit q).2 false).symm,(hit q).1,(hit q).2 true⟩⟩

end MasterThesis.PentagonDiagonals
