module

public import ChapterTwo.DiagonalBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.DiagonalCount
open Finset PentagonGrid PentagonProfiles PentagonDiagonals CoverMatching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {P : Index → V}

def tips (P : Index → V) (i : Index) := (P i, P (i+2))

def commonEnds (G : SimpleGraph V) (u : V × V) :=
  univ.filter (fun x => G.Adj x u.1 ∧ G.Adj x u.2)

def middles (G : SimpleGraph V) (u : V × V) :=
  univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧ G.Adj e.1 u.1 ∧ G.Adj e.2 u.2 ∧
    ¬G.Adj e.1 u.2 ∧ ¬G.Adj e.2 u.1)

def risk (G : SimpleGraph V) (u : V × V) : ℝ :=
  (MatchingLoads.total (middles G u) : ℝ) / (middles G u).card

def budget (G : SimpleGraph V) : ℝ :=
  ∑ u, (commonEnds G u).card * risk G u

abbrev Lists (V : Type*) := V × V → V × V → Finset (V × V)

def valid (G : SimpleGraph V) (L : Lists V) (u : V × V) :=
  (∀ e ∈ middles G u, L u e ⊆ middles G u ∧ Matching (L u e) ∧ e ∈ L u e) ∧
  (∑ e ∈ middles G u, 1/((L u e).card : ℝ)) ≤ risk G u

theorem lists_exist (G : SimpleGraph V) : ∃ L : Lists V, ∀ u, valid G L u := by
  have one (u : V × V) : ∃ M : V × V → Finset (V × V),
      (∀ e ∈ middles G u, M e ⊆ middles G u ∧ Matching (M e) ∧ e ∈ M e) ∧
      (∑ e ∈ middles G u, 1/((M e).card : ℝ)) ≤ risk G u := by
    rcases (middles G u).eq_empty_or_nonempty with z|ne
    · exact ⟨fun _ => ∅, by simp [z,risk]⟩
    obtain ⟨M,hm,b⟩ := MatchingReciprocals.matching_bound _ ne
    have p : (0 : ℝ) < (middles G u).card := by exact_mod_cast card_pos.mpr ne
    exact ⟨M,hm,(le_div_iff₀ p).mpr (by rw [mul_comm]; exact b)⟩
  choose L h using one
  exact ⟨L,h⟩

omit [DecidableEq V] in
theorem middle_iff (tf : TriangleFree G) (i : Index) (e : V × V) :
    e ∈ middles G (tips P i) ↔ Middle G P i e := by
  constructor
  · intro m
    obtain ⟨a,b,c,_⟩ := (mem_filter.mp m).2
    exact ⟨a,fun j => by cases j; exact b; exact c⟩
  intro h
  exact mem_filter.mpr ⟨mem_univ _,h.1,h.2 false,h.2 true,
    tf h.1 (h.2 true),tf h.1.symm (h.2 false)⟩

def cost (L : Lists V) (i : Index) (P : Index → V) : ℝ :=
  1/((L (tips P i) (old P i)).card : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem recover {i : Index} {Q : Index → V} (a : tips P i = tips Q i)
    (b : (P (i+1),old P i) = (Q (i+1),old Q i)) : P = Q := by
  have two := Prod.mk.inj a
  have three := Prod.mk.inj b
  have last := Prod.mk.inj three.2
  have all : ∀ j k : Index, k = j ∨ k = j+1 ∨ k = j+2 ∨ k = j+3 ∨ k = j+4 := by decide
  funext k
  rcases all i k with rfl|rfl|rfl|rfl|rfl
  · exact two.1
  · exact three.1
  · exact two.2
  · exact last.2
  · exact last.1

/-- At one diagonal position, group the ordered pentagons by their tips. -/
theorem fixed (tf : TriangleFree G) (S : Finset (Index → V))
    (p : ∀ P ∈ S, Cycle G P) (L : Lists V) (h : ∀ u, valid G L u) (i : Index) :
    ∑ P ∈ S, cost L i P ≤ budget G := by
  unfold budget
  rw [← sum_fiberwise S (fun P => tips P i)]
  apply sum_le_sum
  intro u _
  let A := S.filter fun P => tips P i = u
  let Z := commonEnds G u ×ˢ middles G u
  let f (P : Index → V) := (P (i+1),old P i)
  have inj : Set.InjOn f (A : Set (Index → V)) := by
    intro P hp Q hq eq
    exact recover ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have maps : A.image f ⊆ Z := by
    intro z hz
    obtain ⟨P,m,rfl⟩ := mem_image.mp hz
    obtain ⟨b,y⟩ := mem_filter.mp m
    subst u
    have a : ∀ j : Index, Near (j+1) j ∧ Near (j+1) (j+2) := by decide
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(p _ b _ _).mpr (a i).1,
      (p _ b _ _).mpr (a i).2⟩,(middle_iff tf i _).mpr (original (p _ b) i)⟩
  let g (z : V × V × V) := 1/((L u z.2).card : ℝ)
  calc
    _ ≤ ∑ z ∈ Z, g z := by
      refine sum_le_sum_of_injOn f inj maps ?_ (by intros; unfold g; positivity)
      intro P hp
      unfold cost
      rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      unfold Z g
      simp only [sum_product,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h u).2 (Nat.cast_nonneg _)

def ExtendsTo (G : SimpleGraph V) (r : ℕ) (P : Index → V) : Prop :=
  ∃ F : Index ⊕ ((Index × Fin r) × Bool) → V, Function.Injective F ∧
    (∀ i, F (.inl i) = P i) ∧
    ∀ q : Index × Fin r, G.Adj (P q.1) (F (.inr (q,false))) ∧
      G.Adj (F (.inr (q,false))) (F (.inr (q,true))) ∧
      G.Adj (F (.inr (q,true))) (P (q.1+2))

theorem extension (tf : TriangleFree G) (p : Cycle G P) (L : Lists V)
    (h : ∀ u, valid G L u) (r : ℕ) (good : (r : ℝ) * (∑ i, cost L i P) < 1) :
    ExtendsTo G r P := by
  let A (i : Index) := L (tips P i) (old P i)
  have ha : ListAt G P A := by
    intro i
    have e := (middle_iff tf i _).mpr (original p i)
    obtain ⟨a,b,c⟩ := (h _).1 _ e
    exact ⟨b,c,fun f m => (middle_iff tf i f).mp (a m)⟩
  exact subdivision tf p ha r good

/-- This holds for any finite selection of ordered pentagons. The budget
uses common-neighbor counts and the actual degrees in the middle graphs. -/
theorem count (tf : TriangleFree G) (S : Finset (Index → V)) (p : ∀ P ∈ S, Cycle G P)
    (r : ℕ) :
    (S.card : ℝ) - 5*r*budget G ≤ (S.filter (ExtendsTo G r)).card := by
  obtain ⟨L,h⟩ := lists_exist G
  have one (P) (m : P ∈ S) :
      (1 : ℝ) ≤ (if ExtendsTo G r P then 1 else 0) + r * ∑ i, cost L i P := by
    split
    · have pos : 0 ≤ (r : ℝ) * ∑ i, cost L i P := by
        apply mul_nonneg (Nat.cast_nonneg _)
        exact sum_nonneg fun i _ => by unfold cost; positivity
      exact le_add_of_nonneg_right pos
    next no =>
      rw [zero_add]
      exact le_of_not_gt fun good => no (extension tf (p P m) L h r good)
  have a := sum_le_sum one
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_boole,← mul_sum,sum_comm] at a
  have b := sum_le_sum (s := univ) fun i _ => fixed tf S p L h i
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at b
  norm_num at b
  linarith only [a, mul_le_mul_of_nonneg_left b (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

def ordered (G : SimpleGraph V) : Finset (Index → V) := univ.filter (Cycle G)

theorem many (tf : TriangleFree G) {n U : ℝ} (pos : 0 < n)
    (upper : budget G / n^4 ≤ U)
    (score : 1/(4*10^6) < ((ordered G).card : ℝ) / n^5 - 5*U/59)
    (r : ℕ) (enough : 59*(r : ℝ) ≤ n) :
    n^5/(4*10^7) < (((ordered G).filter (ExtendsTo G r)).card : ℝ)/10 := by
  have z : 0 ≤ budget G := by
    unfold budget risk
    exact sum_nonneg fun _ _ => by positivity
  refine DiagonalBounds.extendible score upper (by positivity) pos enough ?_
  rw [mul_div_cancel₀ _ (by positivity : n^5 ≠ 0),mul_assoc (5*(r : ℝ)),
    mul_div_cancel₀ _ (by positivity : n^4 ≠ 0),mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0)]
  exact count tf _ (fun _ m => (mem_filter.mp m).2) r

end MasterThesis.DiagonalCount
