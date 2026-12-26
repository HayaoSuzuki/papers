module

public import ChapterTwo.ForcedMatch
import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
namespace MasterThesis.MatchingLoads
open Finset CoverMatching ForcedMatch

/-- Adding zero or one to each integral load preserves every strict comparison.
Sum the resulting pairwise inequalities over ordered pairs. -/
theorem covariance {I : Type*} (s : Finset I) (f g : I → ℕ)
    (a : ∀ i, f i ≤ g i) (b : ∀ i, g i ≤ f i + 1) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, g i) ≤ s.card * ∑ i ∈ s, f i * g i := by
  have pair (i j : I) : f i*g j + f j*g i ≤ f i*g i + f j*g j := by
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · have h' := (b i).trans (h.trans_le (a j))
      nlinarith
    · rw [h, Nat.add_comm]
    · have h' := (b j).trans (h.trans_le (a i))
      nlinarith
  have total := sum_le_sum (s := s) fun i _ => sum_le_sum (s := s) fun j _ => pair i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, Nat.cast_id] at total
  simp only [mul_left_comm _ s.card, ← mul_sum] at total
  linarith

variable {V : Type*} [DecidableEq V] {E : Finset (V × V)} {L R : Finset V}

def degree (E : Finset (V × V)) (e : V × V) : ℕ :=
  max (E.filter fun d => d.1 = e.1).card (E.filter fun d => d.2 = e.2).card

def total (E : Finset (V × V)) := ∑ e ∈ E, degree E e

def assign (L : Finset V) (e : V × V) : V ⊕ V :=
  if e.1 ∈ L then .inl e.1 else .inr e.2

/-- Each edge is assigned to an endpoint in a cover, preferring the left.
A marked right vertex has at least one incident edge assigned elsewhere. -/
theorem credit (h : Covers E L R) (Y : Finset V) (sub : Y ⊆ R)
    (mark : ∀ y ∈ Y, ∃ x ∈ L, (x,y) ∈ E) :
    E.card * (E.card + Y.card) ≤ (L.card + R.card) * total E := by
  let S := L.disjSum R
  let T := Y.image (Sum.inr : V → V ⊕ V)
  let F (i) := E.filter fun e => assign L e = i
  let f (i) := (F i).card
  let g (i) := f i + if i ∈ T then 1 else 0
  have maps (e) (he : e ∈ E) : assign L e ∈ S := by
    unfold assign
    split
    · exact inl_mem_disjSum.mpr (by assumption)
    · exact inr_mem_disjSum.mpr ((h _ he).resolve_left (by assumption))
  have sf : ∑ i ∈ S, f i = E.card := by
    unfold f F
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr maps]
  have ts : T ⊆ S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact inr_mem_disjSum.mpr (sub hy)
  have sg : ∑ i ∈ S, g i = E.card + Y.card := by
    have eq : S.filter (· ∈ T) = T := by
      ext i
      simp only [mem_filter]
      exact ⟨And.right, fun m => ⟨ts m,m⟩⟩
    unfold g
    rw [sum_add_distrib,sf,← card_filter,eq,card_image_of_injective _ Sum.inr_injective]
  have deg (i) (e) (he : e ∈ F i) : g i ≤ degree E e := by
    cases i with
    | inl x =>
      have p (d) (hd : d ∈ F (.inl x)) : d.1 = x := by
        have a := (mem_filter.mp hd).2
        unfold assign at a
        split at a
        · exact Sum.inl.inj a
        contradiction
      have no : Sum.inl x ∉ T := by simp [T]
      unfold g
      simp only [no, ↓reduceIte, Nat.add_zero]
      refine le_trans (card_le_card ?_) (le_max_left ..)
      intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (p d hd).trans (p e he).symm⟩
    | inr y =>
      have p (d) (hd : d ∈ F (.inr y)) : d.2 = y := by
        have a := (mem_filter.mp hd).2
        unfold assign at a
        split at a
        · contradiction
        exact Sum.inr.inj a
      have inc : F (.inr y) ⊆ E.filter (fun d => d.2 = e.2) :=
        fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (p d hd).trans (p e he).symm⟩
      refine le_trans ?_ (le_max_right ..)
      unfold g
      split
      next m =>
        obtain ⟨x,hx,xy⟩ := mark y (by simpa [T] using m)
        apply card_lt_card
        refine ⟨inc,fun rev => ?_⟩
        have a := rev (show (x,y) ∈ E.filter (fun d => d.2 = e.2) from
          mem_filter.mpr ⟨xy,(p e he).symm⟩)
        have bad := (mem_filter.mp a).2
        simp [assign,hx] at bad
      next => exact card_le_card inc
  have bound : ∑ i ∈ S, f i*g i ≤ total E := by
    unfold total
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_le_sum
    intro i _
    calc
      _ = ∑ _e ∈ F i, g i := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := sum_le_sum (deg i)
  have w := covariance S f g (fun _ => Nat.le_add_right ..)
    (fun i => by unfold g; split <;> omega)
  rw [sf, sg, card_disjSum] at w
  exact w.trans (Nat.mul_le_mul_left _ bound)

variable [Fintype V]

theorem one_star (h : Least E L R) (x : V) (D : Finset (V × V))
    (sub : D ⊆ E) (dbl : ∀ e ∈ D, Double E e) :
    E.card * (E.card + (D.filter fun e => e.1 = x).card) ≤
      (L.card + R.card) * total E := by
  let U := D.filter (fun e => e.1 = x)
  rcases U.eq_empty_or_nonempty with o|⟨⟨w,y⟩,m⟩
  · have b := credit h.1 ∅ (empty_subset _) (by simp)
    change E.card * (E.card + U.card) ≤ _
    rw [o]
    exact b
  have eq (e) (a : e ∈ U) : e.1 = x := (mem_filter.mp a).2
  have wx : w = x := eq _ m
  subst w
  obtain ⟨A,B,g,l,r⟩ := star (dbl (x,y) (mem_filter.mp m).1)
  have inj : Set.InjOn Prod.snd (U : Set (V × V)) :=
    fun e he f hf k => Prod.ext ((eq e he).trans (eq f hf).symm) k
  have b : U.image Prod.snd ⊆ B := by
    intro z hz
    obtain ⟨⟨i,j⟩,u,rfl⟩ := mem_image.mp hz
    have ix : i = x := eq _ u
    subst i
    exact r _ (dbl _ (mem_filter.mp u).1)
  have a : ∀ z ∈ U.image Prod.snd, ∃ i ∈ A, (i,z) ∈ E := by
    intro z hz
    obtain ⟨⟨i,j⟩,u,rfl⟩ := mem_image.mp hz
    have ix : i = x := eq _ u
    subst i
    exact ⟨x,l,sub (mem_filter.mp u).1⟩
  have c := credit g.1 _ b a
  rw [card_image_of_injOn inj] at c
  exact c.trans (Nat.mul_le_mul_right _ (g.2 _ _ h.1))

/-- All double edges together consume at most k-1 copies of
the difference between k times the degree sum and the squared edge count. -/
theorem all_stars (h : Least E L R) (D : Finset (V × V))
    (sub : D ⊆ E) (dbl : ∀ e ∈ D, Double E e) (d : D.Nonempty) :
    let k := L.card + R.card
    E.card * ((k-1)*E.card + D.card) ≤ (k-1)*(k*total E) := by
  obtain ⟨e,he⟩ := d
  obtain ⟨X,small,src⟩ := sources (dbl e he) h
  have ok (f) (m : f ∈ D) : f.1 ∈ X := src f (sub m) (dbl _ m)
  have count := sum_le_sum (s := X) fun x _ => one_star h x D sub dbl
  rw [← mul_sum, sum_add_distrib, sum_const, sum_card_fiberwise_eq_card_filter,
    filter_eq_self.mpr ok, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id] at count
  have base := credit h.1 ∅ (empty_subset _) (by simp)
  rw [card_empty, Nat.add_zero] at base
  let k := L.card + R.card
  obtain ⟨j,z⟩ := Nat.exists_eq_add_of_le (show X.card ≤ k-1 by unfold k; omega)
  change E.card * ((k-1)*E.card + D.card) ≤ (k-1)*(k*total E)
  rw [z]
  have extra := Nat.mul_le_mul_left j base
  unfold k
  linarith only [count,extra]

end MasterThesis.MatchingLoads
