module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace MasterThesis.FirstHit
open Finset
variable {V E R : Type*}

def Signs (c : V → ℝ) : Prop := ∀ i, c i = 1 ∨ c i = -1

def reward (l r : E → V) (w : E → ℝ) (I : Finset E) (c : V → ℝ) : ℝ :=
  ∑ e ∈ I, -w e * c (l e) * c (r e)

def join (a : V → Bool) (f g : V → ℝ) (t : ℝ) (i : V) :=
  if a i then f i else t * g i

theorem signs_join {a : V → Bool} {f g : V → ℝ} {t : ℝ}
    (hf : Signs f) (hg : Signs g) (ht : t = 1 ∨ t = -1) :
    Signs (join a f g t) := by
  intro i
  by_cases h : a i
  · simpa [join, h] using hf i
  rcases ht with ht | ht <;> rcases hg i with hi | hi <;> simp [join, h, ht, hi]

variable (l r : E → V) (w : E → ℝ)

def covered (a : V → Bool) (e : E) := a (l e) || a (r e)
def both (a : V → Bool) (e : E) := a (l e) && a (r e)

/-- Orient two already colored parts, paying exactly half the boundary
on average. The reward uses opposite signs on an edge as the positive case. -/
theorem extend (I : Finset E) (a : V → Bool) {f g : V → ℝ}
    (hf : Signs f) (hg : Signs g) :
    ∃ c, Signs c ∧
      reward l r w (I.filter (fun e => both l r a e)) f +
      reward l r w (I.filter (fun e => !covered l r a e)) g ≤ reward l r w I c := by
  have h : reward l r w I (join a f g 1) + reward l r w I (join a f g (-1)) =
      2 * (reward l r w (I.filter (fun e => both l r a e)) f +
      reward l r w (I.filter (fun e => !covered l r a e)) g) := by
    simp only [reward, sum_filter, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    cases x : a (l e) <;> cases y : a (r e) <;>
      simp [join, both, covered, x, y] <;> ring
  rcases le_total (reward l r w I (join a f g (-1))) (reward l r w I (join a f g 1))
    with h' | h'
  · exact ⟨_, signs_join hf hg (.inl rfl), by linarith only [h, h']⟩
  · exact ⟨_, signs_join hf hg (.inr rfl), by linarith only [h, h']⟩

variable (a : R → V → Bool) (J : Finset R) (p : R → ℝ)

def hitMass (e : E) := ∑ j ∈ J, if covered l r (a j) e then p j else 0
def pairMass (e : E) := ∑ j ∈ J, if both l r (a j) e then p j else 0

def chance (e : E) := pairMass l r a J p e / hitMass l r a J p e

/-- The first touching draw has both endpoints with probability 'chance'. -/
theorem balance (e : E) (he : 0 < hitMass l r a J p e) :
    (∑ j ∈ J, p j * ((if both l r (a j) e then w e else 0) -
       (if covered l r (a j) e then w e * chance l r a J p e else 0))) = 0 := by
  have h : (∑ j ∈ J, p j * (if both l r (a j) e then w e else 0)) =
      pairMass l r a J p e * w e := by
    simp only [pairMass, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  have k : (∑ j ∈ J, p j * (if covered l r (a j) e then w e *
      chance l r a J p e else 0)) = hitMass l r a J p e * (w e * chance l r a J p e) := by
    simp only [hitMass, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [mul_sub, sum_sub_distrib, h, k]
  unfold chance
  rw [mul_left_comm (hitMass l r a J p e), mul_div_cancel₀ _ he.ne', mul_comm, sub_self]

def gain (I : Finset E) (j : R) :=
  ∑ e ∈ I, ((if both l r (a j) e then w e else 0) -
    (if covered l r (a j) e then w e * chance l r a J p e else 0))

theorem select (I : Finset E) (ne : I.Nonempty) (hp : ∀ j ∈ J, 0 < p j)
    (he : ∀ e ∈ I, 0 < hitMass l r a J p e) :
    ∃ j ∈ J, (∃ e ∈ I, covered l r (a j) e) ∧ 0 ≤ gain l r w a J p I j := by
  have mean : (∑ j ∈ J, p j * gain l r w a J p I j) = 0 := by
    simp only [gain, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun e h => balance l r w a J p e (he e h)
  obtain ⟨e, h⟩ := ne
  have ex : ∃ j ∈ J, covered l r (a j) e := by
    by_contra! h'
    have q := he e h
    have z : hitMass l r a J p e = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (h' j hj)
    exact (ne_of_gt q) z
  obtain ⟨j, hj, hj'⟩ := ex
  by_contra! bad
  have strict : (∑ j ∈ J, p j * gain l r w a J p I j) < 0 := by
    refine sum_neg' ?_ ⟨j, hj, mul_neg_of_pos_of_neg (hp j hj)
      (bad j hj ⟨e, h, hj'⟩)⟩
    intro k hk
    by_cases touched : ∃ e ∈ I, covered l r (a k) e
    · exact (mul_neg_of_pos_of_neg (hp k hk) (bad k hk touched)).le
    push Not at touched
    have z : gain l r w a J p I k = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have h₁ := touched i hi
      have h₂ : ¬both l r (a k) i := by
        simp [both, covered] at h₁ ⊢
        simp [h₁]
      simp [h₁, h₂]
    simp [z]
  exact strict.ne mean

theorem gain_step (I : Finset E) (j : R) (f : V → ℝ)
    (split : ∀ e ∈ I, both l r (a j) e → f (l e) * f (r e) = -1) :
    (∑ e ∈ I, w e * chance l r a J p e) + gain l r w a J p I j =
      reward l r w (I.filter (fun e => both l r (a j) e)) f +
      ∑ e ∈ I.filter (fun e => !covered l r (a j) e), w e * chance l r a J p e := by
  simp only [gain, reward, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  by_cases b : both l r (a j) e
  · have u : covered l r (a j) e := by
      simp [both, covered] at b ⊢
      exact .inl b.1
    simp [b, u, mul_assoc, split e he b]
  · cases h : covered l r (a j) e <;> simp [b]

/-- A finite construction. Each chosen draw touches an unresolved edge.
The remaining edges are colored by induction, with one common choice of sign. -/
theorem first_hit (I : Finset E) (hp : ∀ j ∈ J, 0 < p j)
    (he : ∀ e ∈ I, 0 < hitMass l r a J p e)
    (colors : R → V → ℝ) (hc : ∀ j ∈ J, Signs (colors j))
    (split : ∀ j ∈ J, ∀ e ∈ I, both l r (a j) e → colors j (l e) * colors j (r e) = -1) :
    ∃ c, Signs c ∧ ∑ e ∈ I, w e * chance l r a J p e ≤ reward l r w I c := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases h : I.Nonempty
    · obtain ⟨j, hj, ⟨e, h₁, h₂⟩, improve⟩ := select l r w a J p I h hp he
      let K := I.filter (fun i => !covered l r (a j) i)
      have sub : K ⊆ I := filter_subset _ _
      have lt : K ⊂ I := ⟨sub, fun sup => by simpa [K, h₂] using sup h₁⟩
      obtain ⟨g, hg, val⟩ := ih K lt (fun i hi => he i (sub hi))
        (fun k hk i hi => split k hk i (sub hi))
      obtain ⟨c, hsign, bound⟩ := extend l r w I (a j) (hc j hj) hg
      refine ⟨c, hsign, le_trans ?_ bound⟩
      apply le_trans (le_add_of_nonneg_right improve)
      rw [gain_step l r w a J p I j _ (split j hj)]
      exact add_le_add le_rfl val
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => 1, fun _ => .inl rfl, by simp [reward]⟩

end MasterThesis.FirstHit
