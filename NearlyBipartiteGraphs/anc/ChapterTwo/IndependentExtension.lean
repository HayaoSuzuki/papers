module

public import ChapterTwo.IndependentSets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.IndependentExtension

open Finset MasterThesis.OptimalCuts MasterThesis.LocalMaximum MasterThesis.IndependentSets
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]
variable (G : SimpleGraph V) (N : I → Set V) (x : V → ℝ)

/-- We may include an isolated apex in the old graph and put it in every N i. -/
def shadows (μ : I → ℝ) : V ⊕ I → ℝ := Sum.elim (fun _ => 0) μ

theorem no_internal_cost (μ : I → ℝ) (c : V ⊕ I → Bool) :
    price (extend G N) (shadows μ) c = 0 := by
  have zero (i : I) :
      exposure univ (mono (extend G N) c) (shadows μ) (.inr i) = 0 := by
    unfold exposure
    rw [IndependentSets.split]
    simp [shadows,mono,extend]
  unfold price cost
  rw [IndependentSets.split]
  simp only [zero,mul_zero]
  simp [shadows]

/-- No remainder term when all new mass is on the independent side. -/
theorem exact_cost (μ : I → ℝ) (s : ℝ) (c : V ⊕ I → Bool) :
    price (extend G N) (perturb x (shadows μ) s) c =
    price G x (c ∘ Sum.inl) +
    s * ∑ i, μ i * mass N x (c (.inr i)) (c ∘ Sum.inl) i := by
  have cross :
      (∑ a, shadows μ a * exposure univ (mono (extend G N) c) (lift x) a) =
      ∑ i, μ i * mass N x (c (.inr i)) (c ∘ Sum.inl) i := by
    rw [IndependentSets.split]
    simp [added,shadows]
  have init := initial G N x c
  have zero := no_internal_cost G N μ c
  unfold price at *
  unfold perturb
  rw [cost_shift _ _ _ _ _ (fun a _ b _ => sym (extend G N) c a b),
    init,cross,zero,mul_zero,add_zero]

def unitCost (c : V → Bool) (i : I) :=
  min (mass N x false c i) (mass N x true c i)

def cheapest (c : V → Bool) : V ⊕ I → Bool :=
  Sum.elim c (fun i => if mass N x false c i ≤ mass N x true c i then false else true)

theorem best_reply (μ : I → ℝ) (s : ℝ) (c : V → Bool) :
    price (extend G N) (perturb x (shadows μ) s) (cheapest N x c) =
    price G x c + s * ∑ i, μ i * unitCost N x c i := by
  rw [exact_cost]
  have left : cheapest N x c ∘ Sum.inl = c := rfl
  rw [left]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simp only [cheapest,Sum.elim_inr,unitCost]
  split
  · rw [min_eq_left (by assumption)]
  · rw [min_eq_right (le_of_not_ge (by assumption))]

theorem lower_bound (μ : I → ℝ) (hm : ∀ i, 0 ≤ μ i)
    (s : ℝ) (hs : 0 ≤ s) (c : V ⊕ I → Bool) :
    price G x (c ∘ Sum.inl) + s * (∑ i, μ i * unitCost N x (c ∘ Sum.inl) i) ≤
    price (extend G N) (perturb x (shadows μ) s) c := by
  rw [exact_cost]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hm i)) hs)
  cases c (.inr i)
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- An average bound gives a deterministic cut, with no support condition. -/
theorem choose_cut {C : Type*} [Fintype C] (p f : C → ℝ) (B : ℝ)
    (hp : ∀ c, 0 ≤ p c) (sp : ∑ c, p c = 1) (ub : (∑ c, p c * f c) ≤ B) :
    ∃ c, f c ≤ B := by
  by_contra! h
  obtain ⟨c,hc,pos⟩ : ∃ c ∈ univ, 0 < p c := by
    by_contra! bad
    have none := sum_eq_zero (s := univ) (f := p) fun c hc =>
      (bad c hc).antisymm (hp c)
    linarith
  have strict : (∑ d, p d * B) < ∑ d, p d * f d :=
    sum_lt_sum (fun d _ => mul_le_mul_of_nonneg_left (h d).le (hp d))
      ⟨c,hc,mul_lt_mul_of_pos_left (h c) pos⟩
  rw [← sum_mul, sp, one_mul] at strict
  exact strict.not_ge ub

/-- Exact minimax criterion at arbitrary mass s. -/
theorem extension_iff [Nonempty I] (s B : ℝ) (hs : 0 ≤ s) :
    (∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      ∃ c, price (extend G N) (perturb x (shadows μ) s) c ≤ B) ↔
    ∃ p : (V → Bool) → ℝ, (∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1 ∧
      ∀ i, (∑ c, p c * price G x c) + s*(∑ c, p c * unitCost N x c i) ≤ B := by
  constructor
  · intro forward
    have bound (μ : I → ℝ) (hm : ∀ i ∈ univ, 0 ≤ μ i) (sm : ∑ i, μ i = 1) :
        ∃ c ∈ univ, price G x c + s*(∑ i, μ i * unitCost N x c i) ≤ B := by
      have nonneg := fun i => hm i (mem_univ _)
      obtain ⟨c,hc⟩ := forward μ nonneg sm
      exact ⟨c ∘ Sum.inl,mem_univ _, (lower_bound G N x μ nonneg s hs c).trans hc⟩
    simpa only [mem_univ,forall_const] using uniform_bound univ univ univ_nonempty
      (price G x) (unitCost N x) s B bound
  rintro ⟨p,hp,sp,ub⟩ μ hm sm
  have avg := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (ub i) (hm i)
  have cross :
      (∑ c, p c * (∑ i, μ i * unitCost N x c i)) =
        ∑ i, μ i * (∑ c, p c * unitCost N x c i) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  suffices h : (∑ c, p c * price (extend G N) (perturb x (shadows μ) s)
      (cheapest N x c)) ≤ B by
    obtain ⟨c,hc⟩ := choose_cut p _ B hp sp h
    exact ⟨cheapest N x c,hc⟩
  simp only [best_reply,mul_add,mul_left_comm _ s,sum_add_distrib,← mul_sum,cross]
  simpa only [mul_add,mul_left_comm _ s,sum_add_distrib,← sum_mul,← mul_sum,sm,one_mul]
    using avg

end MasterThesis.IndependentExtension
