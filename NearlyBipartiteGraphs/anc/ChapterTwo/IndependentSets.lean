module

public import ChapterTwo.LocalMaximum
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.IndependentSets

open Finset MasterThesis.OptimalCuts MasterThesis.LocalMaximum
open scoped Classical

variable {V I : Type*} (G : SimpleGraph V) (N : I → Set V)

/-- Add one vertex at each of the specified sets. -/
def extend : SimpleGraph (V ⊕ I) where
  Adj a b := match a,b with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr i => u ∈ N i
    | .inr i, .inl u => u ∈ N i
    | .inr _, .inr _ => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact SimpleGraph.Adj.symm h
    all_goals exact h⟩
  loopless := ⟨by
    rintro (v|i)
    · exact G.irrefl
    · exact id⟩

def Free (F : SimpleGraph V) := ∀ ⦃u v w⦄, F.Adj u v → F.Adj v w → ¬ F.Adj u w

theorem triangle_free (tf : Free G)
    (indep : ∀ i u v, u ∈ N i → v ∈ N i → ¬ G.Adj u v) :
    Free (extend G N) := by
  rintro (u|i) (v|j) (w|k) ab bc ac
  · exact tf ab bc ac
  · exact indep k u v ac bc ab
  · exact indep j u w ab bc ac
  · exact bc
  · exact indep i v w ab ac bc
  · exact ac
  · exact ab
  · exact ab

def mono (c : V → Bool) (u v : V) : ℝ :=
  if G.Adj u v ∧ c u = c v then 1 else 0

theorem sym (c : V → Bool) (u v : V) : mono G c u v = mono G c v u := by
  simp only [mono,G.adj_comm (u := u) (v := v),eq_comm (a := c u) (b := c v)]

variable [Fintype V] [Fintype I] (x : V → ℝ)

def price (c : V → Bool) := cost univ (mono G c) x

def mass (b : Bool) (c : V → Bool) (i : I) :=
  ∑ v, x v * (if v ∈ N i ∧ b = c v then (1:ℝ) else 0)

def slope (c : V → Bool) : V ⊕ I → ℝ :=
  Sum.elim (exposure univ (mono G c) x)
    (fun i => min (mass N x false c i) (mass N x true c i))

def lift (x : V → ℝ) : V ⊕ I → ℝ := Sum.elim x (fun _ => 0)

theorem split (f : V ⊕ I → ℝ) :
    ∑ a, f a = (∑ v, f (.inl v)) + ∑ i, f (.inr i) :=
  sum_disjSum univ univ f

theorem old (c : V ⊕ I → Bool) (v : V) :
    exposure univ (mono (extend G N) c) (lift x) (.inl v) =
    exposure univ (mono G (c ∘ Sum.inl)) x v := by
  unfold exposure
  rw [split]
  simp [lift]
  rfl

theorem added (c : V ⊕ I → Bool) (i : I) :
    exposure univ (mono (extend G N) c) (lift x) (.inr i) =
    mass N x (c (.inr i)) (c ∘ Sum.inl) i := by
  unfold exposure
  rw [split]
  simp [lift]
  rfl

theorem initial (c : V ⊕ I → Bool) :
    price (extend G N) (lift x) c = price G x (c ∘ Sum.inl) := by
  unfold price cost
  rw [split]
  simp only [old]
  simp [lift]

theorem nonneg (hx : ∀ v, 0 ≤ x v) (c : V → Bool) : 0 ≤ price G x c := by
  unfold price cost
  refine div_nonneg (sum_nonneg fun v _ => mul_nonneg (hx v) ?_) (by positivity)
  exact sum_nonneg fun w _ => mul_nonneg (hx w) (by unfold mono; split <;> simp)

theorem dominates (c : V ⊕ I → Bool) (a : V ⊕ I) :
    slope G N x (c ∘ Sum.inl) a ≤
    exposure univ (mono (extend G N) c) (lift x) a := by
  cases a with
  | inl v => rw [old]; exact le_rfl
  | inr i =>
    rw [added]
    cases c (Sum.inr i)
    · exact min_le_left _ _
    · exact min_le_right _ _

def perturb (μ : V ⊕ I → ℝ) (s : ℝ) (a : V ⊕ I) := lift x a + s*μ a

theorem size (μ : V ⊕ I → ℝ) (s : ℝ) (hx : ∑ v, x v = 1) (hm : ∑ a, μ a = 1) :
    ∑ a, perturb x μ s a = 1 + s := by
  have h : ∑ a : V ⊕ I, lift x a = 1 := by rw [split]; simp [lift,hx]
  simp only [perturb,sum_add_distrib, ← mul_sum,h,hm,mul_one]

/-- Exact lower bound before normalizing the new weights. -/
theorem expansion (μ : V ⊕ I → ℝ) (hm : ∀ a, 0 ≤ μ a)
    (s : ℝ) (hs : 0 ≤ s) (c : V ⊕ I → Bool) :
    price G x (c ∘ Sum.inl) + s * (∑ a, μ a * slope G N x (c ∘ Sum.inl) a) ≤
    price (extend G N) (perturb x μ s) c := by
  have comp := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun a _ => mul_le_mul_of_nonneg_left (dominates G N x c a) (hm a))) hs
  have shift := cost_shift univ (mono (extend G N) c) (lift x) μ s
    (fun a _ b _ => sym (extend G N) c a b)
  have base := initial G N x c
  have quad := mul_nonneg (sq_nonneg s) (nonneg (extend G N) μ hm c)
  unfold price at *
  unfold perturb
  linarith only [comp,shift,base,quad]

def optimal (B : ℝ) := univ.filter (fun c => price G x c = B)

/-- Extension by the whole family at once is enough. The hypothesis is
the local bound restricted to these graphs, multiplied by (1+s)^2. -/
theorem stationary_extensions [Nonempty V] (B : ℝ) (hx : ∀ v, 0 < x v)
    (total : ∑ v, x v = 1) (lower : ∀ c, B ≤ price G x c)
    (bound : ∀ μ : V ⊕ I → ℝ, (∀ a, 0 ≤ μ a) → (∑ a, μ a) = 1 →
      Small (fun s => ∃ c, price (extend G N) (perturb x μ s) c ≤ (1+s)^2*B)) :
    ∃ p : (V → Bool) → ℝ,
      (∀ c ∈ optimal G x B, 0 ≤ p c) ∧ (∑ c ∈ optimal G x B, p c) = 1 ∧
      (∀ v, (∑ c ∈ optimal G x B, p c * exposure univ (mono G c) x v) = 2*B) ∧
      ∀ i, (∑ c ∈ optimal G x B, p c *
        min (mass N x false c i) (mass N x true c i)) ≤ 2*B := by
  have test (μ : V ⊕ I → ℝ) (hm : ∀ a ∈ univ, 0 ≤ μ a) (sm : ∑ a, μ a = 1) :
      Small (fun s => ∃ c ∈ univ, price G x c +
        s * (∑ a, μ a * slope G N x c a) ≤ (1+s)^2*B) := by
    have pos := fun a => hm a (mem_univ _)
    obtain ⟨d,hd,k⟩ := bound μ pos sm
    refine ⟨d,hd,fun s hs lt => ?_⟩
    obtain ⟨c,le⟩ := k s hs lt
    exact ⟨c ∘ Sum.inl,mem_univ _,(expansion G N x μ pos s hs.le c).trans le⟩
  obtain ⟨p,hp,sp,col⟩ := simultaneous univ univ (optimal G x B) univ_nonempty
    (price G x) (slope G N x) B (fun c _ => lower c)
    (fun c => mem_filter) test
  refine ⟨p,hp,sp,?_,fun i => col (.inr i) (mem_univ _)⟩
  have row (c) (hc : c ∈ optimal G x B) :
      (∑ i, x i * exposure univ (mono G c) x i) = 2*B := by
    have eq := (mem_filter.mp hc).2
    unfold price cost at eq
    linarith
  exact fun v => old_coordinates univ (optimal G x B) x p
    (fun c => exposure univ (mono G c) x) B (fun i _ => hx i) total sp row
    (fun i _ => col (.inl i) (mem_univ _)) v (mem_univ v)

/-- An upper bound on triangle-free graphs of the enlarged order
implies a common cut distribution even away from a local maximum. -/
theorem at_fixed_mass [Nonempty V] (β s : ℝ) (hs : 0 ≤ s)
    (tf : Free G) (indep : ∀ i u v, u ∈ N i → v ∈ N i → ¬ G.Adj u v)
    (hx : ∀ v, 0 ≤ x v) (total : ∑ v, x v = 1)
    (bound : ∀ (H : SimpleGraph (V ⊕ I)) (y : V ⊕ I → ℝ),
      Free H → (∀ a, 0 ≤ y a) → ∃ c, price H y c ≤ (∑ a, y a)^2*β) :
    ∃ p : (V → Bool) → ℝ, (∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1 ∧
      ∀ a, (∑ c, p c * price G x c) + s*(∑ c, p c * slope G N x c a) ≤ (1+s)^2*β := by
  have test (μ : V ⊕ I → ℝ) (hm : ∀ a ∈ univ, 0 ≤ μ a) (sm : ∑ a, μ a = 1) :
      ∃ c ∈ univ, price G x c + s * (∑ a, μ a * slope G N x c a) ≤ (1+s)^2*β := by
    have pos := fun a => hm a (mem_univ _)
    have pos' (a) : 0 ≤ perturb x μ s a := by
      refine add_nonneg ?_ (mul_nonneg hs (pos a))
      cases a with
      | inl v => exact hx v
      | inr i => exact le_rfl
    obtain ⟨c,le⟩ := bound (extend G N) _ (triangle_free G N tf indep) pos'
    rw [size x μ s total sm] at le
    exact ⟨c ∘ Sum.inl,mem_univ _,(expansion G N x μ pos s hs c).trans le⟩
  simpa only [mem_univ,forall_const] using uniform_bound univ univ univ_nonempty
    (price G x) (slope G N x) s ((1+s)^2*β) test

end MasterThesis.IndependentSets
