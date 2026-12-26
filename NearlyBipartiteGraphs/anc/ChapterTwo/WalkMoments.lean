module

public import ChapterTwo.WalkSelection
public import ChapterTwo.DiagonalCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.WalkMoments
open Finset DiagonalCount
open scoped Classical

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]

def avg (x : I → ℝ) : ℝ := (∑ i, x i) / Fintype.card I

theorem avg_const [Nonempty I] (a : ℝ) : avg (fun _ : I => a) = a := by
  have h : 0 < (Fintype.card I : ℝ) := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem avg_sub (x y : I → ℝ) :
    avg (fun i => x i - y i) = avg x - avg y := by
  simp only [avg, sum_sub_distrib, sub_div]

/-- Independent repetitions, conditional on the ends and the mark. -/
theorem independent (x : I → ℝ) (y : J → ℝ) :
    avg (fun p : I × J => x p.1 * y p.2) = avg x * avg y := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← mul_sum, ← sum_mul, div_mul_div_comm]

theorem trials [Nonempty I] (x : I → ℝ) :
    avg (fun p : I × I => (1 - x p.1) * (1 - x p.2)) = (1 - avg x)^2 := by
  rw [independent (fun i => 1 - x i) (fun i => 1 - x i),
    avg_sub (fun _ => 1) x, avg_const, pow_two]

/-- Variance with respect to the shared draw. -/
theorem variance [Nonempty I] (x : I → ℝ) :
    avg (fun i => (1 - x i)^2) =
      (1 - avg x)^2 + avg (fun i => (x i - avg x)^2) := by
  have id : ∀ i, (1 - x i)^2 - (x i - avg x)^2 =
      1 - (avg x)^2 - (2 * (1-avg x)) * x i := fun i => by ring
  rw [← sub_eq_iff_eq_add, ← avg_sub]
  simp_rw [id]
  rw [avg_sub (fun _ => 1-(avg x)^2) (fun i => (2*(1-avg x))*x i), avg_const]
  unfold avg
  rw [← mul_sum]
  ring

theorem variance_bound [Nonempty I] (x : I → ℝ) :
    (1 - avg x)^2 ≤ avg (fun i => (1-x i)^2) := by
  rw [variance]
  exact le_add_of_nonneg_right (div_nonneg
    (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

def side (G : SimpleGraph V) (u v : V) : Finset V :=
  univ.filter fun i => G.Adj i u ∧ ¬ G.Adj i v

def width (G : SimpleGraph V) (u v : V) : ℝ :=
  ((side G u v).card + (side G v u).card : ℝ) / Fintype.card V

def pathRate (G : SimpleGraph V) (u v : V) : ℝ :=
  ((middles G (u,v)).card : ℝ) / (Fintype.card V : ℝ)^2

/-- Every middle edge hits a forbidden vertex. Count the two possibilities
separately. -/
theorem caught (G : SimpleGraph V) (u v : V) (Z : Finset V)
    (hit : ∀ e ∈ middles G (u,v), e.1 ∈ Z ∨ e.2 ∈ Z) :
    (middles G (u,v)).card ≤ Z.card * ((side G u v).card + (side G v u).card) := by
  have sub : middles G (u,v) ⊆ (Z ×ˢ side G v u) ∪ (side G u v ×ˢ Z) := by
    intro e he
    obtain ⟨_, _, l, r, l', r'⟩ := mem_filter.mp he
    rcases hit e he with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨h,mem_filter.mpr ⟨mem_univ _, r,r'⟩⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,l,l'⟩,h⟩)
  have t := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product,card_product, Nat.mul_comm _ Z.card, ← Nat.mul_add, Nat.add_comm] at t
  exact t

theorem width_range [Nonempty V] (G : SimpleGraph V) (u v : V) :
    0 ≤ width G u v ∧ width G u v ≤ 1 := by
  have d : Disjoint (side G u v) (side G v u) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.1
  have k := card_le_univ (side G u v ∪ side G v u)
  rw [card_union_of_disjoint d] at k
  unfold width
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast k

theorem blocked [Nonempty V] (G : SimpleGraph V) (u v : V) (Z : Finset V)
    (hit : ∀ e ∈ middles G (u,v), e.1 ∈ Z ∨ e.2 ∈ Z) :
    pathRate G u v ≤ (Z.card : ℝ) / Fintype.card V * width G u v := by
  unfold pathRate width
  rw [div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (by exact_mod_cast caught G u v Z hit) (sq_nonneg _)

/-- For the averaged trial only the upper bound is needed. -/
def Controlled (G : SimpleGraph V) (x : V → V → I → ℝ) (K : ℝ) : Prop :=
  ∀ u v, ¬ G.Adj u v → ∃ l : ℝ, 0 ≤ l ∧ width G u v * l ≤ K ∧
    avg (x u v) ≤ pathRate G u v * l

def loss (G : SimpleGraph V) (x : V → V → I → ℝ) (u v : V) : ℝ :=
  if G.Adj u v then 0 else min 1 (avg fun i => (1 - x u v i)^2)

omit [Fintype V] in
theorem loss_nn (G : SimpleGraph V) (x : V → V → I → ℝ) (u v : V) :
    0 ≤ loss G x u v := by
  unfold loss
  split
  · exact le_rfl
  exact le_min zero_le_one (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _))

omit [Fintype V] in
theorem loss_symm (G : SimpleGraph V) {x : V → V → I → ℝ}
    (sym : ∀ u v, x u v = x v u) (u v : V) : loss G x u v = loss G x v u := by
  by_cases h : G.Adj u v
  · simp only [loss, ite_eq_left h, ite_eq_left h.symm]
  have nh : ¬ G.Adj v u := fun e => h e.symm
  simp only [loss,ite_eq_right h,ite_eq_right nh,sym u v]

variable [Nonempty V] [Nonempty I] {G : SimpleGraph V} {x : V → V → I → ℝ} {K : ℝ}

/-- If deleting the set Z kills every path, the loss must be large.
The variance term is nonnegative even for signed trials. -/
theorem obstruction (h : Controlled G x K) (u v : V) (ne : ¬ G.Adj u v)
    (Z : Finset V) (hit : ∀ e ∈ middles G (u,v), e.1 ∈ Z ∨ e.2 ∈ Z)
    {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) (small : Z.card * K ≤ r * Fintype.card V) :
    (1-r)^2 ≤ loss G x u v := by
  obtain ⟨l, pos, rate, score⟩ := h u v ne
  have upper : avg (x u v) ≤ r := calc
    _ ≤ (Z.card / (Fintype.card V : ℝ) * width G u v) * l :=
      score.trans (mul_le_mul_of_nonneg_right (blocked G u v Z hit) pos)
    _ ≤ Z.card / (Fintype.card V : ℝ) * K := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left rate (by positivity)
    _ ≤ r := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr small
  rw [loss,ite_eq_right ne]
  have nonneg := sub_nonneg.mpr hi
  exact le_min (by nlinarith only [lo,hi]) ((pow_le_pow_left₀ nonneg
    (sub_le_sub_left upper 1) 2).trans (variance_bound _))

theorem loss_diag (h : Controlled G x K) (v : V) : loss G x v v = 1 := by
  have hit : ∀ e ∈ middles G (v,v), e.1 ∈ (∅ : Finset V) ∨ e.2 ∈ (∅ : Finset V) := by
    intro e he
    obtain ⟨_, _, l, _, n, _⟩ := mem_filter.mp he
    exact (n l).elim
  have t := obstruction h v v (G.loopless.irrefl v) ∅ hit (r := 0) le_rfl
    zero_le_one (by simp)
  rw [sub_zero,one_pow] at t
  apply le_antisymm _ t
  rw [loss,ite_eq_right (G.loopless.irrefl v)]
  exact min_le_left _ _

/-- The untruncated mean square is the quantity verified on nine draws. -/
def raw (G : SimpleGraph V) (x : V → V → I → ℝ) (u v : V) : ℝ :=
  if G.Adj u v then 0 else avg fun i => (1 - x u v i)^2

theorem select_vertices (J : Type*) [Fintype J] [DecidableEq J] [Nontrivial J] {c : ℝ}
    (h : Controlled G x K) (sym : ∀ u v, x u v = x v u)
    (cost : ∑ u, ∑ v, raw G x u v < (Fintype.card V : ℝ)^2 * c)
    (threshold : (Fintype.card J - 1 : ℝ) * c ≤ 1) :
    ∃ f : J → V, Function.Injective f ∧ ∀ j,
      WalkSelection.row (loss G x) f j (f j) < (Fintype.card J - 1 : ℝ) * c := by
  have le (u v) : loss G x u v ≤ raw G x u v := by
    unfold loss raw
    split
    · exact le_rfl
    exact min_le_right _ _
  have t := (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => le i j))).trans_lt cost
  obtain ⟨f,hf⟩ := WalkSelection.select J (loss G x) (loss_symm G sym) (loss_diag h)
    (loss_nn G x) t
  exact ⟨f, WalkSelection.distinct _ (loss_nn G x) (loss_diag h)
    (fun i => (hf i).trans_le threshold), hf⟩

theorem free (h : Controlled G x K) (u v : V) (ne : ¬ G.Adj u v)
    (Z : Finset V) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1)
    (small : Z.card * K ≤ r * Fintype.card V)
    (isLow : loss G x u v < (1-r)^2) :
    ∃ e ∈ middles G (u,v), e.1 ∉ Z ∧ e.2 ∉ Z := by
  by_contra! h'
  apply isLow.not_ge
  apply obstruction h u v ne Z _ lo hi small
  exact fun e he => or_iff_not_imp_left.mpr (h' e he)

theorem linked (h : Controlled G x K) (u v : V) (l : loss G x u v < 1) :
    G.Adj u v ∨ (middles G (u,v)).Nonempty := by
  by_cases a : G.Adj u v
  · exact Or.inl a
  obtain ⟨e,he,_⟩ := free h u v a ∅ (r := 0) le_rfl zero_le_one
    (by simp) (by simpa only [sub_zero,one_pow] using l)
  exact Or.inr ⟨e,he⟩

/-- The score is nonnegative on the whole interval and the product
with the exclusive width has its maximum at both 3/11 and 1. -/
theorem width_polynomial {s : ℝ} (hi : s ≤ 1) :
    0 ≤ 225 * (1-s)^2 - 111 * s * (1-s) + 27 * s^2 ∧
      s * (225 * (1-s)^2 - 111 * s * (1-s) + 27 * s^2) ≤ 27 := by
  constructor
  · linarith only [sq_nonneg (726*s-561)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (3-11*s))]

end MasterThesis.WalkMoments
