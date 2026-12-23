module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.WalkCover
open Finset Real

/-- Weighted Cauchy bound on the supported positions in a walk.
The hypothesis on the quadratic sum follows by counting the marks at each vertex. -/
theorem degree_cover {ι : Type*} (I : Finset ι) (y d : ι → ℝ)
    (pos : ∀ i ∈ I, 0 < d i)
    (mass : ∑ i ∈ I, d i * (y i)^2 ≤ 2) :
    (∑ i ∈ I, y i)^2 ≤ 2 * ∑ i ∈ I, 1 / d i := by
  let Y := ∑ i ∈ I, y i
  have one (i) (hi : i ∈ I) :
      4*Y*y i ≤ Y^2 * (d i * (y i)^2) + 4*(1/d i) := by
    have hd := pos i hi
    field_simp
    linarith only [sq_nonneg (Y*d i*y i-2)]
  have tot := sum_le_sum one
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at tot
  change Y^2 ≤ _
  change 4*Y*Y ≤ _ at tot
  linarith only [tot,mul_le_mul_of_nonneg_left mass (sq_nonneg Y)]

/-- Weighted incidence version of the cover inequality on a cycle.
A row of a is the indicator of the neighbors of one vertex. -/
theorem reciprocal_bound {ι V : Type*} (I : Finset ι) (U : Finset V)
    (y d : ι → ℝ) (x : V → ℝ) (a : V → ι → ℝ)
    (nonneg : ∀ u ∈ U, 0 ≤ x u) (unit : ∑ u ∈ U, x u = 1)
    (pos : ∀ i ∈ I, 0 < d i)
    (degree : ∀ i ∈ I, d i = ∑ u ∈ U, x u * a u i)
    (localCap : ∀ u ∈ U, ∑ i ∈ I, a u i * (y i)^2 ≤ 2)
    {b : ℝ} (hb : 0 ≤ b) (levels : b ≤ ∑ i ∈ I, y i) :
    b^2 ≤ 2 * ∑ i ∈ I, 1 / d i := by
  apply le_trans (pow_le_pow_left₀ hb levels 2)
  apply degree_cover I y d pos
  calc
    _ = ∑ i ∈ I, ∑ u ∈ U, x u * (a u i * (y i)^2) := by
      apply sum_congr rfl
      intro i hi
      rw [degree i hi, sum_mul]
      simp only [mul_assoc]
    _ = ∑ u ∈ U, x u * (∑ i ∈ I, a u i * (y i)^2) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ u ∈ U, x u * 2 := by
      exact sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (localCap u hu) (nonneg u hu)
    _ = 2 := by rw [← sum_mul, unit, one_mul]

/-- If three distinct positions on the complementary arc are marked,
no two have an odd difference. A shorter odd gap would contradict L. -/
theorem same_parity {a b c L : ℕ} (ab : a < b) (bc : b < c) (bound : c ≤ L)
    (first : (b-a)%2 = 1 → L ≤ b-a)
    (second : (c-b)%2 = 1 → L ≤ c-b) :
    a%2 = b%2 ∧ b%2 = c%2 := by omega

/-- Distinct levels on three same-parity marked positions cannot fit
in an interval of length two, in any order. -/
theorem two_levels {i j k : ℕ} (ij : i%2 = j%2) (jk : j%2 = k%2)
    (a : i ≤ j+2 ∧ j ≤ i+2) (b : j ≤ k+2 ∧ k ≤ j+2)
    (c : i ≤ k+2 ∧ k ≤ i+2) : i = j ∨ i = k ∨ j = k := by omega

/-- Sizes of the two parity lists for an internal position j.
The cap on their total comes before restricting to selected levels. -/
theorem pair_lists {h j : ℕ} (interior : 1 ≤ j ∧ j < 2*h) :
    ((2*h-j)/2+1) + (j/2+1) = h+2-j%2 := by omega

theorem pair_count {h C : ℝ} (lists : C+2 ≤ h*(h+1)+(h-1)*(h+2)) :
    C ≤ 2*h^2+2*h-4 := by linarith

def rate (h : ℝ) : ℝ := if h = 2 then 3/25 else 1/(2*h^2)
def inside (h : ℝ) : ℝ := 4/(3*h)

/-- The per-mark deficit absorbs half the squared weight of every
possible internal neighbor. -/
theorem local_weight {h c : ℝ} (span : h = 2 ∨ 3 ≤ h) (lo : 0 ≤ c)
    (hi : c ≤ h-1) :
    0 ≤ 1-rate h*c ∧ 1-rate h*c ≤ 1 ∧
    (1-rate h*c)^2 ≤ 1-c*(inside h)^2/2 := by
  have hh : 2 ≤ h := by rcases span with h2|h3 <;> linarith
  have pos : 0 < h := by linarith
  have bounds : 0 ≤ rate h ∧ rate h*(h-1) ≤ 1 ∧
      (inside h)^2/2 ≤ 2*rate h-(h-1)*(rate h)^2 := by
    rcases span with h2|h3
    · subst h
      norm_num [rate,inside]
    have hn : h ≠ 2 := by linarith
    simp only [rate, ite_eq_right hn, inside]
    refine ⟨by positivity, ?_, ?_⟩
    · field_simp
      nlinarith
    · field_simp
      nlinarith [sq_nonneg (h-3)]
  obtain ⟨hr,hr1,hr2⟩ := bounds
  refine ⟨by linarith [mul_le_mul_of_nonneg_left hi hr],
    by linarith [mul_nonneg hr lo], ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hi (sq_nonneg (rate h))
  have h2 := mul_le_mul_of_nonneg_right
    (hr2.trans (sub_le_sub_left h1 _)) lo
  linarith only [h2]

theorem one_mark {h : ℝ} (hh : 2 ≤ h) :
    0 < inside h ∧ h*(inside h)^2 ≤ 1 := by
  have hp : 0 < h := by linarith
  unfold inside
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith

theorem two_marks {h c d j : ℝ} (span : h = 2 ∨ 3 ≤ h)
    (hj : 0 ≤ j) (hc : j ≤ c) (hd : j ≤ d) (cc : c ≤ h-1) (dd : d ≤ h-1) :
    (1-rate h*c)^2 + (1-rate h*d)^2 + j*(inside h)^2 ≤ 2 := by
  have x := (local_weight span (hj.trans hc) cc).2.2
  have y := (local_weight span (hj.trans hd) dd).2.2
  linarith only [x,y,mul_le_mul_of_nonneg_right (add_le_add hc hd)
    (sq_nonneg (inside h))]

/-- Uniform gain for every span, independent of the girth and the
excess length of the original cycle. -/
theorem total_weight {h C g : ℝ} (span : h = 2 ∨ 3 ≤ h)
    (cap : C ≤ 2*h^2+2*h-4) :
    g+1/25 ≤ (g-1) - rate h*C + (2*h-1)*inside h := by
  rcases span with h2|h3
  · subst h
    norm_num [rate,inside] at cap ⊢
    linarith
  have hp : 0 < h := by linarith
  have hn : h ≠ 2 := by linarith
  simp only [rate,ite_eq_right hn,inside]
  field_simp
  nlinarith only [cap,h3,sq_nonneg (h-3)]

/-- Sum the weights over the selected levels. -/
theorem selected_weight {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    {h g : ℝ} (span : h = 2 ∨ 3 ≤ h) (levels : (S.card : ℝ) = g-1)
    (pairs : (∑ t ∈ S, c t)+2 ≤ h*(h+1)+(h-1)*(h+2)) :
    g+1/25 ≤ (∑ t ∈ S, (1-rate h*c t)) + (2*h-1)*inside h := by
  rw [sum_sub_distrib, ← mul_sum]
  simpa [levels] using
    (total_weight (g := g) span (pair_count pairs))

/-- The two four-step walks to the cycle force the two old labels
to differ by two, with the odd orientation chosen for d. -/
theorem attachment {g d : ℕ} (hg : 7 ≤ g) (oddg : Odd g) (odd : Odd d)
    (range : d < g) (first : g ≤ d+4) (second : 3 ≤ d → g ≤ d-2+4) :
    d = g-2 := by
  obtain ⟨a,ha⟩ := oddg
  obtain ⟨b,hb⟩ := odd
  omega

/-- The new surplus on a long cycle is larger than the one needed
in the near-extremal packing argument. -/
theorem long_gap {g ε : ℝ} (hg : 5 ≤ g) (size : ε ≤ 1/(7*g)) :
    g^2 < (g+1/25)^2 * (1-ε/2) := by
  have hp : 0 < g := by linarith
  have h : g^2 < (g+1/25)^2 * (1-1/(7*g)/2) := by
    field_simp
    nlinarith
  exact h.trans_le (mul_le_mul_of_nonneg_left (by linarith)
    (sq_nonneg (g+1/25)))

theorem short_gap {g D T ε : ℝ} (hg : 0 < g) (hd : 0 < D)
    (deficit : D < 2-ε) (cs : g^2 ≤ T*D) :
    g^2 < 2*T*(1-ε/2) := by
  have ht : 0 < T := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity : 0 < g^2) cs) hd.le
  linarith only [cs,mul_lt_mul_of_pos_left deficit ht]

/-- Conditioning the product sample on a cycle leaves sufficiently
little weight without two neighbors. Here e is g times the old mass. -/
theorem sample_bound {D e : ℝ} (hd : D ≤ 5/159) (he : e ≤ 1/800) :
    e + 3*D/(1-D) < 1/7 := by
  have den : 0 < 1-D := by linarith
  have bound : 3*D/(1-D) ≤ 15/154 := by
    rw [div_le_iff₀ den]
    linarith
  linarith

theorem repair_five {D h ε : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ h)
    (sub : h ≤ ε) (size : ε ≤ 1/4000) (defect : 0 < D+h) :
    2*ε*D + h*√D + ε*h < 0.9*D/5^3+0.3*h/5^2 := by
  have cross := sq_nonneg (√D-80*h)
  rw [sub_sq,sq_sqrt hd] at cross
  have cost : 2*ε*D+h*√D+ε*h ≤ 0.00675*D+0.01025*h := by
    linarith only [cross,mul_le_mul_of_nonneg_right size hd,
      mul_le_mul_of_nonneg_right size hh,
      mul_le_mul_of_nonneg_right (sub.trans size) hh]
  linarith

/-- Same-center edges cannot close an odd walk. All lengths
are integers, and both radii are strictly below (g-1)/2. -/
theorem center_parity {g a b : ℕ} (ra : 2*a < g-1) (rb : 2*b < g-1)
    (girth : (a+b+1)%2 = 1 → g ≤ a+b+1) : a%2 ≠ b%2 := by
  omega

/-- The radius loss across one edge is at most 3/2. -/
theorem radius_loss {ρ k l r : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1/2)
    (adj : k ≤ l+1) (inner : r ≤ ρ*k-3/2) : r+1 ≤ ρ*l := by
  linarith only [hi, inner, mul_le_mul_of_nonneg_left adj lo]

/-- Contributions to the count of monochromatic occurrences. -/
theorem cost_per_edge {k l : ℕ} (near : l ≤ k+1) :
    2*(k+l)+5 ≤ 4*k+7 := by omega

/-- A non-weak end admits a second two-step walk. -/
theorem shorter_arc {d g : ℕ} (hg : 7 ≤ g) (short : d ≤ 5)
    (shift : d+2 ≤ g → d+2 ≤ 5) : d ≤ 3 := by omega

theorem weak_cost {h t : ℝ} :
    3*h*(t-h)+5*h^2/2 ≤ 3*h*t := by nlinarith

/-- Both small radii are paid for by a single event on the edge. -/
theorem shared_event {k p : ℝ} (prob : k*p ≤ 5) :
    4*k*p+7 ≤ 27 := by linarith

theorem directed_cost {k p d u L : ℝ} (hd : 0 ≤ d)
    (separation : k*p ≤ 3*L) (tangent : d*L ≤ u/2-3*d/10) :
    d*(4*k*p)+27*d/2 ≤ 6*u+99/10*d := by
  linarith only [mul_le_mul_of_nonneg_left separation hd,tangent]

theorem inside_cost {D u R : ℝ} (hu : 0 < u)
    (triangle : D^2 ≤ u^2*D/2) (bound : R ≤ 6*u^2+99/10*D) :
    R ≤ 11*u^2 := by
  have hd : D ≤ u^2/2 := by
    by_contra! h
    have hpos : 0 < D := lt_trans (by positivity : 0 < u^2/2) h
    linarith only [mul_lt_mul_of_pos_left h hpos,triangle]
  linarith only [hd,bound,sq_nonneg u]

theorem all_costs {u ε h g R : ℝ} (hg : 0 < g) (hu : 0 ≤ u)
    (hh : 0 ≤ h) (size : u+h ≤ ε) (cap : ε ≤ 1/(7*g))
    (cost : R ≤ 11*u^2+6*u*(ε-u)+3*(ε-u)*h) :
    g^2*R ≤ 11/7*(g*u)+3/7*(g*h) ∧ g*u+g*h ≤ 1/7 := by
  have gu : g*ε ≤ 1/7 := by field_simp at cap; linarith
  have hu' : 0 ≤ ε-u := by linarith
  have hr : R ≤ ε*(11*u+3*h) := by
    linarith only [cost,mul_nonneg hu hu',mul_nonneg hu hh]
  constructor
  · have c := mul_le_mul_of_nonneg_right gu
      (by positivity : 0 ≤ g*(11*u+3*h))
    linarith only [c,mul_le_mul_of_nonneg_left hr (sq_nonneg g)]
  · linarith only [gu,mul_le_mul_of_nonneg_left size hg.le]

/-- The savings from omitted vertices and missing pairs rule out any
positive weak or distant mass. Here a = g*u and b = g*h. -/
theorem repair {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : a+b ≤ 1/7) (cost : τ ≤ 11/7*a+3/7*b)
    (saving : 2*a+25/56*b-(2*a+25/56*b)^2/2 ≤ τ) :
    a = 0 ∧ b = 0 := by
  have cs : (2*a+25/56*b)^2 ≤ (4*a+(25/56)^2*b)/7 := by
    have m := mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 4*a+(25/56)^2*b)
    linarith only [m,mul_nonneg ha hb]
  constructor <;> linarith

end MasterThesis.WalkCover
