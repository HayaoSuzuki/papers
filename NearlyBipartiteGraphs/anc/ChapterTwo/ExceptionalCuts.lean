module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.ExceptionalCuts
open Finset

section Sampling

variable {ι : Type*} [DecidableEq ι]

/-- Partition the ordered pairs of flags by the size of their intersection.
Both orders and the diagonal occur in this identity. -/
theorem overlap_square (I : Finset (Finset ι)) (q : Finset ι → ℝ) (k : ℕ)
    (sizes : ∀ U ∈ I, U.card = k) :
    (∑ a ∈ range (k+1), ∑ U ∈ I, ∑ V ∈ I,
      if (U ∩ V).card = a then q U * q V else 0) = (∑ U ∈ I, q U)^2 := by
  rw [sum_comm, pow_two, sum_mul]
  refine sum_congr rfl fun U hU => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun V _ => ?_
  have h : (U ∩ V).card ∈ range (k+1) := by
    rw [mem_range, Nat.lt_succ_iff, ← sizes U hU]
    exact card_le_card inter_subset_left
  simp [h]

/-- Sum the probe cost over all ordered distinct pairs. Here a counts
internal root edges, b counts edges to the roots, and c counts the
remaining edges, with each unordered edge represented in both orders. -/
theorem cost_probes (I : Finset ι) (a z : ℝ) (b : ι → ℝ) (c : ι → ι → ℝ)
    (hz : (I.card : ℝ) = z) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, (a + z*b i + z*(z-1)/2*c i j)) =
    z*(z-1) * (a + (∑ i ∈ I, b i) + (∑ i ∈ I, ∑ j ∈ I.erase i, c i j)/2) := by
  have h : ∀ i ∈ I, ((I.erase i).card : ℝ) = z-1 := by
    intro i hi
    have eq : ((I.erase i).card : ℝ) + 1 = I.card := by
      exact_mod_cast card_erase_add_one hi
    linarith
  calc
    _ = ∑ i ∈ I, ((z-1)*(a+z*b i) + z*(z-1)/2 * ∑ j ∈ I.erase i, c i j) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, h i hi, mul_sum]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
        hz, ← mul_sum, ← mul_sum]
      ring

/-- For a binary indicator, removing the diagonal subtracts the
number of successes, giving the second falling factorial. -/
theorem degree_probes (I : Finset ι) (a : ι → ℝ)
    (binary : ∀ i ∈ I, a i = 0 ∨ a i = 1) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, a i*a j) =
    (∑ i ∈ I, a i) * ((∑ i ∈ I, a i) - 1) := by
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, ← add_sum_erase I a hi]
  rcases binary i hi with h | h <;> rw [h] <;> ring

/-- The unnormalized sum giving the degree test of Proposition 43. -/
theorem degree_test (I : Finset ι) (a : ι → ℝ) (d z : ℝ)
    (hz : (I.card : ℝ) = z) (binary : ∀ i ∈ I, a i = 0 ∨ a i = 1) :
    (∑ i ∈ I, ∑ j ∈ I.erase i,
      (d*(d-1) + 2*z*d*a i + z*(z-1)*a i*a j)) =
    z*(z-1) * ((d + ∑ i ∈ I, a i) * (d + (∑ i ∈ I, a i) - 1)) := by
  have h := cost_probes I (d*(d-1)) z (fun i => 2*d*a i) (fun i j => 2*(a i*a j)) hz
  have h₂ := degree_probes I a binary
  simp only [← mul_sum] at h h₂
  rw [h₂] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · ring

theorem integral_degree (d : ℕ) : 0 ≤ ((d : ℝ)-7)*(d-8) := by
  by_cases h : d ≤ 7
  · have hd : (d : ℝ) ≤ 7 := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hd : (8 : ℝ) ≤ d := by exact_mod_cast Nat.lt_of_not_ge h
    exact mul_nonneg (by linarith) (by linarith)

end Sampling

section Lift

/-- The special vertices retain their identities. An ordinary vertex
records its image and the set of its special neighbors. -/
inductive Label (A B : Type*) where
  | special (u : A)
  | ordinary (i : B) (neighbors : A → Prop)

variable {A B V : Type*}

def Valid (R : A → A → Prop) : Label A B → Prop
  | .special _ => True
  | .ordinary _ s => ∀ u v, R u v → s u → ¬ s v

def Linked (R : A → A → Prop) (F : B → B → Prop) : Label A B → Label A B → Prop
  | .special u, .special v => R u v
  | .ordinary _ s, .special v => s v
  | .special u, .ordinary _ t => t u
  | .ordinary i s, .ordinary j t => F i j ∧ ∀ u, s u → ¬ t u

def NoTriangle (R : A → A → Prop) : Prop :=
  ∀ a b c, R a b → R b c → R c a → False

/-- For an arbitrary exceptional set the target is triangle-free on its
valid labels, including when two special vertices are adjacent. -/
theorem target_triangle_free {R : A → A → Prop} {F : B → B → Prop}
    (hR : NoTriangle R) (hF : NoTriangle F)
    (x y z : Label A B) (hx : Valid R x) (hy : Valid R y) (hz : Valid R z)
    (xy : Linked R F x y) (yz : Linked R F y z) (zx : Linked R F z x) : False := by
  cases x <;> cases y <;> cases z <;> simp only [Linked, Valid] at *
  · exact hR _ _ _ xy yz zx
  · exact hz _ _ xy zx yz
  · exact hy _ _ zx yz xy
  · exact yz.2 _ xy zx
  · exact hx _ _ yz xy zx
  · exact zx.2 _ yz xy
  · exact xy.2 _ zx yz
  · exact hF _ _ _ xy.1 yz.1 zx.1

variable (G : V → V → Prop) (P : V → Prop) [DecidablePred P]
    (f : {v // ¬ P v} → B)

def label (v : V) : Label {v // P v} B :=
  if h : P v then .special ⟨v,h⟩ else .ordinary (f ⟨v,h⟩) (fun u => G v u.val)

theorem label_valid (sym : ∀ x y, G x y → G y x) (hG : NoTriangle G) (v : V) :
    Valid (fun x y => G x.val y.val) (label G P f v) := by
  unfold label
  split
  · exact True.intro
  · exact fun x y hxy hvx hvy => hG _ _ _ hvx hxy (sym _ _ hvy)

/-- A homomorphism on the complement of the exceptional set lifts to
the whole graph. No assumption is imposed on edges within the set. -/
theorem label_preserves {F : B → B → Prop}
    (sym : ∀ x y, G x y → G y x) (hG : NoTriangle G)
    (map : ∀ x y : {v // ¬ P v}, G x.val y.val → F (f x) (f y))
    {x y : V} (h : G x y) :
    Linked (fun i j => G i.val j.val) F (label G P f x) (label G P f y) := by
  unfold label
  split <;> split
  · exact h
  · exact sym _ _ h
  · exact h
  · exact ⟨map _ _ h, fun u hx hy => hG x y u.val h hy (sym _ _ hx)⟩

end Lift

section Budget

/-- A cap on each special fiber supports all three additional tests.
The scalar y is the portion of a potential link actually present. -/
theorem fiber_tests {i j k y s v : ℝ} (hy : 0 ≤ y) (hij : y ≤ i*j)
    (hk : 0 ≤ k) (cap : v ≤ s/25) :
    let r := k * (s/25-v)
    0 ≤ i*j*r ∧ 0 ≤ y*r ∧ 0 ≤ (i*j-y)*r := by
  have hr := mul_nonneg hk (sub_nonneg.mpr cap)
  exact ⟨mul_nonneg (hy.trans hij) hr, mul_nonneg hy hr,
    mul_nonneg (sub_nonneg.mpr hij) hr⟩

/-- If necessary discard part of a link to reach the threshold h.
The difference in thresholds pays for all discarded mass at once. -/
theorem restore_cut {M e h b : ℝ} (he : 0 ≤ e) (hem : e ≤ M)
    (hh : 0 ≤ h) (hm : M ≤ 3197/20000) (budget : e ≤ 3197/20000-h)
    (gap : b + (3197/20000-h) ≤ 1/25) :
    ∃ t : ℝ, 0 ≤ t ∧ e ≤ t ∧ t ≤ M ∧ M-t ≤ h ∧
      ∀ c : ℝ, c < b → c+t < 1/25 := by
  refine ⟨max e (M-h), he.trans (le_max_left _ _), le_max_left _ _,
    max_le hem (sub_le_self _ hh), ?_, ?_⟩
  · linarith only [le_max_right e (M-h)]
  · intro c hc
    exact lt_of_lt_of_le (add_lt_add_of_lt_of_le hc
      (max_le budget (by linarith only [hm]))) gap

end Budget

section Marked

variable {α β : Type*}

/-- Exchange the sampled exceptional vertex with a core sum.
Take f equal to 1, p or the degree to get the three incidences. -/
theorem mark_exchange (Z : Finset α) (C : Finset β)
    (μ : α → ℝ) (q f p : β → ℝ) (edge : α → β → ℝ)
    (hp : ∀ u ∈ C, ∑ v ∈ Z, μ v * edge v u = p u) :
    (∑ v ∈ Z, μ v * ∑ u ∈ C, q u * edge v u * f u) =
    ∑ u ∈ C, q u * p u * f u := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [← hp u hu, mul_sum, sum_mul]
  exact sum_congr rfl fun v _ => by ring

/-- Give the sampled vertex a sign with mean -(3/4)g/δ.
The masses of the positive and negative neighbors are r and b. -/
theorem biased_cross (r b g δ z : ℝ) (hg : r - b = g)
    (hz : δ*z = -(3/4)*g) :
    δ*((1+z)/2*r + (1-z)/2*b) = (δ*(r+b) - 3/4*g^2)/2 := by
  rw [← hg] at hz ⊢
  calc
    _ = (δ*(r+b) + (δ*z)*(r-b))/2 := by ring
    _ = _ := by rw [hz]; ring

/-- An internal edge has independent signs at its two ends. -/
theorem biased_internal {z t : ℝ}
    (lo : -(3/4) ≤ z) (hi : z ≤ 3/4) (lt : -(3/4) ≤ t) (ht : t ≤ 3/4) :
    (1+z)/2*((1+t)/2) + (1-z)/2*((1-t)/2) ≤ 25/32 := by
  have a := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lt)
  have b := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr ht)
  linarith

theorem cover_incidence {L K : ℝ}
    (deficit : 0.0985*K ≤ (3/50) * ((3/47)*(0.463/(47/50)) - (3/47)*L - 2*K)) :
    0 ≤ (3/47)*(0.463/(47/50)) - (3/47)*L - (2 + 0.0985/(3/50))*K := by
  linarith

theorem moment_upper {D M : ℝ} (lo : 0.2486 ≤ D) (hi : D ≤ 0.3197)
    (hv : M-D^2+(D-11/40)^2/3 < 3/500) :
    M < 3/500 - (11/40)^2/3 - 2*0.2486*0.3197/3
        + (0.55/3 + 2*(0.2486+0.3197)/3)*D := by
  have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  linarith

theorem moment_lower (I : Finset α) (x d c : α → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) :
    (∑ i ∈ I, x i * (2*d i*c i - (c i)^2)) ≤ ∑ i ∈ I, x i * (d i)^2 := by
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hx i hi)
  linarith [sq_nonneg (d i - c i)]

/-- The variance row before multiplication by the square of total mass. -/
theorem moment_row (S P Y J H K : ℝ) :
    let a : ℝ := 3/47
    let r : ℝ := 47/50
    let t : ℝ := 3/50
    let e : ℝ := 0.39
    let f : ℝ := -0.17
    let w : ℝ := 0.455
    let D := 2*r^2*(Y+a*P*S+K)
    let V := (3/500-(11/40)^2/3-2*0.2486*0.3197/3)*S^2
      + (0.55/3+2*(0.2486+0.3197)/3)*D
    let W := r*(2*r*(e*(2*Y+a*P*S)+f*(J+a*H))-e^2*S^2-2*e*f*P*S-f^2*H)
      + t*(2*r*w*(P*S+2*K/a)-w^2*S^2)
    V - W = 4160111/50000000*S^2 - 978399/6250000*P*S
      - 2405601/6250000*Y - 3841451/6250000*K
      + 23171/500000*H + 37553/125000*J := by
  dsimp
  ring

theorem example_products {k : ℝ} (hk : 3 ≤ k) :
    3*(50*k)^2/2000 < (2*k-2)*(3*k) ∧ 3*(50*k)^2/4000 < 2*k^2 := by
  have p := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k by linarith)
  constructor <;> linarith

end Marked

end MasterThesis.ExceptionalCuts
