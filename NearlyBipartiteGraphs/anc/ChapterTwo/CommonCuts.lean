module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis.CommonCuts
open Finset

variable {ι κ : Type*}

/-- After the roots are fixed, the two extensions and the last probe are
independent. The two extensions use the same distribution. -/
theorem square_probe (I : Finset ι) (J : Finset κ)
    (w f : ι → ℝ) (x g : κ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ J, (w i*f i)*(w j*f j)*(x k*g k)) =
      (∑ i ∈ I, w i*f i)^2 * (∑ k ∈ J, x k*g k) := by
  simp only [← mul_sum, ← sum_mul, sq]

/-- The last vertex measures the difference between the codegree and
one sixth of the sum of the two degrees. -/
theorem relative_probe (I : Finset ι) (x a b : ι → ℝ) :
    (∑ i ∈ I, x i * (a i*b i - (a i+b i)/6)) =
      (∑ i ∈ I, x i * (a i*b i)) -
        ((∑ i ∈ I, x i * a i) + (∑ i ∈ I, x i * b i))/6 := by
  simp only [mul_sub, mul_div_assoc', mul_add, sum_sub_distrib]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]

/-- Symmetrizing the score on a prefix orbit preserves its conditional
mean because the labels have equal probability. -/
theorem orbit_bound (I : Finset ι) (s : ι → ℝ) {mass : ℝ}
    (hm : 0 ≤ mass) (cap : ∑ i ∈ I, s i ≤ ∑ _i ∈ I, (1 : ℝ)) :
    ∑ i ∈ I, mass * s i ≤ ∑ _i ∈ I, mass := by
  simpa only [mul_sum, mul_one] using mul_le_mul_of_nonneg_left cap hm

/-- A signed score with conditional mean in [0,1] charges at most the
positive deficit. The sum ranges over ordered nonedges. -/
theorem deficit_bound (I : Finset ι) (m z t c : ι → ℝ)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ 1) :
    -(∑ i ∈ I, m i * max 0 (t i - c i)) ≤
      ∑ i ∈ I, m i * (z i * (c i - t i)) := by
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (hm i hi)
  have h := mul_le_mul_of_nonneg_left (le_max_right 0 (t i - c i)) (hz i hi).1
  have k := mul_le_mul_of_nonneg_right (hz i hi).2 (le_max_left 0 (t i - c i))
  linarith only [h, k]

theorem certificate {U E extra loss margin : ℝ}
    (upper : E + extra ≤ U) (strict : U < -margin)
    (other : 0 ≤ extra) (bound : -loss ≤ E) : margin < loss := by
  linarith

theorem overlap {u v c : ℝ} : (u+v)/6 ≤ c ↔ u+v-c ≤ 5*c := by
  constructor <;> intro h <;> linarith

theorem many_pairs {loss mass : ℝ}
    (gap : 1/800000 < loss) (bound : loss ≤ (463/3000)*mass) :
    1/125000 < mass := by linarith

/-- In the source-sink cut, excluded vertices pay their price and
retained internal edges pay twice their edge mass. -/
theorem cut_identity (M J selected internal : ℝ) :
    M - J + (J - selected + 2*internal) = M - selected + 2*internal := by
  ring

theorem marker_flow {total union flow chosen : ℝ}
    (cut : chosen = union - flow)
    (small : chosen < 10/27*total - 46/10000000) :
    union - 10/27*total + 46/10000000 < flow := by linarith

/-- Weak overlap forces large total capacity on the three-edge paths.
The flow bound and the cut identity are supplied by the network. -/
theorem path_flow {u v c J F M B paths : ℝ}
    (hu : 27/100 ≤ u) (hv : 27/100 ≤ v) (weak : c < (u+v)/6)
    (degree : 27/100*(u+v-c) ≤ J) (density : M ≤ 3197/20000)
    (cost : B ≤ M-J+F) (bad : 1/25 < B) (capacity : F ≤ 2*paths) :
    33/20000 < F ∧ 33/40000 < paths := by
  constructor <;> linarith

/-- The score cap can depend on the pair. In the path test it is the
mass of the two internal vertices of a path with the given endpoints. -/
theorem path_deficit (I : Finset ι) (m z p t c : ι → ℝ)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ p i) :
    -(∑ i ∈ I, m i * (p i * max 0 (t i - c i))) ≤
      ∑ i ∈ I, m i * (z i * (c i - t i)) := by
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (hm i hi)
  have h := mul_le_mul_of_nonneg_left (le_max_right 0 (t i - c i)) (hz i hi).1
  have k := mul_le_mul_of_nonneg_right (hz i hi).2 (le_max_left 0 (t i - c i))
  linarith only [h, k]

/-- The two thresholds are q times the mean degree of the endpoints. -/
theorem hinge {q d c : ℝ} (hq' : q ≤ 2/5)
    (hc : 0 ≤ c) (hd : c ≤ d) (cap : d ≤ 463/1000) :
    max 0 (q*d - c) ≤ 2/5*(d-c) ∧ max 0 (q*d - c) ≤ 93/500 := by
  have h := mul_le_mul_of_nonneg_right hq' (hc.trans hd)
  constructor <;> apply max_le <;> linarith

/-- D is the mean degree, S its second moment. This uses the nonedge
sum of (mean endpoint degree minus common degree). -/
theorem total_hinge {D S L : ℝ} (variance : D^2 ≤ S) (bound : L ≤ 2/5*(D-2*S)) :
    L ≤ 1/20 := by
  nlinarith [sq_nonneg (D - 1/4)]

/-- A fixed edge can be in the middle or at one of the two ends.
The middle term excludes adjacent endpoints, even repeated draws of
the fixed vertices. K counts the two outer positions together. -/
theorem edge_load {a b r K L H : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (parts : a+b = 1-r) (cut : 1/25 ≤ L+H) (cross : K ≤ 3/25)
    (inside : 0 ≤ L) (rest : 0 ≤ H) (outside : K+2*H ≤ r/2) :
    a*b - L + K ≤ 6/25 := by
  have prod : a*b ≤ (1-r)^2/4 := by
    rw [← parts]
    nlinarith [sq_nonneg (a-b)]
  by_cases h : r ≤ 8/25
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hr')]

/-- Sum payments first over endpoint pairs, then over the resources
(endpoint pairs or graph edges) to which the paths are charged. -/
theorem charge_sum (I : Finset ι) (J : Finset κ) (m : ι → ℝ)
    (cost price : κ → ℝ) (inc : ι → κ → ℝ) (hp : ∀ j ∈ J, 0 ≤ price j)
    (load : ∀ j ∈ J, ∑ i ∈ I, m i * inc i j ≤ 3/25 * cost j) :
    (∑ i ∈ I, m i * (∑ j ∈ J, inc i j * price j)) ≤
      3/25 * ∑ j ∈ J, cost j * price j := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (load j hj) (hp j hj)

/-- I indexes unordered pairs, m is the product of vertex weights, g
the positive overlap deficit and p the path mass. Payments f may
leave at most ρ path mass unpaid per pair. -/
theorem cover_cost (I : Finset ι) (m g p f : ι → ℝ) {ρ C : ℝ}
    (hr : 0 < ρ) (hm : ∀ i ∈ I, 0 ≤ m i)
    (hg : ∀ i ∈ I, 0 ≤ g i ∧ g i ≤ 93/500) (hf : ∀ i ∈ I, 0 ≤ f i)
    (cover : ∀ i ∈ I, p i ≤ ρ + f i)
    (small : 2 * (∑ i ∈ I, m i * g i) ≤ 1/20)
    (charge : ∑ i ∈ I, m i * f i ≤ 3/25*C)
    (large : 19/200*ρ < 2 * (∑ i ∈ I, m i * (g i * p i))) : ρ < C := by
  have h : (∑ i ∈ I, m i * (g i * p i)) ≤
      ∑ i ∈ I, (m i * g i * ρ + m i * f i * (93/500)) := by
    refine sum_le_sum fun i hi => ?_
    have h₁ := mul_le_mul_of_nonneg_left (cover i hi) (hg i hi).1
    have h₂ := mul_le_mul_of_nonneg_right (hg i hi).2 (hf i hi)
    rw [show m i * g i * ρ + m i * f i * (93/500) =
         m i * (g i * ρ + 93/500*f i) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂]) (hm i hi)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul] at h
  have hs := mul_le_mul_of_nonneg_right small hr.le
  linarith only [h, hs, charge, large, hr]

/-- Apply a lower hull inequality at a fixed apex ratio to any
nonnegative shadow ratio. The endpoint data come from enumeration. -/
theorem interpolate {e q a b u v x : ℝ}
    (lo : a ≤ e) (hi : e ≤ b) (sep : a < b) (hx : 0 ≤ x)
    (hull : (b-e)*u + (e-a)*v ≤ (b-a)*q) :
    min (a+x*u) (b+x*v) ≤ e+x*q := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr sep)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (a+x*u) (b+x*v)) (sub_nonneg.mpr hi)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (a+x*u) (b+x*v)) (sub_nonneg.mpr lo)
  have h₃ := mul_le_mul_of_nonneg_left hull hx
  linarith only [h₁, h₂, h₃]

/-- An independent check of the conjectured bound from the explicit
eight-red-originals cut. Here z is the smaller of c and 3a. -/
theorem profile_cut {a b c z : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hc : z ≤ c) (hz' : z ≤ 3*a) :
    25 * (8*a^2 + 16*a*b + 8*b*z) < (16*a+16*b+c)^2 := by
  have rem := mul_nonneg (show 0 ≤ 175*a+425*z by linarith) (sub_nonneg.mpr hz')
  have step : (16*a+16*b+z)^2 ≤ (16*a+16*b+c)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 32*a+32*b+c+z by linarith)]
  linarith only [step, rem, sq_nonneg (64*b+14*a-21*z), pow_pos ha 2]

/-- A mixed orbit has mean c between zero and the mean p of its
ordinary image orbit. The multiplier a is the whole coefficient sum. -/
theorem mixed_orbit {c p : ℝ} (a : ℝ) (lo : 0 ≤ c) (hi : c ≤ p) :
    a*c ≤ max 0 a * p :=
  (mul_le_mul_of_nonneg_right (le_max_right 0 a) lo).trans
    (mul_le_mul_of_nonneg_left hi (le_max_left 0 a))

/-- Group mixed orbits by their ordinary image. The hypotheses on
the coefficients and orbit means are checked or derived separately. -/
theorem quartic_orbits (I : Finset ι) (J : ι → Finset κ)
    (a p : ι → ℝ) (b c : κ → ℝ)
    (pos : ∀ i ∈ I, 0 ≤ p i) (some_pos : ∃ i ∈ I, 0 < p i)
    (cap : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ c j ∧ c j ≤ p i)
    (signed : ∀ i ∈ I, a i + ∑ j ∈ J i, max 0 (b j) < 0) :
    (∑ i ∈ I, (a i * p i + ∑ j ∈ J i, b j * c j)) < 0 := by
  calc
    _ ≤ ∑ i ∈ I, (a i + ∑ j ∈ J i, max 0 (b j)) * p i := by
      refine sum_le_sum fun i hi => ?_
      rw [add_mul, sum_mul]
      exact add_le_add le_rfl (sum_le_sum fun j hj =>
        mixed_orbit _ (cap i hi j hj).1 (cap i hi j hj).2)
    _ < ∑ _i ∈ I, (0 : ℝ) := by
      apply sum_lt_sum
      · exact fun i hi => mul_nonpos_of_nonpos_of_nonneg (signed i hi).le (pos i hi)
      · obtain ⟨i, hi, hp⟩ := some_pos
        exact ⟨i, hi, mul_neg_of_neg_of_pos (signed i hi) hp⟩
    _ = 0 := sum_const_zero

/-- After the exceptional edges, a fractional deletion may be needed
to reach the density used in the quartic certificate. -/
theorem model_budget {M e : ℝ} (lo : 0 ≤ e) (he : e ≤ M)
    (err : e ≤ 3/4000) (density : M ≤ 3197/20000) :
    ∃ t : ℝ, 0 ≤ t ∧ e ≤ t ∧ t ≤ M ∧ M-t ≤ 1591/10000 ∧ t ≤ 3/4000 := by
  refine ⟨max e (M-1591/10000), lo.trans (le_max_left _ _),
    le_max_left _ _, max_le he ?_, ?_, max_le err ?_⟩
  · linarith
  · linarith only [le_max_right e (M-1591/10000)]
  · linarith

theorem model_restore {covered extra : ℝ}
    (cut : covered < 157/4000) (budget : extra ≤ 3/4000) :
    covered + extra < 1/25 := by linarith

/-- Moving the mass of a first shadow changes the cheaper cost at
an adjacent second shadow by at most that mass. -/
theorem shadow_change (u v : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    min u (v+w) - w ≤ min (u+w) v ∧ min (u+w) v ≤ min u (v+w) + w := by
  constructor
  · apply le_min
    · linarith [min_le_left u (v+w)]
    · linarith [min_le_right u (v+w)]
  · rw [← sub_le_iff_le_add]
    apply le_min
    · linarith [min_le_left (u+w) v]
    · linarith [min_le_right (u+w) v]

/-- In the 214-vertex example, d is the change at the six affected
new shadows. A positive net change favors blue. -/
theorem first_shadow {r d : ℝ} (lo : -18 ≤ d) (hi : d ≤ 18) :
    (r ≤ 3 → 3*(14*r-55) + d < 0) ∧
    (5 ≤ r → 0 < 3*(14*r-55) + d) := by
  constructor <;> intro h <;> linarith

end MasterThesis.CommonCuts
