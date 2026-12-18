module
public import ChapterTwo.Section2_2.«2_6»
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace MasterThesis
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} {G : SimpleGraph V}

/-- All odd cycles have length at least g. This includes bipartite graphs. -/
def OddGirthAtLeast (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → Odd w.length → g ≤ w.length

/-- Distances in a disconnected graph must be restricted to reachable vertices. -/
def distanceBall (G : SimpleGraph V) (v : V) (r : ℕ) :=
  {u : V | G.Reachable v u ∧ G.dist v u ≤ r}

/-- The radius condition is strict. An edge inside the outer layer
would give a closed walk of length at most 2r+1, possibly exactly 2r+1. -/
theorem lemma_2_7_ball {g r : ℕ} (hg : OddGirthAtLeast G g) (hr : 2*r+1 < g) (v : V) :
    (G.induce (distanceBall G v r)).IsBipartite := by
  refine ⟨Coloring.mk (fun a => ⟨G.dist v a.val % 2, by omega⟩) ?_⟩
  intro a b hab he
  obtain ⟨ha,da⟩ := a.property
  obtain ⟨hb,db⟩ := b.property
  obtain ⟨p,hp⟩ := ha.exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := hb.exists_walk_length_eq_dist
  have hpar : G.dist v a.val % 2 = G.dist v b.val % 2 := congrArg Fin.val he
  let w := (p.concat (induce_adj.mp hab)).append q.reverse
  have hw : w.length = G.dist v a.val + 1 + G.dist v b.val := by
    simp only [w,length_append,length_concat,length_reverse,hp,hq]
  obtain ⟨z,c,hc,ho,le⟩ := oddCycleOfClosedWalk w (by rw [Nat.odd_iff]; omega)
  have := hg z c hc ho
  omega

/-- Only the ball on the inner side of the cut is needed. -/
theorem lemma_2_7_inner {g i : ℕ} (hg : OddGirthAtLeast G g)
    (hi : 1 ≤ i) (h : i ≤ g / 4) (v : V) :
    (G.induce (distanceBall G v (2*i-1))).IsBipartite :=
  lemma_2_7_ball hg (by omega) v

-- A finite replacement for the geometric growth step in Lemma 2.7.
-- u 0 = 1 is the root, u i for i > 0 counts the two layers 2i-1 and 2i.
theorem lemma_2_7_growth (u : ℕ → ℝ) (t : ℕ) (n B : ℝ)
    (hB : 0 < B) (h0 : u 0 = 1) (total : ∑ j ∈ range (t+1), u j ≤ n)
    (large : 1 + B*n < (1+B)^(t+1)) :
    ∃ i ∈ Icc 1 t, u i ≤ 1 + B * ∑ j ∈ range i, u j := by
  by_contra! bad
  have grow (m : ℕ) (hm : m ≤ t) :
      (1+B)^(m+1) ≤ 1 + B * ∑ j ∈ range (m+1), u j := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      have hu := bad (m+1) (mem_Icc.mpr ⟨by omega,hm⟩)
      rw [pow_succ _ (m+1), sum_range_succ _ (m+1)]
      have h := mul_le_mul_of_nonneg_right (ih (by omega)) (by linarith : 0 ≤ 1+B)
      nlinarith [mul_lt_mul_of_pos_left hu hB]
  linarith [grow t le_rfl, mul_le_mul_of_nonneg_left total hB.le]


/-- Every edge leaving the ball joins its last layer to the next one. -/
theorem boundaryEdge {v a b : V} {r : ℕ} (ha : a ∈ distanceBall G v r)
    (hb : b ∉ distanceBall G v r) (e : G.Adj a b) :
    G.dist v a = r ∧ G.dist v b = r+1 := by
  have h := e.reachable.dist_triangle_right v
  rw [dist_eq_one_iff_adj.mpr e] at h
  have lo : r < G.dist v b := lt_of_not_ge (fun u => hb ⟨ha.1.trans e.reachable,u⟩)
  have := ha.2
  omega

noncomputable section
variable [Fintype V]
open scoped Classical

def ballSize (G : SimpleGraph V) (v : V) (r : ℕ) : ℝ :=
  ((univ.filter (fun a => a ∈ distanceBall G v r)).card : ℝ)

/-- The two layers at radii 2i-1 and 2i have size at most
1 + B times the number of vertices strictly inside them.
The cut isolates a bipartite ball, even if G is disconnected. -/
theorem lemma_2_7_finite {g : ℕ} (hg : OddGirthAtLeast G g) (v : V)
    (B : ℝ) (hB : 0 < B) (large : 1 + B * Fintype.card V < (1+B)^(g/4+1)) :
    ∃ i ∈ Icc 1 (g/4), (G.induce (distanceBall G v (2*i-1))).IsBipartite ∧
      ballSize G v (2*i) - ballSize G v (2*i-2) ≤ 1 + B * ballSize G v (2*i-2) := by
  have h0 : ballSize G v 0 = 1 := by
    have he : univ.filter (fun a => a ∈ distanceBall G v 0) = {v} := by
      ext u
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro h
        exact (h.1.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.2)).symm
      · rintro rfl
        exact ⟨Reachable.refl _,(dist_self).le⟩
    unfold ballSize
    simp [he]
  let u : ℕ → ℝ := fun i => if i = 0 then 1 else
    ballSize G v (2*i) - ballSize G v (2*i-2)
  have prefixSum (j : ℕ) : ∑ i ∈ range (j+1), u i = ballSize G v (2*j) := by
    induction j with
    | zero => simp [u,h0]
    | succ j ih =>
      rw [sum_range_succ,ih]
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, show 2*(j+1)-2=2*j by omega]
      ring
  have total : ∑ i ∈ range (g/4+1), u i ≤ (Fintype.card V : ℝ) := by
    rw [prefixSum]
    unfold ballSize
    exact_mod_cast card_le_univ _
  obtain ⟨i,hi,h⟩ := lemma_2_7_growth u _ _ B hB (by simp [u]) total large
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  refine ⟨i,hi,lemma_2_7_inner hg lo up v,?_⟩
  have hs := prefixSum (i-1)
  rw [Nat.sub_add_cancel lo, show 2*(i-1)=2*i-2 by omega] at hs
  rw [hs] at h
  simpa [u,show i ≠ 0 by omega] using h

end
end MasterThesis

-- Revised Lemma 2.7, with separate estimates for vertices and edges.
noncomputable section
namespace MasterThesis.Layers
open Real Finset SimpleGraph

-- b 0 = 0 and b (i+1) is the size of the radius-i ball.
theorem layerProduct (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (b-a)*(c-b) ≤ b * (√c - √a)^2 := by
  have h : (√c * √a)^2 = c*a := by rw [mul_pow,sq_sqrt hc,sq_sqrt ha]
  have h' : b * (√c - √a)^2 - (b-a)*(c-b) = (b-√c*√a)^2 := by
    rw [sub_sq, sq_sqrt hc, sq_sqrt ha, sub_sq, h]
    ring
  linarith [sq_nonneg (b-√c*√a)]

theorem edgeLayer (b : ℕ → ℝ) (t : ℕ) (ht : 0 < t)
    (mono : Monotone b) (h0 : b 0 = 0) :
    ∃ i < t, (b (i+1)-b i)*(b (i+2)-b (i+1)) ≤
      (4 * b (t+1) / (t:ℝ)^2) * b (i+1) := by
  have pos (i : ℕ) : 0 ≤ b i := h0 ▸ mono (Nat.zero_le i)
  let f (j : ℕ) := √(b (j+1)) + √(b j)
  have hsum : (∑ i ∈ range t, (f (i+1)-f i)) ≤ 2 * √(b (t+1)) := by
    rw [sum_range_sub]
    unfold f
    linarith [sqrt_le_sqrt (mono (Nat.le_succ t)), sqrt_nonneg (b 0), sqrt_nonneg (b 1)]
  have ex : ∃ i < t, f (i+1)-f i ≤ 2 * √(b (t+1)) / t := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty (show (range t).Nonempty from ⟨0,mem_range.mpr ht⟩) (fun i hi => h i (mem_range.mp hi))
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)] at hh
    exact hsum.not_gt hh
  obtain ⟨i,hi,h⟩ := ex
  have hd : √(b (i+2)) - √(b i) ≤ 2 * √(b (t+1)) / t := by
    unfold f at h
    linarith
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr (sqrt_le_sqrt (mono (by omega)))) hd 2
  rw [div_pow,mul_pow,sq_sqrt (pos _)] at h2
  refine ⟨i,hi,(layerProduct _ _ _ (pos _) (pos _)).trans ?_⟩
  rw [mul_comm (4 * _ / _)]
  exact mul_le_mul_of_nonneg_left (by norm_num at h2; exact h2) (pos _)

-- The first j layers either end early or give a starting ball of size ≥ j.
theorem sharpVertexLayer (b : ℕ → ℝ) (j t : ℕ) (hj : 0 < j) (ht : j < t)
    (h : ∀ i < t, b i + 1 ≤ b (i+1)) (h0 : b 0 = 0) :
    ∃ i < t, b (i+1)-b i ≤ (1 - exp (-(log (b t / j) / (t-j:ℝ)))) * b (i+1) := by
  have lower (i : ℕ) (hi : i ≤ t) : (i:ℝ) ≤ b i := by
    induction i with
    | zero => simp [h0]
    | succ i ih => push_cast; linarith [ih (by omega),h i (by omega)]
  have jt : (j:ℝ) < t := by exact_mod_cast ht
  have bj : 0 < b j := lt_of_lt_of_le (by positivity) (lower j ht.le)
  have bt : 0 < b t := lt_of_lt_of_le (by exact_mod_cast hj.trans ht) (lower t le_rfl)
  let C := log (b t / j) / (t-j:ℝ)
  by_contra! bad
  have step (i : ℕ) (hi : i ∈ Ico j t) : C < log (b (i+1)) - log (b i) := by
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have bp : 0 < b i := lt_of_lt_of_le (by exact_mod_cast (hj.trans_le lo)) (lower i up.le)
    have bp' : 0 < b (i+1) := by linarith [h i up]
    have hh : b i / b (i+1) < exp (-C) := by
      rw [div_lt_iff₀ bp']
      unfold C
      linarith [bad i up]
    have hl := (log_lt_iff_lt_exp (div_pos bp bp')).mpr hh
    rw [log_div bp.ne' bp'.ne'] at hl
    linarith
  have hs := sum_lt_sum_of_nonempty (show (Ico j t).Nonempty from ⟨j,mem_Ico.mpr ⟨le_rfl,ht⟩⟩) step
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub ht.le,
      sum_Ico_sub (fun i => log (b i)) ht.le] at hs
  unfold C at hs
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr jt.ne'),log_div bt.ne' (by positivity)] at hs
  linarith [log_le_log (by positivity) (lower j ht.le)]

theorem vertexLayer (b : ℕ → ℝ) (j t : ℕ) (hj : 0 < j) (ht : j < t)
    (h : ∀ i < t, b i + 1 ≤ b (i+1)) (h0 : b 0 = 0) :
    ∃ i < t, b (i+1)-b i ≤ (log (b t / j) / (t-j:ℝ)) * b (i+1) := by
  obtain ⟨i,hi,hh⟩ := sharpVertexLayer b j t hj ht h h0
  have hn (k : ℕ) (hk : k ≤ t) : 0 ≤ b k := by
    induction k with
    | zero => exact h0.ge
    | succ k ih => linarith [ih (by omega),h k (by omega)]
  refine ⟨i,hi,hh.trans (mul_le_mul_of_nonneg_right ?_ (hn _ hi))⟩
  linarith [add_one_le_exp (-(log (b t / j) / (t-j:ℝ)))]

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
open scoped Classical

def innerSet (G : SimpleGraph V) (v : V) (i : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w < i

def layer (G : SimpleGraph V) (v : V) (i : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w = i

def size (G : SimpleGraph V) (v : V) (i : ℕ) : ℝ := #(innerSet G v i)

lemma size_zero (v : V) : size G v 0 = 0 := by simp [size,innerSet]

lemma size_mono (v : V) : Monotone (size G v) := by
  intro i j hij
  unfold size
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  simp only [innerSet,mem_filter,mem_univ,true_and] at *
  exact ⟨hw.1,hw.2.trans_le hij⟩

lemma size_step (v : V) (i : ℕ) :
    size G v (i+1) - size G v i = (#(layer G v i) : ℝ) := by
  have he : innerSet G v (i+1) = layer G v i ∪ innerSet G v i := by
    ext w
    simp only [innerSet,layer,mem_filter,mem_univ,true_and,mem_union]
    grind
  have hd : Disjoint (layer G v i) (innerSet G v i) := by
    apply Finset.disjoint_left.mpr
    simp only [layer,innerSet,mem_filter,mem_univ,true_and]
    grind
  unfold size
  rw [he,card_union_of_disjoint hd,Nat.cast_add,add_sub_cancel_right]

omit [Fintype V] in
/-- A radius below t gives a bipartite inner ball. -/
lemma inside {t i : ℕ} (hg : OddGirthAtLeast G (2*t+1)) (hi : i < t) (v : V) :
    (G.induce (distanceBall G v i)).IsBipartite :=
  lemma_2_7_ball hg (by omega) v

theorem edgeCut {t : ℕ} (ht : 0 < t) (v : V) :
    ∃ i < t, (#(layer G v i) : ℝ) * #(layer G v (i+1)) ≤
      (4 * Fintype.card V / (t:ℝ)^2) * size G v (i+1) := by
  obtain ⟨i,hi,h⟩ := edgeLayer _ t ht (size_mono (G:=G) v) (size_zero v)
  have hu : size G v (t+1) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (card_le_univ _)
  rw [size_step, size_step] at h
  refine ⟨i,hi,h.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)) (by unfold size; positivity)

theorem vertexCut {j t : ℕ} (hj : 0 < j) (ht : j < t) (v : V)
    {N : ℕ} (hN : j ≤ N) (hV : Fintype.card V ≤ N) :
    ∃ i < t, (#(layer G v i) : ℝ) ≤
      (log (N / (j:ℝ)) / (t-j:ℝ)) * size G v (i+1) := by
  have hjt : (j:ℝ) < t := by exact_mod_cast ht
  by_cases empty : ∃ i < t, #(layer G v i) = 0
  · obtain ⟨i,hi,he⟩ := empty
    have hp : 0 ≤ log (N / (j:ℝ)) :=
      log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hN))
    refine ⟨i,hi,?_⟩
    rw [he,Nat.cast_zero]
    exact mul_nonneg (div_nonneg hp (by linarith)) (by unfold size; positivity)
  push Not at empty
  have step (i : ℕ) (hi : i < t) : size G v i + 1 ≤ size G v (i+1) := by
    have h : (1:ℝ) ≤ #(layer G v i) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (empty i hi)
    linarith [size_step (G:=G) v i]
  obtain ⟨i,hi,h⟩ := vertexLayer _ j t hj ht step (size_zero v)
  rw [size_step] at h
  refine ⟨i,hi,h.trans ?_⟩
  have hp : 0 < size G v t := by
    have := (size_mono (G:=G) v) (show 1 ≤ t by omega)
    linarith [step 0 (by omega), size_zero (G:=G) v]
  have hu : size G v t ≤ (N : ℝ) := Nat.cast_le.mpr ((card_le_univ _).trans hV)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (log_le_log (by positivity) (div_le_div_of_nonneg_right hu (by positivity)))
    (by linarith)) (by unfold size; positivity)

end MasterThesis.Layers
