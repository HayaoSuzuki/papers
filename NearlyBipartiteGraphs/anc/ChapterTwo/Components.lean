module
public import ChapterTwo.Section2_2.«2_4»
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.Layers
open SimpleGraph Finset Real Filter
open scoped Classical


universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

def componentOrder (G : SimpleGraph V) (v : V) : ℕ :=
  Fintype.card {x // G.Reachable v x}

def rate (j t : ℕ) (m : ℝ) := 1 - exp (-(log (m/j) / (t-j:ℝ)))

def charge (j t : ℕ) (G : SimpleGraph V) (v : V) :=
  rate j t (max (j:ℝ) (componentOrder G v))

lemma rate_mono {j t : ℕ} (hj : 0 < j) (ht : j < t)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rate j t a ≤ rate j t b := by
  have jt : (j:ℝ) < t := by exact_mod_cast ht
  exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (log_le_log (by positivity)
      (div_le_div_of_nonneg_right hab (by positivity))) (by linarith)))) _

lemma charge_mono {j t : ℕ} (hj : 0 < j) (ht : j < t)
    (S : Set V) [Fintype S] (v : S) : charge j t (G.induce S) v ≤ charge j t G v.val := by
  apply rate_mono hj ht (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  apply max_le_max le_rfl
  apply Nat.cast_le.mpr
  let e : SimpleGraph.Embedding (G.induce S) G := SimpleGraph.Embedding.induce _
  apply Fintype.card_le_of_injective (fun x : {x // (G.induce S).Reachable v x} =>
    (⟨e x.val,x.property.map e.toHom⟩ : {x // G.Reachable v.val x}))
  exact fun _ _ h => Subtype.ext (e.injective (congrArg (fun z : {x // G.Reachable v.val x} => z.val) h))

lemma charge_cut {j t : ℕ} (hj : 0 < j) (ht : j < t) (v : V) :
    ∃ i < t, (#(layer G v i) : ℝ) ≤ ∑ x : ↥(distanceBall G v i), charge j t G x.val := by
  by_cases empty : ∃ i < t, #(layer G v i) = 0
  · obtain ⟨i,hi,he⟩ := empty
    refine ⟨i,hi,?_⟩
    rw [he,Nat.cast_zero]
    apply sum_nonneg
    intro x _
    have hz : rate j t j = 0 := by simp [rate, (by positivity : (j:ℝ) ≠ 0)]
    exact hz.ge.trans (rate_mono hj ht (by positivity) (le_max_left _ _))
  push Not at empty
  have step (i : ℕ) (hi : i < t) : size G v i + 1 ≤ size G v (i+1) := by
    have h : (1:ℝ) ≤ #(layer G v i) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (empty i hi)
    linarith [size_step (G:=G) v i]
  obtain ⟨i,hi,h⟩ := sharpVertexLayer _ j t hj ht step (size_zero v)
  rw [size_step,ball_card (G:=G) v i,mul_comm _ (Fintype.card _ : ℝ)] at h
  refine ⟨i,hi,h.trans ?_⟩
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun x _ => ?_
  have hp : 0 < size G v t := by
    have := (size_mono (G:=G) v) (show 1 ≤ t by omega)
    linarith [step 0 (by omega), size_zero (G:=G) v]
  apply rate_mono hj ht hp
  apply le_trans _ (le_max_right _ _)
  rw [componentOrder,Fintype.card_subtype]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,x.property.1.symm.trans (mem_filter.mp hy).2.1⟩

/-- Each step pays the rate of the current component. Inducing on the
remaining vertices can only reduce each surviving vertex's charge. -/
theorem component_bound {j t : ℕ} (hg : OddGirthAtLeast G (2*t+1))
    (hj : 0 < j) (ht : j < t) :
    Covered G false (∑ v, charge j t G v) := by
  refine peelingSum false t (Fintype.card V) (charge j t)
    (fun _ S _ v => charge_mono hj ht S v) ?_ hg le_rfl
  intro W inst H _ v
  simpa using charge_cut (G:=H) hj ht v

theorem sharp_vertex_bound {j t : ℕ} (hg : OddGirthAtLeast G (2*t+1))
    (hj : 0 < j) (ht : j < t) (hn : j ≤ Fintype.card V) :
    Covered G false (Fintype.card V * rate j t (Fintype.card V)) := by
  apply (component_bound hg hj ht).weaken
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun v _ => ?_
  exact rate_mono hj ht (lt_of_lt_of_le (by positivity) (le_max_left _ _))
    (max_le (Nat.cast_le.mpr hn) (Nat.cast_le.mpr (Fintype.card_subtype_le _)))

/-- Even the improved connected-graph expression has a lower limit
on what can be gained by varying j. This is a bound on the formula. -/
theorem rate_floor {j t : ℕ} {n : ℝ} (hj : 0 < j) (ht : j < t) (hn : (t:ℝ) ≤ n) :
    log (n/t) / ((t:ℝ) + log (n/t)) ≤ rate j t n := by
  have jt : (j:ℝ) < t := by exact_mod_cast ht
  have tp : (0:ℝ) < t := lt_trans (by positivity) jt
  have np : 0 < n := tp.trans_le hn
  have hl := log_nonneg ((one_le_div tp).mpr hn)
  have hz : log (n/t) / (t:ℝ) ≤ log (n/j) / (t-j:ℝ) :=
    (div_le_div_of_nonneg_left hl (by linarith : 0 < (t:ℝ)-j)
      (by linarith : (t:ℝ)-j ≤ t)).trans
      (div_le_div_of_nonneg_right (log_le_log (by positivity)
        (div_le_div_of_nonneg_left np.le (by positivity) jt.le)) (by linarith))
  have h := (add_one_le_exp _).trans (exp_le_exp.mpr hz)
  unfold rate
  rw [exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (exp_pos _)]
  field_simp
  rw [div_add_one tp.ne', div_le_iff₀ tp] at h
  linarith

end MasterThesis.Layers
