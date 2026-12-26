module

public import ChapterTwo.RecordLoads
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.FivePath
open Finset

theorem bridge {D I P : ℝ} (lo : 2486/10000 ≤ D) (hi : D ≤ 3197/10000)
    (matching : D/50 < I) (paths : I/10+61/10000*D < 4*P) :
    D^2/16 < I ∧ 1/2000 < P ∧ D < 500*P := by
  have d : 0 < D := by linarith
  constructor
  · linarith only [matching, mul_le_mul_of_nonneg_right hi d.le, d]
  · constructor <;> linarith

theorem competition {D I P C : ℝ} (id : I+4*P+2*C = D^2)
    (cap : C < D^2/2-91/1000*D) : 182/1000*D < I+4*P := by
  linarith

theorem tangent {D P W k : ℝ} (hd : 0 < D) (hk : 0 ≤ k)
    (cert : W < k*(2*P/400-D/160000)) : D*W < k*P^2 := by
  linarith only [mul_lt_mul_of_pos_left cert hd,
    mul_nonneg hk (sq_nonneg (P-D/400))]

/-- A record on five vertices uses three further vertices for a given pair. -/
theorem retained {D P W k n : ℝ} (hk : 0 < k) (hn : 0 < n) (hw : 0 < W)
    (bound : D*W < k*P^2) :
    D*n^2/2/k < (P*n^5/2)^2 / (n^8*W/2) := by
  apply (div_lt_div_iff₀ hk (by positivity : 0 < n^8*W/2)).mpr
  linarith only [mul_lt_mul_of_pos_right bound (by positivity : 0 < n^10)]

theorem overload {z c a t : ℝ} (hc : c ≤ a) (ht : a ≤ t) :
    4*(t-a) * max (z-t) 0 ≤ (z-c)^2 := by
  rcases le_total 0 (z-t) with h | h
  · rw [max_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hc),
      sq_nonneg (z-c-2*(t-a))]
  · rw [max_eq_right h, mul_zero]
    exact sq_nonneg _

theorem centered {ι : Type*} (I : Finset ι) (p z : ι → ℝ) (c a t : ℝ)
    (hc : c ≤ a) (ht : a ≤ t) (hp : ∀ i ∈ I, 0 ≤ p i) :
    4*(t-a) * (∑ i ∈ I, p i * max (z i-t) 0) ≤ (∑ i ∈ I, p i * z i^2) -
      2*c*(∑ i ∈ I, p i * z i) + c^2*(∑ i ∈ I, p i) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (overload (z := z i) hc ht) (hp i hi)]

theorem nonedge_mass {D : ℝ} (hd : 2486/10000 ≤ D) : (1-D)/D < 303/100 := by
  exact (div_lt_iff₀ (by linarith : 0 < D)).mpr (by linarith)

theorem outer {W excess : ℝ} (moment : W < 6)
    (bound : 4*(3-5/4)*excess ≤ W - 2*(5/4)*2 + (5/4)^2) :
    21/100 + 1/1000 < (1-excess)/3 := by
  linarith

theorem ends {W S excess : ℝ} (moment : W < 21) (small : S < 303/100)
    (bound : 4*(7-3)*excess ≤ W - 2*3*4 + 3^2 - 2*(1/3) + (1/3)^2*S) :
    1/11 + 1/1000 < (1-excess)/7 := by
  linarith

theorem all_pairs {W S excess : ℝ} (moment : W < 43) (small : S < 303/100)
    (bound : 4*(12-3)*excess ≤ W - 2*3*4 + 3^2 - 2*2*6 + 2^2*S) :
    1/22 + 1/2000 < (1-excess)/12 := by
  linarith

theorem unit_cap {D P n t : ℝ} (hp : 0 < P) (hn : 0 < n) (ht : 3 ≤ t)
    (low : D < 500*P) : D/(t*P*n^3) < 167/n^3 := by
  have h : 0 < t := by linarith
  field_simp
  nlinarith

end MasterThesis.FivePath
