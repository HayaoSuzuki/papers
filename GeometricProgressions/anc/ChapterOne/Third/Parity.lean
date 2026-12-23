module
public import ChapterOne.Third.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The parity of the mixed threshold separates the two ranges.
No joint equidistribution assumption on logarithms is needed. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

open Filter Topology

theorem wave_bounds (hd : 10 ≤ d) :
    1/6 ≤ (second d : ℝ) * correction d ∧ (second d : ℝ) * correction d ≤ 1/4 := by
  have ht : 0 < (pivot d : ℝ) := by exact_mod_cast (pivot_bounds d).1
  have hz : 0 < (second d : ℝ) := by exact_mod_cast posZ d
  have low : (second d : ℝ) ≤ 3 * pivot d := by exact_mod_cast (phase hd).1
  have high : 3 * (pivot d : ℝ) < 2 * second d := by exact_mod_cast (phase hd).2
  unfold correction clip
  rcases le_total (2*pivot d) (second d) with le|le
  · rw [max_eq_left le,sub_self,zero_add]
    have h : 2*(pivot d : ℝ) ≤ second d := by exact_mod_cast le
    constructor <;> field_simp <;> linarith
  rw [max_eq_right le]
  push_cast
  have h : (second d : ℝ) ≤ 2*pivot d := by exact_mod_cast le
  constructor <;> field_simp <;> linarith

theorem parity (hd : 10 ≤ d) :
    (d%2=0 → third d ∈ Set.Icc (1/12:ℝ) (1/8)) ∧
    (d%2=1 → third d ∈ Set.Icc (1/6:ℝ) (1/4)) := by
  have h := wave_bounds hd
  have e : (second d : ℝ) = 4^d * 2^((d+1)%2) := by
    rw [second,pow_add,pow_mul]
    push_cast
    norm_num
  rw [e,mul_assoc] at h
  unfold third
  constructor
  · intro he
    rw [show (d+1)%2=1 by omega,pow_one] at h
    constructor <;> linarith
  intro ho
  rw [show (d+1)%2=0 by omega,pow_zero,one_mul] at h
  exact h

theorem oscillation (A : ℕ → ℝ) (ha : ∀ d, A d = alpha (d+1) ∨ A d = integerAlpha d)
    (x : ℝ) : ¬Tendsto (residual A) atTop (𝓝 x) := by
  intro h
  have ht : Tendsto third atTop (𝓝 x) := by
    simpa using h.sub (expansion A ha)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp ht) (1/48) (by norm_num))
  let k := 2*(N+10)
  have even := (parity (by unfold k; omega : 10 ≤ k)).1 (by unfold k; omega)
  have odd := (parity (by unfold k; omega : 10 ≤ k+1)).2 (by unfold k; omega)
  have he := hN k (by unfold k; omega)
  have ho := hN (k+1) (by unfold k; omega)
  rw [Real.dist_eq,abs_lt] at he ho
  linarith only [he.1,ho.2,even.2,odd.1]

theorem ratio_gap : Tendsto (fun d : ℕ => 4^d * (integerAlpha d - alpha (d+1)))
    atTop (𝓝 0) := by
  have u := (expansion (fun d => alpha (d+1)) (fun _ => .inl rfl)).sub
    (expansion integerAlpha (fun _ => .inr rfl))
  rw [sub_zero] at u
  apply u.congr'
  filter_upwards with d
  unfold residual
  ring

end MasterThesis.Simplex.Third
