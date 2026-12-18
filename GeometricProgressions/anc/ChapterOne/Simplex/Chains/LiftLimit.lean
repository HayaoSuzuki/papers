module
public import ChapterOne.Simplex.Chains.LiftCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Density Across Filter Topology

variable {K M d : ℕ} {R : Fin K → Ratio} {V : Labels} {A : Set ℕ}

lemma dilation {a : ℕ → ℕ} {s : ℕ} {c : ℝ} (hs : 0 < s)
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (a (n/s) : ℝ) / n) atTop (𝓝 (1/(s : ℝ)*c)) := by
  have hg : Tendsto (fun n : ℕ => n/s) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b*s)] with n hn
    exact (Nat.le_div_iff_mul_le hs).mpr hn
  apply ((quotientLimit _ hs).mul (ht.comp hg)).congr'
  filter_upwards [eventually_ge_atTop s] with n hn
  have hp : 0 < n/s := Nat.div_pos hn hs
  simp only [Function.comp_apply]
  field_simp

def contribution (R : Fin K → Ratio) (d : ℕ) (z : Index K) :=
  multiplier R d z.1 * pay R d z

lemma copy_limit (hs : Schedule M R) (hv : Points M d V) (z : Index K) (hl : z.2.1 ∈ V) :
    Tendsto (fun n : ℕ => (#(copies R d n z) : ℝ) / n) atTop (𝓝 (contribution R d z)) := by
  obtain ⟨hp,hq⟩ := pos (hs.sound z.1) hv hl
  have h : Tendsto (fun n : ℕ => (#(starts R d n z) : ℝ) / n) atTop (𝓝 (pay R d z)) :=
    head_limit (hs.sound z.1) hp hq _
  rw [contribution,← product_formula,sum_mul]
  simp only [copies,card_sigma,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply tendsto_finsetSum
  intro x _
  simpa only [div_eq_mul_inv] using dilation (factor_pos hs x) h

theorem limit (hs : Schedule M R) (hv : Points M d V) (T : ℕ) :
    Tendsto (fun n : ℕ => (#(tickets R V d n T) : ℝ) / n) atTop
      (𝓝 (∑ z ∈ indexSet K V T, contribution R d z)) := by
  simp only [tickets,card_sigma,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply tendsto_finsetSum
  intro z hz
  simpa only [div_eq_mul_inv] using
    copy_limit hs hv z (mem_product.mp (mem_product.mp hz).2).1

theorem boost (hs : Schedule M R) (hv : Points M d V) (hf : GPFree A (d+1))
    {cost : ℕ → ℕ} {c : ℝ} (hc : ∀ n, cost n ≤ #(rest M V A n))
    (ht : Tendsto (fun n : ℕ => (cost n : ℝ) / n) atTop (𝓝 c)) (T : ℕ) :
    upperDensity A ≤ 1 - (c + ∑ z ∈ indexSet K V T, contribution R d z) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.add (limit hs hv T))
  rw [← h.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) h.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_sub_iff_add_le, ← add_div, ← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (Nat.add_le_add_left (Nat.add_le_add_right (hc n) _) _).trans
    (finite hs hv hf n T)

end MasterThesis.Simplex.Chains.Lift
