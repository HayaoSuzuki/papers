module
public import ChapterOne.Simplex.Propagation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The finite correction is repeated with total factor p/(p-1). -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation
open Finset Filter Topology Density SmoothProof
variable {M k p R t : ℕ} {f : ℕ → ℕ} {K L : List ℕ}

lemma scale_total (h0 : f 0 = 0) (R n p : ℕ) :
    total R f (n/p) = ∑ a ∈ seeds R 0 n, f (n/a/p) := by
  unfold total
  simp_rw [Nat.div_div_eq_div_mul,show ∀ a : ℕ, p * a = a * p from Nat.mul_comm p]
  apply sum_subset
  · intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans (Nat.div_le_self _ _)⟩,hc⟩
  · intro a ha hn
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    have gt : n/p < a := lt_of_not_ge fun le =>
      hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1,le⟩,hc⟩)
    rw [Nat.mul_comm a p,← Nat.div_div_eq_div_mul,Nat.div_eq_of_lt gt,h0]

lemma positive_removed (hp : 0 < p) (a : ∀ x ∈ K, 0 < x) (b : ∀ x ∈ L, 0 < x) :
    ∀ x ∈ removed p t K L, 0 < x := by
  intro x hx
  rcases List.mem_append.mp (List.mem_filter.mp hx).1 with h|h
  · exact a x h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact Nat.mul_pos hp (b y hy)

def gain (p t : ℕ) (K L : List ℕ) : ℚ := value L - value (removed p t K L)

/-- A table may replace a prefix at every scale. Only agreement below t
and the number of removed entries are required. -/
theorem propagate (hp : p.Prime) (hm : 0 < M) (hc : p.Coprime M) (hk : 0 < k)
    (hf : Lower M k f) (fit : ∀ x ≤ t, f x = cost K x) (hl : Lower (p*M) k (cost L))
    (a : ∀ x ∈ K, 0 < x) (b : ∀ x ∈ L, 0 < x)
    (balance : L.length = cost K t + cost L (t/p)) :
    series f + gain p t K L ≤ (1 - 1/(p:ℝ)) * series (splice (p*M) k t L) := by
  let g := splice (p*M) k t L
  have hg : Lower (p*M) k g := splice_lower hk hl
  have hr := Nat.mul_pos hp.pos hm
  have h₀ : g 0 = 0 := Nat.eq_zero_of_le_zero ((hg.le 0).trans_eq (PrimeSet.tau_zero _ hk))
  have u := hf.mean hk hr (dvd_mul_left M p)
  have v := hg.mean hk hr (dvd_refl _)
  have w := table_mean hr b
  have z := table_mean hr (positive_removed (t := t) hp.pos a b)
  unfold Mean at u v w z
  have h := le_of_tendsto_of_tendsto' ((u.add (Chains.Lift.dilation hp.pos v)).add w)
    (v.add z) (by
      intro n
      simp only [← add_div, ← Nat.cast_add]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      rw [scale_total h₀]
      unfold total
      rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      exact sum_le_sum (fun a _ => pointwise hp hc hk hf fit hl balance (n/a)))
  apply le_of_mul_le_mul_left _ (weight_pos hr)
  rw [gain,Rat.cast_sub]
  change weight (p*M) * _ ≤ weight (p*M) * ((1 - 1/(p:ℝ)) * series g)
  linarith only [h]

end MasterThesis.Simplex.Propagation
