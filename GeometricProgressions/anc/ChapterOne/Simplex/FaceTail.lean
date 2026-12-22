module
public import ChapterOne.Simplex.PropagationLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A lower bound growing by at most b per dilation can be strengthened
by every face threshold after the first b. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation
open Finset Filter Topology Density
variable {p M k b : ℕ} {f : ℕ → ℕ}

def excess (M k b x : ℕ) := PrimeSet.tau M k x - b

lemma excess_lower (M b : ℕ) (hk : 0 < k) : Lower M k (excess M k b) :=
  ⟨fun _ _ h => Nat.sub_le_sub_right (PrimeSet.tau_mono M hk h) _, fun _ => Nat.sub_le _ _⟩

theorem excess_eq (hm : 1 < M) (hk : 0 < k) (b : ℕ) :
    series (excess M k b) = ∑' i, 1 / (W (PrimeSet.tau M k) (i+b) : ℝ) := by
  have h0 : excess M k b 0 = 0 := by simp [excess,PrimeSet.tau_zero M hk]
  have he (i) : W (excess M k b) i = W (PrimeSet.tau M k) (i+b) := by
    have hw := W_iff (excess_lower M b hk).mono h0 i
    have iff (x) : 0 < W (excess M k b) i ∧ W (excess M k b) i ≤ x ↔
        W (PrimeSet.tau M k) (i+b) ≤ x := by
      rw [hw,PrimeSet.W_le_iff hm hk,excess]
      omega
    have h := (iff _).mpr le_rfl
    exact h.2.antisymm ((iff _).mp ⟨h.1,le_rfl⟩)
  simp only [series,he]

theorem excess_pos (hm : 1 < M) (hk : 0 < k) (b : ℕ) :
    0 < series (excess M k b) := by
  rw [excess_eq hm hk]
  have h := PrimeSet.summable_reciprocals (Nat.zero_lt_of_lt hm) hk
  apply ((summable_nat_add_iff b).mpr h).tsum_pos (fun i => by positivity) 0
  exact one_div_pos.mpr (by exact_mod_cast PrimeSet.W_pos hm hk (0+b))

/-- The growth restriction is needed only where the face forces more
than b hits. Below that point the comparison uses f itself. -/
def spliceFace (p M k b : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  if PrimeSet.tau M k x ≤ b then f x else PrimeSet.tau (p*M) k x

theorem face_tail_splice (hp : p.Prime) (hm : 0 < M) (hc : p.Coprime M) (hk : 0 < k)
    (hf : Lower (p*M) k f) (growth : ∀ x, b < PrimeSet.tau M k x → f x ≤ f (x/p) + b) :
    Lower (p*M) k (spliceFace p M k b f) ∧
    (1-1/(p:ℝ)) * series f + series (excess M k b) ≤
      (1-1/(p:ℝ)) * series (spliceFace p M k b f) := by
  let g x := if PrimeSet.tau M k x ≤ b then f x else PrimeSet.tau (p*M) k x
  have hg : Lower (p*M) k g := by
    constructor
    · intro x y hxy
      have := PrimeSet.tau_mono M hk hxy
      unfold g
      split_ifs
      · exact hf.mono hxy
      · exact (hf.le _).trans (PrimeSet.tau_mono _ hk hxy)
      · omega
      · exact PrimeSet.tau_mono _ hk hxy
    · intro x
      unfold g
      split
      · exact hf.le _
      · exact le_rfl
  have step (x) : f x + g (x/p) + excess M k b x ≤ g x + f (x/p) := by
    unfold excess
    by_cases h : PrimeSet.tau M k x ≤ b
    · have hy := (PrimeSet.tau_mono M hk (Nat.div_le_self x p)).trans h
      simp [g,h,hy,Nat.sub_eq_zero_of_le h]
    · have ht := PrimeSet.split_cost hp hc hk x
      have hg' := hg.le (x/p)
      have := growth x (by omega)
      rw [show g x = PrimeSet.tau (p*M) k x from ite_eq_right h]
      omega
  have hr := Nat.mul_pos hp.pos hm
  have h0 {u : ℕ → ℕ} (hu : Lower (p*M) k u) : u 0 = 0 :=
    Nat.eq_zero_of_le_zero ((hu.le 0).trans_eq (PrimeSet.tau_zero _ hk))
  have a := hf.mean hk hr (dvd_refl _)
  have c := hg.mean hk hr (dvd_refl _)
  have e := (excess_lower M b hk).mean hk hr (dvd_mul_left M p)
  unfold Mean at a c e
  have h := le_of_tendsto_of_tendsto' ((a.add (Chains.Lift.dilation hp.pos c)).add e)
    (c.add (Chains.Lift.dilation hp.pos a)) (by
      intro n
      simp only [← add_div, ← Nat.cast_add]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      rw [scale_total (h0 hg),scale_total (h0 hf)]
      unfold total
      rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      exact sum_le_sum (fun x _ => step (n/x)))
  refine ⟨hg,?_⟩
  change _ ≤ (1-1/(p:ℝ)) * series g
  apply le_of_mul_le_mul_left _ (weight_pos hr)
  linarith only [h]

/-- Only the growth of the original lower bound is constrained. It need
not be sharp at any argument, and the excess is strictly positive. -/
theorem face_tail (hp : p.Prime) (hm : 0 < M) (hc : p.Coprime M) (hk : 0 < k)
    (hf : Lower (p*M) k f) (growth : ∀ x, f x ≤ f (x/p) + b) :
    (1-1/(p:ℝ)) * series f + series (excess M k b) ≤
      (1-1/(p:ℝ)) * series (PrimeSet.tau (p*M) k) := by
  obtain ⟨hg,h⟩ := face_tail_splice hp hm hc hk hf (fun x _ => growth x)
  have hr := Nat.mul_pos hp.pos hm
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact le_trans h (mul_le_mul_of_nonneg_left (upper hr hk hg)
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hp'.le
      |>.trans (by norm_num))))

end MasterThesis.Simplex.Propagation
