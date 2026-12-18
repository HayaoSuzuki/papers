module
public import ChapterOne.Section1_3.«1_4».Counting
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Positivity

/-! For a positive M the allowed prime support consists of the primes dividing M.
Taking the product of a finite set of primes realizes any finite support. -/
@[expose] public section
noncomputable section
namespace MasterThesis.PrimeSupport
open Finset Filter Topology Density

/-- Positive rational ratios are represented by numerator and denominator.
For positive inputs this predicate means all prime factors divide M. -/
def Smooth (M u : ℕ) := ∀ p : ℕ, p.Prime → p ∣ u → p ∣ M

/-- The progression has length d+1 and ratio v/u. -/
def Restricted (M d : ℕ) (B : Set ℕ) :=
  ∀ a u v : ℕ, 0 < a → 0 < u → u < v → Smooth M u → Smooth M v →
    ∃ i ≤ d, u^(d-i)*v^i*a ∉ B

def Free (M d : ℕ) (B : Finset ℕ) := Restricted M d B

/-- Finite maximum for the problem on primes dividing M. -/
def maximum (M d n : ℕ) : ℕ := by
  classical
  exact (((Ioc 0 n).powerset).filter (Free M d)).sup card

variable {M d n i a u v : ℕ} {A : Set ℕ}

lemma restrict (M : ℕ) (hf : GPFree A (d+1)) : Restricted M d A :=
  fun _ _ _ ha hu hv _ _ => missingRatio hf ha hu hv

/-- A pair of primes outside the support with a nonempty interval of starts. -/
structure Outside (M : ℕ) where
  p : ℕ
  q : ℕ
  hp : p.Prime
  hq : q.Prime
  lt : p < q
  gap : q < 2*p
  cp : M.Coprime p
  cq : M.Coprime q

def starts {M : ℕ} (w : Outside M) (d n : ℕ) := seeds (M*w.p) (n / (2*w.p)^d) (n / w.q^d)

def ceiling (M d : ℕ) := limsup (fun n : ℕ => (maximum M d n : ℝ) / n) atTop

def saving (w : Outside M) (d : ℕ) := mass (M*w.p) d w.q (2*w.p)

/-- The comparison uses the limsup, so no convergence assumption is needed. -/
lemma comparison_of_limit (c g₀ : ℕ → ℕ) {δ : ℝ}
    (limit : Tendsto (fun n : ℕ => (g₀ n : ℝ) / n) atTop (𝓝 δ))
    (hc : ∀ n, c n + g₀ n ≤ maximum M d n) :
    limsup (fun n : ℕ => (c n : ℝ) / n) atTop + δ ≤ ceiling M d := by
  classical
  let f (n : ℕ) := (c n : ℝ) / n
  let g (n : ℕ) := (g₀ n : ℝ) / n
  let h (n : ℕ) := (maximum M d n : ℝ) / n
  have hg : Tendsto g atTop (𝓝 δ) := limit
  have le : f + g ≤ᶠ[atTop] h := by
    filter_upwards with n
    simp only [Pi.add_apply, f, g, h, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hc n
  have hh : IsBoundedUnder (· ≤ ·) atTop h := by
    refine ⟨1, ?_⟩
    change ∀ᶠ n in atTop, h n ≤ 1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hm' : maximum M d n ≤ n := by
      unfold maximum
      apply Finset.sup_le
      intro B hB
      have hb := card_le_card (mem_powerset.mp (mem_filter.mp hB).1)
      simpa using hb
    exact (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hm')
  have ub : IsBoundedUnder (· ≤ ·) atTop f := by
    obtain ⟨x,hx⟩ := hh
    change ∀ᶠ n in atTop, h n ≤ x at hx
    refine ⟨x, ?_⟩
    change ∀ᶠ n in atTop, f n ≤ x
    filter_upwards [le, hx] with n hn hx'
    exact (le_add_of_nonneg_right (by unfold g; positivity : 0 ≤ g n)).trans (hn.trans hx')
  have lb := isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ)) atTop
    (Eventually.of_forall fun n => by unfold f; positivity : ∀ᶠ n in atTop, 0 ≤ f n)
  change limsup f atTop + δ ≤ limsup h atTop
  rw [← hg.liminf_eq]
  refine (le_limsup_add ub lb hg.isBoundedUnder_le hg.isBoundedUnder_ge).trans ?_
  refine limsup_le_limsup le ?_ hh
  refine isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ)) atTop ?_
  filter_upwards with n
  simp only [Pi.add_apply, f, g]
  positivity

end MasterThesis.PrimeSupport
