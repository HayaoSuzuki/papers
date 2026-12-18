module
public import ChapterOne.Simplex.DensityGeneralFibres
public import ChapterOne.Simplex.PackingGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product labels for arbitrary-dimensional exponent vectors.
Orient the progression so that its first step increases the product. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.PrimeSet
open Finset

variable {d X r i : ℕ} {f : ℕ → ℕ}

/-- Constancy of the signed increment in every prime coordinate.
The equality after moving negative summands to the other side uses only naturals. -/
def VectorAP (r d X : ℕ) (f : ℕ → ℕ) :=
  (∀ i ≤ d, f i ∈ grid r X) ∧ f 0 < f 1 ∧
  ∀ i < d, ∀ p ∈ r.primeFactors,
    (f (i+1)).factorization p + (f 0).factorization p =
      (f 1).factorization p + (f i).factorization p

lemma off_support (hr : 0 < r) {x p : ℕ} (h : Smooth r x)
    (hp : p ∉ r.primeFactors) : x.factorization p = 0 := by
  by_cases prime : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨e,he⟩ := h
    intro hx
    exact hp (Nat.mem_primeFactors.mpr ⟨prime,prime.dvd_of_dvd_pow (hx.trans he),hr.ne'⟩)
  exact Nat.factorization_eq_zero_of_not_prime _ prime

lemma vector_iff (hr : 0 < r) (hd : 1 ≤ d) (hg : ∀ i ≤ d, f i ∈ grid r X) :
    VectorAP r d X f ↔ ∃ q : ℝ, Allowed r q ∧ 1 < q ∧
      ∀ i < d, (f (i+1) : ℝ) = q * f i := by
  have pos (i) (h : i ≤ d) := (grid_mem.mp (hg i h)).1.1
  have sm (i) (h : i ≤ d) := (grid_mem.mp (hg i h)).2
  have p0 := pos 0 (by omega)
  have p1 := pos 1 hd
  have real0 : (0 : ℝ) < f 0 := by exact_mod_cast p0
  constructor
  · rintro ⟨_,lt,step⟩
    refine ⟨(f 1 : ℝ)/f 0,⟨f 1,f 0,sm 1 hd,sm 0 (by omega),
      (div_mul_cancel₀ _ real0.ne').symm⟩,(one_lt_div real0).mpr (by exact_mod_cast lt),?_⟩
    intro i hi
    have px := pos i hi.le
    have py := pos (i+1) hi
    have eq : f (i+1)*f 0 = f 1*f i := by
      apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
      intro p
      rw [Nat.factorization_mul py.ne' p0.ne',Nat.factorization_mul p1.ne' px.ne',
        Finsupp.add_apply,Finsupp.add_apply]
      by_cases hp : p ∈ r.primeFactors
      · exact step i hi p hp
      rw [off_support hr (sm _ hi) hp,off_support hr (sm 0 (by omega)) hp,
        off_support hr (sm 1 hd) hp,off_support hr (sm i hi.le) hp]
    rw [div_mul_eq_mul_div,eq_div_iff real0.ne']
    exact_mod_cast eq
  · rintro ⟨q,_,hq,step⟩
    have base : (f 1 : ℝ) = q*f 0 := step 0 hd
    refine ⟨hg,?_,?_⟩
    · have e : (f 0 : ℝ) < f 1 := by rw [base]; exact lt_mul_of_one_lt_left real0 hq
      exact_mod_cast e
    intro i hi p _
    have eq : f (i+1)*f 0 = f 1*f i := by
      have he : (f (i+1) : ℝ)*f 0 = f 1*(f i : ℝ) := by rw [step i hi,base]; ring
      exact_mod_cast he
    have e := congrArg (fun x : ℕ => x.factorization p) eq
    simpa only [Nat.factorization_mul (pos _ hi).ne' p0.ne',
      Nat.factorization_mul p1.ne' (pos _ hi.le).ne', Finsupp.add_apply] using e

/-- The multidimensional mixed number and the cost in the density series
have the same threshold. The first i colors have capacity one. -/
theorem mixed_tau (hr : 0 < r) (hd : 1 ≤ d) (X i : ℕ) :
    MixedForces (grid r X) (VectorAP r d X) d i ↔ i < tau r (d+1) X := by
  classical
  rw [mixedForces_iff (fun _ h => h.1)]
  constructor
  · intro h
    obtain ⟨A,free,eq⟩ := attained r X (by omega : 0 < d+1)
    rw [← eq]
    apply h
    intro f hf
    obtain ⟨q,ha,hq,step⟩ := (vector_iff hr hd hf.1).mp hf
    obtain ⟨t,ht,hm⟩ := free f q ha hq (grid_mem.mp (hf.1 0 (by omega))).1.1
      (fun j hj => step j (by omega))
    exact ⟨t,by omega,mem_filter.mpr ⟨hf.1 t (by omega),hm⟩⟩
  · intro h C hc
    let A : Set ℕ := {x | x ∈ grid r X ∧ x ∉ C}
    have free : FreeFor (Allowed r) A (d+1) := by
      intro f q ha hq _ step
      by_contra! bad
      have hg (i) (hi : i ≤ d) : f i ∈ grid r X := (bad i (by omega)).1
      obtain ⟨t,ht,hm⟩ := hc f ((vector_iff hr hd hg).mpr
        ⟨q,ha,hq,fun i hi => step i (by omega)⟩)
      exact (bad t (by omega)).2 hm
    have aux (S : Set ℕ) (sub : ∀ x ∈ grid r X, x ∉ S → x ∈ C) : cost r X S ≤ #C := by
      apply card_le_card
      intro x hx
      obtain ⟨hg,hn⟩ := mem_filter.mp hx
      exact sub x hg hn
    exact h.trans_le ((tau_le (by omega) free).trans (aux A fun x hg hn =>
      Classical.byContradiction fun h => hn ⟨hg,h⟩))

theorem mixed_threshold (hr : 0 < r) (hd : 1 ≤ d) (X i : ℕ) :
    MixedForces (grid r X) (VectorAP r d X) d i ↔
      0 < W (tau r (d+1)) i ∧ W (tau r (d+1)) i ≤ X := by
  rw [mixed_tau hr hd, W_iff (tau_mono r (by omega)) (tau_zero r (by omega))]

end MasterThesis.Simplex.PrimeSet
