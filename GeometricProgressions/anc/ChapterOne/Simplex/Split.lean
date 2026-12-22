module
public import ChapterOne.Simplex.DensityGeneralFormula
public import ChapterOne.Simplex.OnePrime
import Mathlib.Tactic.Ring

/-! Split a smooth grid into the multiples of p and the face with exponent zero. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.PrimeSet
open Finset

variable {p M k : ℕ}

theorem split_cost (hp : p.Prime) (hc : p.Coprime M) (hk : 0 < k) (X : ℕ) :
    tau (p*M) k (X/p) + tau M k X ≤ tau (p*M) k X := by
  classical
  obtain ⟨A,hf,he⟩ := attained (p*M) X hk
  have lift {x} : Smooth M x → Smooth (p*M) x := by
    rintro ⟨e,h⟩
    exact ⟨e,h.trans (pow_dvd_pow_of_dvd (dvd_mul_left M p) e)⟩
  have h₁ : FreeFor (Allowed (p*M)) {x | p*x ∈ A} k := by
    intro u q hq hq' h₀ hu
    exact hf (fun i => p*u i) q hq hq' (Nat.mul_pos hp.pos h₀) (by
      intro i hi
      push_cast
      rw [hu i hi]
      ring)
  have h₂ : FreeFor (Allowed M) A k := by
    rintro u q ⟨a,b,ha,hb,eq⟩
    exact hf u q ⟨a,b,lift ha,lift hb,eq⟩
  let S := (grid (p*M) (X/p)).filter fun x => p*x ∉ A
  let T := (grid M X).filter fun x => x ∉ A
  have disj : Disjoint (S.image (p*·)) T := by
    refine disjoint_left.mpr ?_
    intro x hx ht
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨e,h⟩ := (grid_mem.mp (mem_filter.mp ht).1).2
    exact hp.coprime_iff_not_dvd.mp hc (hp.dvd_of_dvd_pow ((dvd_mul_right p y).trans h))
  rw [← he]
  refine (Nat.add_le_add (tau_le hk h₁) (tau_le hk h₂)).trans ?_
  change #S + #T ≤ _
  rw [← card_image_of_injective S (mul_right_injective₀ hp.ne_zero), ← card_union_of_disjoint disj]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hmiss⟩ := mem_filter.mp hy
    obtain ⟨⟨hl,hu⟩,e,he⟩ := grid_mem.mp hy
    exact mem_filter.mpr ⟨grid_mem.mpr ⟨⟨Nat.mul_pos hp.pos hl, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hu⟩,
      e+1, by rw [pow_succ']; exact Nat.mul_dvd_mul (dvd_mul_right p M) he⟩,hmiss⟩
  · obtain ⟨hx,hmiss⟩ := mem_filter.mp hx
    obtain ⟨hb,hs⟩ := grid_mem.mp hx
    exact mem_filter.mpr ⟨grid_mem.mpr ⟨hb,lift hs⟩,hmiss⟩

theorem split_threshold (hp : p.Prime) (hm : 1 < M) (hc : p.Coprime M) (hk : 0 < k)
    (i j : ℕ) : W (tau (p*M) k) (i+j+1) ≤
      max (p * W (tau (p*M) k) i) (W (tau M k) j) := by
  have h : 1 < p*M := hm.trans_le (Nat.le_mul_of_pos_left M hp.pos)
  let X := max (p * W (tau (p*M) k) i) (W (tau M k) j)
  have a := (W_le_iff h hk i (X/p)).mp ((Nat.le_div_iff_mul_le hp.pos).mpr
    (by rw [mul_comm]; exact le_max_left _ _))
  have b := (W_le_iff hm hk j X).mp (le_max_right _ _)
  apply (W_le_iff h hk _ X).mpr
  have := split_cost hp hc hk X
  omega

end MasterThesis.Simplex.PrimeSet
