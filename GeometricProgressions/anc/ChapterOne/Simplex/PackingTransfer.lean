module

public import ChapterOne.Simplex.Packing
public import ChapterOne.Section1_3.«1_4».Counting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Density
open scoped Classical

theorem seed_decomp {w : ℕ} (hw : 0 < w) :
    ∃ u x y : ℕ, 0 < u ∧ Nat.Coprime 6 u ∧ w = u * (2^x * 3^y) := by
  obtain ⟨x,v,hv,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hw.ne' 2 (by decide)
  have hv0 : v ≠ 0 := fun h => hv (h ▸ dvd_zero _)
  obtain ⟨y,u,hu,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv0 3 (by decide)
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr hv
  rw [f] at h2
  refine ⟨u,x,y,Nat.pos_of_ne_zero hu0,Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_mul_iff_right.mp h2).2, Nat.prime_three.coprime_iff_not_dvd.mpr hu⟩,?_⟩
  rw [e,f]
  ac_rfl

private lemma exponents {u : ℕ} (hu : Nat.Coprime 6 u) (x y : ℕ) :
    (u * (2^x * 3^y)).factorization 2 = x ∧
    (u * (2^x * 3^y)).factorization 3 = y := by
  have hu0 : u ≠ 0 := by rintro rfl; exact absurd hu (by decide)
  have h2 := Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 6) hu))
  have h3 := Nat.factorization_eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left (by decide : 3 ∣ 6) hu))
  rw [Nat.factorization_mul hu0 (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp [h2, h3]

theorem seed_unique {u v x y i j : ℕ} (hu : Nat.Coprime 6 u) (hv : Nat.Coprime 6 v)
    (e : u * (2^x * 3^y) = v * (2^i * 3^j)) : u = v ∧ x = i ∧ y = j := by
  obtain ⟨hx,hy⟩ := exponents hu x y
  rw [e, (exponents hv i j).1] at hx
  rw [e, (exponents hv i j).2] at hy
  subst i j
  exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) e,rfl,rfl⟩

/-- Missing vertices of the simplex with seed u. -/
def gaps (A : Set ℕ) (N u : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun z => u * (2^z.1 * 3^z.2) ∈ holes A N

variable {A : Set ℕ} {N u d : ℕ}

lemma mem_gaps {x y : ℕ} (hu : 0 < u) :
    (x,y) ∈ gaps A N u ↔ u * (2^x * 3^y) ∈ holes A N := by
  rw [gaps, mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hxy : 2^x * 3^y ≤ N :=
    (Nat.le_mul_of_pos_left _ hu).trans (mem_Ioc.mp (mem_filter.mp h).1).2
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_two_pow_self.trans_le
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans hxy)),
    mem_range.mpr ((Nat.lt_pow_self (by decide : 1 < 3)).trans_le
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hxy))⟩

theorem holes_eq_sum (A : Set ℕ) (N : ℕ) :
    #(holes A N) = ∑ u ∈ seeds 6 0 N, #(gaps A N u) := by
  rw [← card_sigma]
  symm
  apply card_bij (fun z _ => z.1 * (2^z.2.1 * 3^z.2.2))
  · intro z hz
    exact (mem_filter.mp (mem_sigma.mp hz).2).2
  · rintro ⟨u,x,y⟩ hu ⟨v,i,j⟩ hv e
    obtain ⟨rfl,rfl,rfl⟩ := seed_unique (mem_filter.mp (mem_sigma.mp hu).1).2
      (mem_filter.mp (mem_sigma.mp hv).1).2 e
    rfl
  · intro w hw
    obtain ⟨hw0,hwN⟩ := mem_Ioc.mp (mem_filter.mp hw).1
    obtain ⟨u,x,y,hu,hc,rfl⟩ := seed_decomp hw0
    have huN := (Nat.le_mul_of_pos_right _ (by positivity)).trans hwN
    exact ⟨⟨u,x,y⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu,huN⟩,hc⟩,
      (mem_gaps hu).mpr hw⟩,rfl⟩

/-- For this direction the two integer ratios alone suffice. -/
def AvoidsAxes (A : Set ℕ) (d : ℕ) : Prop :=
  ∀ a r : ℕ, 0 < a → (r = 2 ∨ r = 3) → ∃ t ≤ d, a * r^t ∉ A

lemma avoidsAxes_of_free (hf : GPFree A (d+1)) : AvoidsAxes A d := by
  intro a r ha hr
  have hr1 : 1 < r := by omega
  obtain ⟨t,ht,h⟩ := hf (fun i => a * r^i) r (by exact_mod_cast hr1)
    (by simpa) (by
      intro i _
      push_cast
      rw [pow_succ]
      ring)
  exact ⟨t,Nat.le_of_lt_succ ht,h⟩

lemma axes_gaps (hf : AvoidsAxes A d) (hu : 0 < u) (N : ℕ) :
    Axes d (N/u) (gaps A N u) := by
  have miss {x y : ℕ} (hw : 2^x * 3^y ≤ N/u) (hm : u * (2^x * 3^y) ∉ A) :
      (x,y) ∈ gaps A N u := by
    apply (mem_gaps hu).mpr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by positivity, by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hw⟩,hm⟩
  constructor
  · intro i j h
    obtain ⟨t,ht,hm⟩ := hf (u * (2^i * 3^j)) 2 (by positivity) (Or.inl rfl)
    refine ⟨t,ht,miss ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : i+t ≤ d+i))).trans h) ?_⟩
    rwa [pow_add, show u * (2^i * 2^t * 3^j) = u * (2^i * 3^j) * 2^t by ac_rfl]
  · intro i j h
    obtain ⟨t,ht,hm⟩ := hf (u * (2^i * 3^j)) 3 (by positivity) (Or.inr rfl)
    refine ⟨t,ht,miss ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega : j+t ≤ d+j))).trans h) ?_⟩
    rwa [pow_add, ← Nat.mul_assoc (2^i), ← Nat.mul_assoc u]

theorem packing_holes_axes {B : ℕ} (hd : 2 ≤ d)
    (lo : 2^d * 3^B ≤ 3^d) (hi : 3^d < 2^d * 3^(B+1))
    (hf : AvoidsAxes A d) (N : ℕ) :
    ∑ u ∈ seeds 6 0 N, F d B (N/u) ≤ #(holes A N) := by
  rw [holes_eq_sum]
  apply sum_le_sum
  intro u hu
  obtain ⟨n,b,hw⟩ := width_exists d (N/u)
  rw [count_eq hd lo hi hw]
  exact axes_lower hw (axes_gaps hf (mem_Ioc.mp (mem_filter.mp hu).1).1 N)

theorem packing_holes {d B : ℕ} (hd : 2 ≤ d)
    (lo : 2^d * 3^B ≤ 3^d) (hi : 3^d < 2^d * 3^(B+1))
    {A : Set ℕ} (hf : GPFree A (d+1)) (N : ℕ) :
    ∑ u ∈ seeds 6 0 N, F d B (N/u) ≤ #(holes A N) :=
  packing_holes_axes hd lo hi (avoidsAxes_of_free hf) N

end MasterThesis.Simplex
