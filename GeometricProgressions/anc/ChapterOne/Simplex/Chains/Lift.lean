module
public import ChapterOne.Simplex.Chains.Schedule
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Restore the small powers of both primes in every preceding pair.
All k-term edges of a given ratio have total multiplicity at least k-1
in that pair. A later edge may use any smaller total. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset

def triangle (d : ℕ) := (range d ×ˢ range d).filter fun z => z.1 + z.2 < d

abbrev Exponent (d : ℕ) := ↥(triangle d)
abbrev Code {K : ℕ} (d : ℕ) (f : Fin K) := Fin f.val → Exponent d

variable {K M d a b n : ℕ} {R : Fin K → Ratio} {f g : Fin K}

def prev (f : Fin K) (i : Fin f.val) : Fin K := ⟨i.val,i.isLt.trans f.isLt⟩

def part (r : Ratio) (z : Exponent d) := r.p^z.val.1 * r.q^z.val.2

def factor (R : Fin K → Ratio) (f : Fin K) (x : Code d f) :=
  ∏ i, part (R (prev f i)) (x i)

lemma factor_pos (hs : Schedule M R) (x : Code d f) : 0 < factor R f x := by
  apply prod_pos
  intro i _
  have hp := (hs.sound (prev f i)).hp
  have hq := hp.trans (hs.sound (prev f i)).lt
  exact mul_pos (pow_pos hp _) (pow_pos hq _)

lemma cop_part {r : Ratio} (h : a.Coprime (r.p*r.q)) (z : Exponent d) :
    a.Coprime (part r z) := by
  obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp h
  exact (h₁.pow_right _).mul_right (h₂.pow_right _)

lemma cop_factor (hs : Schedule M R) (x : Code d f) : M.Coprime (factor R f x) := by
  apply Nat.Coprime.prod_right
  intro i _
  have h := hs.sound (prev f i)
  exact cop_part (Nat.Coprime.of_dvd_left (hs.base _) (h.mp.mul_right h.mq)) _

lemma disjoint_pairs (hs : Schedule M R) (ne : f ≠ g) :
    ((R f).p*(R f).q).Coprime ((R g).p*(R g).q) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact Nat.Coprime.of_dvd_left (hs.order f g h)
      ((hs.sound g).mp.mul_right (hs.sound g).mq)
  · exact (Nat.Coprime.of_dvd_left (hs.order g f h)
      ((hs.sound f).mp.mul_right (hs.sound f).mq)).symm

lemma read_pow {p q c u v t : ℕ} (hp : 1 < p) (hc : p.Coprime c) (hq : p.Coprime q) :
    p^t ∣ p^u*q^v*c ↔ t ≤ u := by
  constructor
  · intro hd
    have h := (hc.pow_left t).dvd_of_dvd_mul_right hd
    exact (Nat.pow_dvd_pow_iff_le_right hp).mp
      (((hq.pow_right v).pow_left t).dvd_of_dvd_mul_right h)
  · intro le
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p le) _) _

/-- Read the exponents of any preceding pair directly from the scaled term. -/
lemma read (hs : Schedule M R) (x : Code d f) (hc : (R f).m.Coprime a)
    (i : Fin f.val) (t : ℕ) :
    ((R (prev f i)).p^t ∣ factor R f x*a ↔ t ≤ (x i).val.1) ∧
    ((R (prev f i)).q^t ∣ factor R f x*a ↔ t ≤ (x i).val.2) := by
  let F := fun j => part (R (prev f j)) (x j)
  let r := R (prev f i)
  have h : (r.p*r.q).Coprime ((∏ j ∈ univ.erase i, F j)*a) := by
    apply Nat.Coprime.mul_right _ (Nat.Coprime.of_dvd_left (hs.order (prev f i) f i.isLt) hc)
    apply Nat.Coprime.prod_right
    intro j hj
    apply cop_part (disjoint_pairs hs ?_)
    exact fun e => (mem_erase.mp hj).1 (Fin.ext (congrArg (fun z : Fin K => z.val) e.symm))
  obtain ⟨hp,hq⟩ := Nat.coprime_mul_iff_left.mp h
  have big := hs.nonunit (prev f i)
  have hr := hs.sound (prev f i)
  rw [show factor R f x = F i * ∏ j ∈ univ.erase i, F j from
    (mul_prod_erase univ F (mem_univ i)).symm, mul_assoc]
  refine ⟨read_pow big hp hr.cop,?_⟩
  unfold F part
  rw [mul_comm ((R (prev f i)).p ^ _)]
  exact read_pow (big.trans hr.lt) hq hr.cop.symm

lemma recover (hs : Schedule M R) {x y : Code d f}
    (ha : (R f).m.Coprime a) (hb : (R f).m.Coprime b)
    (e : factor R f x*a = factor R f y*b) : x = y ∧ a = b := by
  have xy : x = y := by
    funext i
    apply Subtype.ext
    apply Prod.ext
    · have h (t : ℕ) : t ≤ (x i).val.1 ↔ t ≤ (y i).val.1 := by
        rw [← (read hs x ha i t).1,e,(read hs y hb i t).1]
      exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
    · have h (t : ℕ) : t ≤ (x i).val.2 ↔ t ≤ (y i).val.2 := by
        rw [← (read hs x ha i t).2,e,(read hs y hb i t).2]
      exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
  subst y
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (factor_pos hs x) e⟩

lemma excludes (hs : Schedule M R) (fg : f < g) (y : Code d g)
    (hb : (R g).m.Coprime b) (i : ℕ) :
    ¬ (R f).p^(d-i)*(R f).q^i ∣ factor R g y*b := by
  intro h
  let j : Fin g.val := ⟨f.val,fg⟩
  have h₁ := (read hs y hb j (d-i)).1.mp ((dvd_mul_right _ _).trans h)
  have h₂ := (read hs y hb j i).2.mp ((dvd_mul_left _ _).trans h)
  have := (mem_filter.mp (y j).property).2
  omega

def multiplier (R : Fin K → Ratio) (d : ℕ) (f : Fin K) : ℝ :=
  ∏ i : Fin f.val, ∑ z : Exponent d, (1:ℝ) / (part (R (prev f i)) z : ℝ)

theorem product_formula (R : Fin K → Ratio) (d : ℕ) (f : Fin K) :
    (∑ x : Code d f, (1:ℝ) / (factor R f x : ℝ)) = multiplier R d f := by
  unfold multiplier
  rw [Fintype.prod_sum]
  simp only [factor,Nat.cast_prod,prod_div_distrib,prod_const_one]

end MasterThesis.Simplex.Chains.Lift
