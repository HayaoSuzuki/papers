module

public import ChapterTwo.InducedMatching
public import ChapterTwo.RemotePentagon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.RemoteBounds

open Finset PentagonProfiles

theorem certificate {J D C : ℝ}
    (a : 5000 - 10^12*J < 0) (b : 1000 + 10^7*D*C - 10^12*J < 0) :
    5/10^9 < J ∧ D*C/10^5 + 1/10^9 < J :=
  ⟨by linarith only [a], by linarith only [b]⟩

theorem fraction {J D C : ℝ} (hp : 0 < D*C) (h : D*C/10^5 + 1/10^9 < J) :
    1/10^5 < J/(D*C) := by
  rw [lt_div_iff₀ hp]
  linarith only [h]

theorem copies {J n : ℝ} (h : 5/10^9 < J) (hn : 0 < n) :
    n^7/(4*10^9) < J*n^7/20 := by
  linarith only [mul_lt_mul_of_pos_right h (pow_pos hn 7)]

/-- Add every free pair between the two indicated neighborhoods. -/
def Free {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬G.Adj x y ∧ ∀ z, G.Adj x z → ¬G.Adj y z

def Extra {V : Type*} (G : SimpleGraph V) (a b x y : V) : Prop :=
  G.Adj a x ∧ G.Adj b y ∧ Free G x y

def enlarged {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ Extra G a b x y ∨ Extra G a b y x
  symm := by
    constructor
    rintro _ _ (e|e|e)
    · exact .inl e.symm
    · exact .inr (.inr e)
    · exact .inr (.inl e)
  loopless := ⟨by
    rintro _ (e|e|e)
    · exact e.ne rfl
    · exact e.2.2.1 rfl
    · exact e.2.2.1 rfl⟩

variable {V : Type*} {G : SimpleGraph V} {a b x y z : V}

theorem safe (tf : TriangleFree G) (a b : V) : TriangleFree (enlarged G a b) := by
  have right {u v : V} (e : Extra G a b u v) : ¬G.Adj a v :=
    fun f => e.2.2.2.2 a e.1.symm f.symm
  have left {u v : V} (e : Extra G a b u v) : ¬G.Adj b u :=
    fun f => e.2.2.2.2 b f.symm e.2.1.symm
  have one {u v w : V} (e : Extra G a b u v)
      (g : (enlarged G a b).Adj u w) (h : (enlarged G a b).Adj v w) : False := by
    rcases g with g|g|g <;> rcases h with h|h|h
    · exact e.2.2.2.2 w g h
    · exact right e h.1
    · exact tf e.1 g h.1
    · exact tf e.2.1 h g.2.1
    · exact right e h.1
    · exact right g h.1
    all_goals exact left e g.2.1
  intro x y z xy yz xz
  rcases xy with p|p|p
  · rcases yz with q|q|q
    · rcases xz with r|r|r
      · exact tf p q r
      · exact one r (.inl p) (.inl q.symm)
      · exact one r (.inl q.symm) (.inl p)
    · exact one q (.inl p.symm) xz.symm
    · exact one q xz.symm (.inl p.symm)
  · exact one p xz yz
  · exact one p yz xz

theorem extensions {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) :
    d^2*r^2/8 ≤ d*(d+r)^3/54 := by
  have a : 0 ≤ d*(2*d-r)^2*(d+4*r) := by positivity
  linarith only [a]

theorem taylor {d D : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hD : 0 ≤ D) (hD' : D ≤ 1) :
    (1-d)^4 ≤ (1-D)^4 - 4*(1-D)^3*(d-D) + 6*(d-D)^2 := by
  have a : 0 ≤ 4*d + 8*D - d^2 - 2*d*D - 3*D^2 := by nlinarith
  linarith only [mul_nonneg (sq_nonneg (d-D)) a]

theorem fourth {ι : Type*} (s : Finset ι) (p d : ι → ℝ) (D : ℝ)
    (mass : ∑ i ∈ s, p i = 1) (np : ∀ i ∈ s, 0 ≤ p i)
    (bounded : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1)
    (avg : ∑ i ∈ s, p i*d i = D) (lo : 2486/10000 ≤ D) (hi : D ≤ 1)
    (var : ∑ i ∈ s, p i*(d i-D)^2 < 6/1000) :
    ∑ i ∈ s, p i*(1-d i)^4 < 36/100 := by
  have h := Finset.sum_le_sum (s := s) fun i m =>
    mul_le_mul_of_nonneg_left (taylor (bounded i m).1 (bounded i m).2
      (by linarith only [lo] : 0 ≤ D) hi) (np i m)
  have rearrange (i : ι) :
      p i*((1-D)^4-4*(1-D)^3*(d i-D)+6*(d i-D)^2) =
        p i*(1-D)^4-4*(1-D)^3*(p i*d i - p i*D)+6*(p i*(d i-D)^2) := by ring
  simp only [rearrange, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    mass, avg, one_mul, sub_self, mul_zero, sub_zero] at h
  have cap := pow_le_pow_left₀ (sub_nonneg.mpr hi)
    (show 1-D ≤ 7514/10000 by linarith only [lo]) 4
  linarith only [h, var, cap]

theorem addable {J J' L W : ℝ} (h : 5/10^9 < J) (nl : 0 ≤ L) (hw : W ≤ 36/100)
    (bound : J-J' ≤ 10*L/54*W) :
    5/10^9-L/15 < J' ∧ (J' = 0 → 75/10^9 < L) := by
  have lim := mul_le_mul_of_nonneg_left hw nl
  constructor
  · linarith only [lim, bound, h]
  · intro hz
    linarith only [hz, lim, bound, h]

end MasterThesis.RemoteBounds
