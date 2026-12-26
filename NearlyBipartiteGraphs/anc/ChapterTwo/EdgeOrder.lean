module

public import ChapterTwo.RecordLoads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.EdgeOrder

/-- Mix the cut separating the common vertices with the four cuts
obtained by choosing the priority and the two relative orientations. -/
theorem two_covers {B x y h : ℝ} (split : B ≤ y+h)
    (orient : B ≤ x/4+h/2) : 5*B ≤ x+y+h+2*h := by
  linarith

theorem uncovered {B M h : ℝ} (large : 3999/100000 ≤ B)
    (cap : M ≤ 3197/20000) (cost : 5*B ≤ M + 2*h) : M/8 < h := by
  linarith

/-- A boundary vertex reverses its desired sign only on the chosen color. -/
def change (s : Bool) (c i j : Fin 3) : Bool := s ^^ (c == if s then j else i)

/-- All six ordered choices of two different colors. -/
def trials (pay : Fin 3 → Fin 3 → Bool) : Nat :=
  (pay 0 1).toNat + (pay 0 2).toNat + (pay 1 0).toNat +
    (pay 1 2).toNat + (pay 2 0).toNat + (pay 2 1).toNat

theorem flips : ∀ (s : Bool) (c : Fin 3),
    trials (fun i j => change s c i j != s) = 2 := by decide

theorem paired : ∀ (s t : Bool) (c d : Fin 3),
    trials (fun i j => change s c i j == change t d i j) =
      if c ≠ d then 2 else if s = t then 6 else 4 := by decide

theorem exterior_cut {B M a b c r t : ℝ} (total : M = a+b+c)
    (mass : t ≤ 11/500*r^2)
    (count : 6*B ≤ 2*b+2*(c-t)+6*t) : 3*B ≤ M-a+11/250*r^2 := by
  linarith

/-- a is the mass of a complete bipartite subgraph. r is the remaining
vertex mass. The last input follows from the six cuts above. -/
theorem biclique {M a r B : ℝ} (big : 3999/100000 ≤ B)
    (cap : M ≤ 3197/20000) (lo : 0 ≤ r) (hi : r ≤ 1)
    (amgm : 4*a ≤ (1-r)^2) (cost : 3*B ≤ M-a+11/250*r^2) :
    a < 33/100*M := by
  by_contra! h
  rcases le_total r (5407/10000) with hr | hr
  · linarith only [cost, cap, big, h, mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ 5407/10000+r by linarith)]
  · linarith only [cost, big, h, amgm, hr,
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hi)]

/-- A lower bound on the sum of square roots of the component sizes. -/
theorem components {l q a A : ℝ} (hq : q ≤ l) (small : a ≤ (l-q)*A)
    (large : l^2 < a+q^2) : l+q < A := by
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq), small, large]

/-- In the disjoint case the two crossing estimates force a+b ≤ L,
where p, q, l are the square roots of a, b, L respectively. -/
theorem separator {l p q A C : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (lp : p ≤ l) (lq : q ≤ l) (ac : p^2 ≤ (l-q)*A) (bc : q^2 ≤ (l-p)*C)
    (cross : 2*A*C ≤ 4*l^2) : p^2+q^2 ≤ l^2 := by
  by_contra! h
  have ha := components lq ac h
  have hb := components lp bc (by linarith)
  have hsum : l < p+q := by
    by_contra! hn
    linarith only [mul_nonneg hp hq, h, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ l+(p+q) by linarith)]
  have hpos : 0 < l := by linarith
  have hc : 0 < C := by linarith
  linarith only [cross, mul_lt_mul_of_pos_right ha hc,
    mul_lt_mul_of_pos_left hb (show 0 < l+q by linarith), mul_nonneg hp hq,
    mul_lt_mul_of_pos_left hsum hpos]

theorem majority {B M L : ℝ} (large : 3999/100000 ≤ B)
    (cap : M ≤ 3197/20000) (cut : 2*B ≤ M-L) : L < M/2 := by
  linarith

/-- The connectivity and independence estimates after omitted vertices
and prescribed successive pairs have been charged. -/
theorem successors {m L s k α κ : ℝ} (half : L < m/2)
    (indep : α < 33/100*m) (conn : m-L-s ≤ κ)
    (budget : s+k ≤ 17/100*m) : α+k < κ := by
  linarith

end MasterThesis.EdgeOrder
