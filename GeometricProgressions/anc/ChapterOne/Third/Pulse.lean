module
public import ChapterOne.Third.Recurrence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The extra cost decomposes into one clipped interval and a
geometric sequence of full intervals at each ternary scale. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

open Propagation
local notation "f" => F d (index d)
local notation "t" => pivot d
local notation "Z" => second d
local notation "m" => slot d
local notation "L" => level d (index d)

lemma dyadic (h : index d < i) : L (i+1) = 2 * L i := by
  rw [level,level,ite_eq_right (by omega),ite_eq_right (by omega),
    show i+1-(index d+1) = i-(index d+1)+1 by omega,pow_succ',mul_assoc]

lemma tail_start (hd : 10 ≤ d) : index d < m-1 := by
  have h : 12 * 3^d ≤ (4:ℕ)^d := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ d _ ih => rw [pow_succ,pow_succ]; omega
  have z : 4^d ≤ Z := by
    rw [second,show (4:ℕ)^d=2^(2*d) by rw [pow_mul]; rfl]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have u : L (index d+1) = T d (index d) := by
    rw [level,ite_eq_right (by omega),Nat.sub_self,pow_zero,one_mul]
  have b : 3 * T d (index d) < Z := by
    have e : 2^(d+1)*3^(index d) ≤ 2*3^d := by
      rw [pow_succ',mul_assoc]
      exact Nat.mul_le_mul_left _ (index_spec d).1
    have := Nat.pow_pos (by decide : 0 < 3) (n := d)
    unfold T
    omega
  have : index d+1 < m := (level_le_iff _ _ _ _).mp (by rw [u]; omega)
  omega

lemma phase (hd : 10 ≤ d) : Z ≤ 3*t ∧ 3*t < 2*Z := by
  have h := tail_start hd
  have e := (level_le_iff d (index d) ((Z-1)/3) (m-1)).mpr (by change m-1 < m; omega)
  have u := dyadic h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at u
  have := pivot_bounds d
  unfold pivot at *
  omega

lemma double_F (hd : 10 ≤ d) (h : 2*t ≤ X) : f X = f (X/2)+1 := by
  have lo : m < f (X/2) := (level_le_iff _ _ _ _).mp
    (by change t ≤ X/2; omega)
  have a := tail_start hd
  have e := (level_le_iff d (index d) (X/2) (f (X/2)-1)).mpr (by omega)
  have b := dyadic (show index d < f (X/2)-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ f (X/2))] at b
  have := (level_le_iff d (index d) X (f (X/2))).mp (by omega)
  have := grid_growth d (index d) X
  omega

def pulse (d x : ℕ) := if 3*pivot d ≤ x then 2 + F d (index d) (x/3) - F d (index d) x else 0
def clip (d : ℕ) := max (second d) (2*pivot d)
def step (a x : ℕ) := if a ≤ x then 1 else 0
def extra (d x : ℕ) := G d x - F d (index d) x

lemma below (hd : 10 ≤ d) (lo : Z ≤ X) (hi : X < 3*t) :
    f (X/3) = m ∧ f X = m+1+step (2*t) X := by
  have := phase hd
  have h := tail_start hd
  have prev := dyadic h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at prev
  have next := dyadic (show index d < m by omega)
  have again := dyadic (show index d < m+1 by omega)
  have := level_le_iff d (index d) (X/3) (m-1)
  have := level_le_iff d (index d) (X/3) m
  have := level_le_iff d (index d) X m
  have := level_le_iff d (index d) X (m+1)
  have := level_le_iff d (index d) X (m+1+1)
  unfold step pivot at *
  split <;> omega

lemma decompose (hd : 10 ≤ d) (x : ℕ) :
    extra d x + step (clip d) x = extra d (x/3) + pulse d x + step Z x := by
  have h := phase hd
  have := G_base (by omega : 2 ≤ d) x
  have := G_base (by omega : 2 ≤ d) (x/3)
  have := grid_growth d (index d) x
  have := grid_growth d (index d) (x/2)
  have := (grid_lower_cost (by omega : 2 ≤ d)).mono (show x/2/2 ≤ x/3 by omega)
  unfold extra step pulse clip
  rw [G]
  by_cases lo : Z ≤ x
  · rw [dite_eq_left lo]
    by_cases hi : x < 3*t
    · have := below hd lo hi
      unfold step at *
      split_ifs at * <;> omega
    split_ifs <;> omega
  rw [dite_eq_right lo,G,dite_eq_right (by omega : ¬Z ≤ x/3)]
  split_ifs <;> omega

lemma repeat_pulse (hd : 10 ≤ d) (x : ℕ) :
    pulse d x + step (4*t) x = pulse d (x/2) + step (3*t) x := by
  unfold pulse step
  by_cases big : 6*t ≤ x
  · rw [double_F hd (by omega : 2*t ≤ x),double_F hd (by omega : 2*t ≤ x/3),
      show x/3/2=x/2/3 by omega]
    split_ifs <;> omega
  by_cases mid : 3*t ≤ x
  · have h := tail_start hd
    have next := dyadic (show index d < m by omega)
    have again := dyadic (show index d < m+1 by omega)
    have last := dyadic (show index d < m+1+1 by omega)
    have := level_le_iff d (index d) (x/3) m
    have := level_le_iff d (index d) (x/3) (m+1)
    have := level_le_iff d (index d) x (m+1)
    have := level_le_iff d (index d) x (m+1+1)
    have := level_le_iff d (index d) x (m+1+1+1)
    unfold pivot at *
    split_ifs <;> omega
  split_ifs <;> omega

end MasterThesis.Simplex.Third
