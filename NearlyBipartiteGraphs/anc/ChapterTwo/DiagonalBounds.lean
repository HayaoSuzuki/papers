module

public import ChapterTwo.PentagonDiagonals
public import ChapterTwo.RemoteBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.DiagonalBounds
open Finset

/-- A signed coefficient can be used even when the two inputs are exchanged. -/
theorem signed_max (a b l s : ℝ) (pos : 0 < s) :
    l * max a b ≤ l/2*(a+b) + s*l^2/4 + (a-b)^2/(4*s) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    field_simp
    linarith only [sq_nonneg (s*l+a-b)]
  rw [max_eq_left h]
  field_simp
  linarith only [sq_nonneg (s*l-a+b)]

def probe (x y l s : ℝ) := l/2*(x+y) + s*l^2/4 + (x-y)^2/(4*s)

/-- The mean identity p q = sum of weighted maximum degrees also holds
when the middle graph is empty. -/
theorem polynomial {ι : Type*} (S : Finset ι) (w x y : ι → ℝ)
    (a b p q k s t : ℝ) (nonneg : ∀ i ∈ S, 0 ≤ w i)
    (upper : q ≤ max a b)
    (degree : ∑ i ∈ S, w i * max (x i) (y i) = p*q)
    (hs : 0 < s) (ht : 0 < t) :
    q ≤ (1-k*p)^2 * probe a b 1 t +
      ∑ i ∈ S, w i * probe (x i) (y i) (2*k-k^2*p) s := by
  let l := 2*k-k^2*p
  have reg : q ≤ probe a b 1 t :=
    upper.trans (by simpa only [one_mul,probe] using signed_max a b 1 t ht)
  have inner := sum_le_sum (s := S) fun i h =>
    mul_le_mul_of_nonneg_left (signed_max (x i) (y i) l s hs) (nonneg i h)
  have rewrite (i) : w i * (l * max (x i) (y i)) = l*(w i*max (x i) (y i)) := by ring
  simp only [rewrite, ← mul_sum, degree] at inner
  calc
    q = (1-k*p)^2*q + l*(p*q) := by unfold l; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left reg (sq_nonneg _)) inner

theorem scores {C U : ℝ}
    (diag : (5*U/59-C) * 214099200000000000000000000000 ≤
      -55115283444756122211840)
    (cycles : -C*1088640000000000000000000000000 ≤ -590540554106644409683200000) :
    1/(4*10^6) < C - 5*U/59 ∧ 54/10^5 < C :=
  ⟨by linarith only [diag],by linarith only [cycles]⟩

theorem deletion {D B h D' B' : ℝ} (lo : 2486/10^4 ≤ D) (hi : D ≤ 3197/10^4)
    (cost : 1/25 < B) (cap : h ≤ 1/10^5)
    (density : D' = D-2*h) (mono : D' ≤ D) (kept : B-h ≤ B') :
    24858/10^5 ≤ D' ∧ D' ≤ 3197/10^4 ∧ 3999/10^5 ≤ B' :=
  ⟨by linarith only [lo,density,cap],mono.trans hi,by linarith only [kept,cap,cost]⟩

/-- Subtract the total inverse matching costs of the bad pentagons. -/
theorem extendible {C U T n r K : ℝ}
    (score : 1/(4*10^6) < C-5*U/59) (upper : T ≤ U) (np : 0 ≤ T)
    (pos : 0 < n) (enough : 59*r ≤ n) (count : n^5*C-5*r*n^4*T ≤ 10*K) :
    n^5/(4*10^7) < K := by
  have a := mul_le_mul_of_nonneg_right enough (show 0 ≤ n^4*T by positivity)
  have b := mul_lt_mul_of_pos_right score (pow_pos pos 5)
  have c := mul_le_mul_of_nonneg_left upper (pow_pos pos 5).le
  linarith only [a,b,c,count]

theorem overlap {x y : ℝ} : x*y ≤ (x^2+y^2)/2 := by nlinarith [sq_nonneg (x-y)]

theorem success {C T U M n : ℝ} (positive : 0 < n) (enough : 177 ≤ n)
    (score : 1/(4*10^6) < C-5*U/59) (upper : T ≤ U) (cycles : 54/10^5 < C)
    (bound : C-15/n*T ≤ M) : (54/10^5)*(1-177/n) < M := by
  have a := mul_nonneg (sub_nonneg.mpr enough) (sub_nonneg.mpr cycles.le)
  have b : (54/10^5)*(1-177/n) < C-15/n*T := by
    field_simp
    linarith only [a,score,upper]
  exact lt_of_lt_of_le b bound

theorem large_count {M u n N : ℝ} (pos : 0 < n) (hu : 0 ≤ u)
    (mass : 54/10^5*u < M)
    (bound : M^6 ≤ 10*N/n^15 * (109/1000)^5) :
    n^15 * (1/10^16) * u^6 < N := by
  have a := pow_lt_pow_left₀ mass (by positivity) (by decide : (6 : ℕ) ≠ 0)
  have b := lt_of_lt_of_le a bound
  field_simp at b
  linarith only [b,show 0 ≤ n^15*u^6 by positivity]

end MasterThesis.DiagonalBounds
