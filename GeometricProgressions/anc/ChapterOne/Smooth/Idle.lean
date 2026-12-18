module
public import ChapterOne.Smooth.Fibres
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.SmoothProof
open Finset Density

abbrev PairId := Fin 5
abbrev PointId := Fin 16

def left (i : PairId) : ℕ := [11,17,23,31,41].get i
def right (i : PairId) : ℕ := [13,19,29,37,43].get i
def modulus (i : PairId) : ℕ := [2310,510510,223092870,200560490130,304250263527210].get i

def point (j : PointId) : ℕ := [1,2,3,5,6,7,10,14,15,21,30,35,42,70,105,210].get j
def first (j : PointId) : ℕ := [4,4,9,20,9,28,20,28,25,49,36,49,49,98,147,225].get j

def lower (i : PairId) (j : PointId) := (right i)^2 * point j
def upper (i : PairId) (j : PointId) := (left i)^2 * first j

theorem pairFacts : ∀ i : PairId, (left i).Prime ∧ left i < right i ∧
    (left i).Coprime (right i) ∧ Nat.Coprime 210 (left i) ∧ Nat.Coprime 210 (right i) ∧
    210 ∣ modulus i ∧ left i ∣ modulus i ∧ 0 < modulus i := by decide +kernel

theorem ordered : ∀ i j : PairId, i < j →
    left i * right i ∣ modulus j ∧
    (left i * right i).Coprime (left j) ∧ (left i * right i).Coprime (right j) := by
  decide +kernel

theorem pointFacts : ∀ j : PointId, 0 < point j ∧ point j ∣ 210 := by decide +kernel

theorem point_divides (j : PointId) : point j ∣ 210^16 :=
  (pointFacts j).2.trans (dvd_pow_self _ (by decide))

theorem point_unique : ∀ i j : PointId, point i = point j → i = j := by decide +kernel

theorem intervalFacts : ∀ i j, 0 < lower i j ∧ 0 < upper i j := by decide +kernel

/-- For the middle term v we only need to check divisors of v² below v. -/
theorem point_test : ∀ j : PointId, first j ≤ 4 * point j ∧
    ∀ x : Fin (point j), 0 < x.val → x.val ∣ point j * point j →
      x.val * first j ≤ point j * point j := by decide +kernel

lemma point_quiet (j : PointId) : Quiet (point j) (first j) := by
  have sf := (show Squarefree (210 : ℕ) by decide +kernel).squarefree_of_dvd (pointFacts j).2
  intro x y z hx xy yz he hz
  have sq : x*z = y^2 := by rwa [sq]
  refine ⟨?_, ?_, ?_⟩
  · intro e
    subst x
    have div := (sf.dvd_pow_iff_dvd two_ne_zero).mp (sq ▸ dvd_mul_right (point j) z : (point j) ∣ y^2)
    obtain ⟨b, rfl⟩ := div
    have hb : 2 ≤ b := by
      by_contra! h
      exact xy.not_ge (by simpa using Nat.mul_le_mul_left (point j) (show b ≤ 1 by omega))
    have h₂ : 2*(point j) ≤ (point j)*b := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hb
    apply hz.not_ge
    refine (point_test j).1.trans ?_
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [he, show (point j)*(4*(point j)) = 2*(point j)*(2*(point j)) by ring]
    exact Nat.mul_le_mul h₂ h₂
  · intro e
    subst y
    have div : x ∣ point j * point j := ⟨z, he.symm⟩
    have hh := (point_test j).2 ⟨x,xy⟩ hx div
    exact hz.not_ge (Nat.le_of_mul_le_mul_left (hh.trans_eq he.symm) hx)
  · intro e
    subst z
    have div := (sf.dvd_pow_iff_dvd two_ne_zero).mp
      (sq ▸ dvd_mul_left (point j) x : point j ∣ y^2)
    exact yz.not_ge (Nat.le_of_dvd (hx.trans xy) div)

def base (i : PairId) (a t : ℕ) := left i ^ (2-t) * right i ^ t * a

variable {n a b s t : ℕ} {A : Set ℕ} {i j : PairId}

lemma base_prime (ha : (modulus i).Coprime a) : Nat.Coprime 210 (base i a t) := by
  obtain ⟨_,_,_,hp,hq,hd,_⟩ := pairFacts i
  exact ((hp.pow_right _).mul_right (hq.pow_right _)).mul_right (Nat.Coprime.of_dvd_left hd ha)

lemma base_index (ha : 0 < a) (hc : (modulus i).Coprime a) :
    (base i a t).factorization (left i) = 2-t := by
  obtain ⟨hp,hlt,hc',_,_,_,hd,_⟩ := pairFacts i
  have := hp.pos
  have := hp.pos.trans hlt
  have na := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hc)
  have nr := hp.coprime_iff_not_dvd.mp (hc'.pow_right t)
  unfold base
  rw [Nat.factorization_mul (by positivity) ha.ne', Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd nr,
    Nat.factorization_eq_zero_of_not_dvd na]
  omega

lemma base_ne (h : i < j) (hb : (modulus j).Coprime b) (a s t : ℕ) :
    base i a s ≠ base j b t := by
  obtain ⟨hd,hp,hq⟩ := ordered i j h
  have cop : (left i * right i).Coprime (base j b t) :=
    ((hp.pow_right _).mul_right (hq.pow_right _)).mul_right (Nat.Coprime.of_dvd_left hd hb)
  intro e
  rw [← e,base] at cop
  have hc := Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp cop).1
  have prime := (pairFacts i).1
  by_cases hs : s = 0
  · have hbad := (Nat.Coprime.of_dvd_left (dvd_mul_right (left i) (right i)) hc.1).eq_one_of_dvd
      (dvd_pow_self _ (by omega))
    exact prime.ne_one hbad
  · have hbad := (Nat.Coprime.of_dvd_left (dvd_mul_left (right i) (left i)) hc.2).eq_one_of_dvd
      (dvd_pow_self _ hs)
    have := (pairFacts i).2.1
    have := prime.two_le
    omega

end MasterThesis.SmoothProof
