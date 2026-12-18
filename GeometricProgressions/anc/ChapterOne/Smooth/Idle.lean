module
public import ChapterOne.Smooth.Fibres
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.SmoothProof
open Finset Density

abbrev PairId := Fin 5
abbrev PointId := Fin 7

def left (i : PairId) : ℕ := [11,17,23,31,41].get i
def right (i : PairId) : ℕ := [13,19,29,37,43].get i
def modulus (i : PairId) : ℕ := [2310,510510,223092870,200560490130,304250263527210].get i

def point (j : PointId) : ℕ := [1,2,3,5,7,10,14].get j
def first (j : PointId) : ℕ := [4,4,9,20,28,20,28].get j

def lower (i : PairId) (j : PointId) := (right i)^2 * point j
def upper (i : PairId) (j : PointId) := (left i)^2 * first j

theorem pairFacts : ∀ i : PairId, (left i).Prime ∧ left i < right i ∧
    (left i).Coprime (right i) ∧ Nat.Coprime 210 (left i) ∧ Nat.Coprime 210 (right i) ∧
    210 ∣ modulus i ∧ left i ∣ modulus i ∧ 0 < modulus i := by decide +kernel

theorem ordered : ∀ i j : PairId, i < j →
    left i * right i ∣ modulus j ∧
    (left i * right i).Coprime (left j) ∧ (left i * right i).Coprime (right j) := by
  decide +kernel

theorem pointFacts : ∀ j : PointId, 0 < point j ∧ point j ∣ 210^16 := by decide +kernel

theorem point_unique : ∀ i j : PointId, point i = point j → i = j := by decide +kernel

theorem intervalFacts : ∀ i j, 0 < lower i j ∧ lower i j < upper i j := by decide +kernel

def safe (v h : ℕ) : Prop :=
  ∀ a b : Fin h, 0 < a.val → a.val < b.val →
    (v < a.val → v*b.val ≠ a.val*a.val) ∧
    (a.val < v → v < b.val → a.val*b.val ≠ v*v) ∧
    (b.val < v → a.val*v ≠ b.val*b.val)

instance (v h : ℕ) : Decidable (safe v h) := by
  unfold safe
  apply Nat.decidableForallFin

set_option maxHeartbeats 1000000 in
theorem point_safe : ∀ j, safe (point j) (first j) := by decide +kernel

lemma point_quiet (j : PointId) : Quiet (point j) (first j) := by
  intro x y z hx xy yz he hz
  have h := point_safe j
  refine ⟨?_,?_,?_⟩
  · intro e
    subst x
    exact (h ⟨y,by omega⟩ ⟨z,hz⟩ (by change 0 < y; omega) yz).1 xy he
  · intro e
    subst y
    exact (h ⟨x,by omega⟩ ⟨z,hz⟩ hx (by change x < z; omega)).2.1 xy yz he
  · intro e
    subst z
    exact (h ⟨x,by omega⟩ ⟨y,by omega⟩ hx xy).2.2 yz he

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
