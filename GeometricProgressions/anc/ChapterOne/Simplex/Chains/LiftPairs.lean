module
public import ChapterOne.Simplex.Chains.LiftOrder
public import ChapterOne.Simplex.Chains.Bounds
import Mathlib.Tactic.NormNum.Prime

/-! The same ordering works for the four lengths, dropping 5,7 for triples. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift

def pairs (i : Fin 22) : ℕ × ℕ :=
  [(197,199),(191,193),(179,181),(149,151),(137,139),(127,131),(59,61),
   (167,173),(109,113),(157,163),(103,107),(97,101),(41,43),(67,71),
   (83,89),(73,79),(17,19),(47,53),(11,13),(31,37),(23,29),(5,7)].get i

def large (i : Fin 21) := pairs i.castSucc

theorem primes : ∀ i, (pairs i).1.Prime ∧ (pairs i).2.Prime := by decide +kernel
theorem large_primes (i : Fin 21) : (large i).1.Prime ∧ (large i).2.Prime := primes i.castSucc

abbrev allR := plan 6 pairs
abbrev bigR := plan 210 large

private theorem schedule_of {K M : ℕ} {R : Fin K → Ratio}
    (h : ∀ i, 1 < (R i).p ∧ (R i).p < (R i).q ∧
      (R i).p.Coprime (R i).q ∧ (R i).m.Coprime (R i).p ∧
      (R i).m.Coprime (R i).q ∧ 0 < (R i).m ∧ M ∣ (R i).m)
    (ord : ∀ i j, i < j → (R i).p * (R i).q ∣ (R j).m) : Schedule M R := by
  refine ⟨?_,fun i => (h i).2.2.2.2.2.2,fun i => (h i).1,ord⟩
  intro i
  obtain ⟨a,b,c,d,e,f,_⟩ := h i
  exact ⟨by omega,b,c,d,e,f⟩

set_option maxHeartbeats 10000000 in
theorem small : Schedule 6 allR := schedule_of (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 10000000 in
theorem big : Schedule 210 bigR := schedule_of (by decide +kernel) (by decide +kernel)

end MasterThesis.Simplex.Chains.Lift
