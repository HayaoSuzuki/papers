module
public import ChapterOne.Simplex.PropagationRanks
import Mathlib.Tactic.NormNum

/-! A finite list can switch the coordinate of the split at every
threshold. The two faces need not be disjoint from each other. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation
open SmoothProof Finset
open PrimeSet hiding cost
variable {k p q x : ℕ} {A B K L : List ℕ}

def passes (p q : ℕ) (A B K L : List ℕ) : Bool :=
  L.all fun t => decide (0 < t ∧ cost L t ≤ max (cost K t)
    (max (cost L (t/p) + cost B t) (cost L (t/q) + cost A t)))

lemma last_event (h : 0 < cost L x) : ∃ t ∈ L, t ≤ x ∧ cost L x = cost L t := by
  induction L with
  | nil => simp [cost] at h
  | cons a L ih =>
    rw [cost_cons] at h
    by_cases pos : 0 < cost L x
    · obtain ⟨t,ht,le,e⟩ := ih pos
      by_cases big : t ≤ a ∧ a ≤ x
      · refine ⟨a,by simp,big.2,?_⟩
        have lo := cost_mono L big.1
        have hi := cost_mono L big.2
        rw [cost_cons,cost_cons,ite_eq_left big.2,ite_eq_left le_rfl]
        omega
      refine ⟨t,List.mem_cons_of_mem _ ht,le,?_⟩
      rw [cost_cons,cost_cons]
      split_ifs <;> omega
    have le : a ≤ x := by split at h <;> omega
    refine ⟨a,by simp,le,?_⟩
    rw [cost_cons,cost_cons,ite_eq_left le,ite_eq_left le_rfl]
    have := cost_mono L le
    omega

theorem two_faces (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q) (hk : 0 < k)
    (a : Lower p k (cost A)) (b : Lower q k (cost B)) (base : Lower (p*q) k (cost K))
    (test : passes p q A B K L = true) : Lower (p*q) k (cost L) := by
  refine ⟨cost_mono _,fun x => ?_⟩
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases pos : 0 < cost L x
    · obtain ⟨t,ht,le,e⟩ := last_event pos
      obtain ⟨pt,ok⟩ := of_decide_eq_true (List.all_eq_true.mp test t ht)
      rw [e]
      refine (ok.trans (max_le (base.le t) (max_le ?_ ?_))).trans (tau_mono _ hk le)
      · have lo := ih (t/p) ((Nat.div_lt_self pt hp.one_lt).trans_le le)
        exact (Nat.add_le_add lo (b.le t)).trans (split_cost hp hc hk t)
      · have lo := ih (t/q) ((Nat.div_lt_self pt hq.one_lt).trans_le le)
        have h := split_cost hq hc.symm hk t
        rw [Nat.mul_comm q p] at h
        exact (Nat.add_le_add lo (a.le t)).trans h
    · omega

def powers (p : ℕ) (U : List ℕ) := U.map fun x => p^(x-1)

lemma change_base {U : List ℕ} {i : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : 3 ≤ k)
    (h : Ranks p k i (powers p U)) : Ranks q k i (powers q U) := by
  induction U generalizing i with
  | nil => trivial
  | cons x U ih =>
    simp only [powers,List.map_cons,Ranks,W_prime hp hk,W_prime hq hk] at h ⊢
    exact ⟨Nat.pow_le_pow_right hq.pos ((Nat.pow_le_pow_iff_right hp.one_lt).mp h.1),ih h.2⟩

end MasterThesis.Simplex.Propagation
