module
public import ChapterOne.Simplex.Chains.Priority
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Identify the continuous (unrounded) density saving with the payoff
of the ordered list. The moduli are assigned after choosing an order. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Density Across

variable {K M d T : ℕ} {R : Fin K → Ratio} {V : Labels}

def plan (M : ℕ) (P : Fin K → ℕ × ℕ) (f : Fin K) : Ratio :=
  ⟨(P f).1,(P f).2,M * ∏ i : Fin f.val, (P (prev f i)).1 * (P (prev f i)).2⟩

def phis (F : ℕ) (P : Fin K → ℕ × ℕ) (f : Fin K) :=
  F * ∏ i : Fin f.val, ((P (prev f i)).1 - 1) * ((P (prev f i)).2 - 1)

variable {P : Fin K → ℕ × ℕ}

theorem phi_eq (hs : Schedule M (plan M P)) (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime)
    {F : ℕ} (hF : M.totient = F) (f : Fin K) :
    (plan M P f).m.totient = phis F P f := by
  let c (i : Fin f.val) := (P (prev f i)).1 * (P (prev f i)).2
  have pair (i : Fin f.val) : Nat.Coprime M (c i) := by
    have h := hs.sound (prev f i)
    exact Nat.Coprime.of_dvd_left (hs.base _) (h.mp.mul_right h.mq)
  have prodPhi (s : Finset (Fin f.val)) :
      (∏ i ∈ s, c i).totient = ∏ i ∈ s, ((P (prev f i)).1-1)*((P (prev f i)).2-1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hc : Nat.Coprime (c i) (∏ j ∈ s, c j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        have ne : prev f i ≠ prev f j :=
          fun e => hi ((Fin.ext (congrArg (fun z : Fin K => z.val) e) : i = j).symm ▸ hj)
        exact disjoint_pairs hs ne
      have hq : Nat.Coprime (P (prev f i)).1 (P (prev f i)).2 := (hs.sound (prev f i)).cop
      rw [prod_insert hi,prod_insert hi,Nat.totient_mul hc,ih,show c i = (P (prev f i)).1 * (P (prev f i)).2 from rfl,
        Nat.totient_mul hq,Nat.totient_prime (pr _).1,Nat.totient_prime (pr _).2]
  change (M * ∏ i, c i).totient = _
  rw [Nat.totient_mul (Nat.Coprime.prod_right (fun i _ => pair i)),hF,prodPhi]
  rfl

theorem reward_sum (R : Fin K → Ratio) (d T : ℕ) (V : Labels) :
    reward (gain d T V) (keep d) (List.ofFn R) =
      ∑ f, (∏ i : Fin f.val, keep d (R (prev f i))) * gain d T V (R f) := by
  induction K with
  | zero => simp [reward]
  | succ K ih =>
    rw [List.ofFn_succ,reward,Fin.sum_univ_succ,ih,mul_sum]
    congr 1
    · change _ = (∏ j : Fin 0, keep d (R (prev 0 j))) * _
      simp
    apply sum_congr rfl
    intro i _
    change keep d (R 0) * _ =
      (∏ j : Fin (i.val+1), keep d (R (prev i.succ j))) * gain d T V (R i.succ)
    rw [Fin.prod_univ_succ,mul_assoc]
    rfl

lemma sum_one (R : Fin K → Ratio) (f : Fin K) (d T : ℕ) (V : Labels) :
    (∑ l ∈ V, ∑ j ∈ range T, contribution R d (f,l,j)) =
      multiplier R d f * weight (R f).m * gain d T V (R f) := by
  unfold gain
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [contribution,pay,price,volume,mass,pow_one,rawVolume]
  ring

lemma prefix_weight (hs : Schedule M (plan M P)) (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime)
    (f : Fin K) (d : ℕ) :
    multiplier (plan M P) d f * weight (plan M P f).m =
      weight M * ∏ i : Fin f.val, keep d (plan M P (prev f i)) := by
  rw [weight,phi_eq hs pr rfl,weight,phis]
  unfold keep multiplier
  conv_rhs => rw [prod_mul_distrib,prod_div_distrib]
  simp only [plan,Nat.cast_mul,Nat.cast_prod]
  ring

theorem identify (hs : Schedule M (plan M P)) (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime)
    (d T : ℕ) (V : Labels) :
    (∑ z ∈ indexSet K V T, contribution (plan M P) d z) =
      weight M * reward (gain d T V) (keep d) (List.ofFn (plan M P)) := by
  rw [reward_sum,mul_sum,indexSet,Finset.sum_product]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_product,sum_one,prefix_weight hs pr,mul_assoc]

end MasterThesis.Simplex.Chains.Lift
