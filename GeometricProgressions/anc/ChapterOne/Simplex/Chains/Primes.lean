module
public import ChapterOne.Simplex.Chains.Rounding
import Mathlib.Tactic.NormNum.Prime

/-! Consecutive pairs of primes through 199. Each row also records the
modulus and its totient, checked against the preceding row. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains

def data : List (Ratio × ℕ) := [
  (⟨5,7,6⟩,2),
  (⟨11,13,210⟩,48),
  (⟨17,19,30030⟩,5760),
  (⟨23,29,9699690⟩,1658880),
  (⟨31,37,6469693230⟩,1021870080),
  (⟨41,43,7420738134810⟩,1103619686400),
  (⟨47,53,13082761331670030⟩,1854081073152000),
  (⟨59,61,32589158477190044730⟩,4434961926979584000),
  (⟨67,71,117288381359406970983270⟩,15433667505888952320000),
  (⟨73,79,557940830126698960967415390⟩,71303543877206959718400000),
  (⟨83,89,3217644767340672907899084554130⟩,400440702414394285778534400000),
  (⟨97,101,23768741896345550770650537601358310⟩,2889580108622269166177904230400000),
  (⟨103,107,232862364358497360900063316880507363070⟩,27739969042773783995307880611840000000),
  (⟨109,113,2566376117594999414479597815340071648394470⟩,299924545290470152557268805175214080000000),
  (⟨127,131,31610054640417607788145206291543662493274686990⟩,3627887299833526965332723467399389511680000000),
  (⟨137,139,525896479052627740771371797072411912900610967452630⟩,59424793971273171692150010396002000201318400000000),
  (⟨149,151,10014646650599190067509233131649940057366334653200433090⟩,1115284533252854886318271395112165539778343731200000000),
  (⟨157,163,225319534991831177328890236228992001350685163362356544091910⟩,24759316638213378476265624971490074983079230832640000000000),
  (⟨167,173,5766152219975951659023630035336134306565384015606066319856068810⟩,625717450080928500852184874279497174972378321602478080000000000),
  (⟨179,181,166589903787325219380851695350896256250980509594874862046961683989710⟩,17865484634710670556331582530428203339811345838393954140160000000000),
  (⟨191,193,5397346292805549782720214077673687806275517530364350655459511599582614290⟩,572410127696129884624863904274919635007555520662142290650726400000000000),
  (⟨197,199,198962376391690981640415251545285153602734402721821058212203976095413910572270⟩,20881521458354818191115035227949068285075625393754950762938499072000000000000)]

def ratios (i : Fin 22) := (data.get i).1
def phi (i : Fin 22) := (data.get i).2

set_option maxHeartbeats 5000000 in
theorem all_pairs : Schedule 6 ratios := by
  have h : ∀ i, 0 < (ratios i).p ∧ (ratios i).p < (ratios i).q ∧
      (ratios i).p.Coprime (ratios i).q ∧ (ratios i).m.Coprime (ratios i).p ∧
      (ratios i).m.Coprime (ratios i).q ∧ 0 < (ratios i).m := by decide +kernel
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  intro i
  obtain ⟨a,b,c,d,e,f⟩ := h i
  exact ⟨a,b,c,d,e,f⟩

set_option maxHeartbeats 5000000 in
theorem all_phi (i : Fin 22) : (ratios i).m.totient = phi i := by
  have h : ∀ j : Fin 21,
      let r := ratios j.castSucc
      r.p.Prime ∧ r.q.Prime ∧ (r.m*r.p).Coprime r.q ∧
      (ratios j.succ).m = r.m*r.p*r.q ∧ phi j.succ = phi j.castSucc * (r.p-1) * (r.q-1) := by
    decide +kernel
  induction i using Fin.induction with
  | zero => change Nat.totient 6 = 2; decide
  | succ j ih =>
    obtain ⟨hp,hq,hc,hm,hf⟩ := h j
    rw [hm,hf,Nat.totient_mul hc,Nat.totient_mul (all_pairs.sound j.castSucc).mp,
        ih,Nat.totient_prime hp,Nat.totient_prime hq]

def later (i : Fin 21) := ratios i.succ
def laterPhi (i : Fin 21) := phi i.succ

theorem later_pairs : Schedule 210 later :=
  ⟨fun i => all_pairs.sound i.succ, by decide +kernel, fun i => all_pairs.nonunit i.succ,
    fun _ _ h => all_pairs.order _ _ (Fin.succ_lt_succ_iff.mpr h)⟩

theorem later_phi (i : Fin 21) : (later i).m.totient = laterPhi i := all_phi i.succ

end MasterThesis.Simplex.Chains
