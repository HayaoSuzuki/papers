module
public import ChapterTwo.Section2_3.Subdivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound
open SimpleGraph Finset Real
open scoped Classical

open Filter

/-- A graph of exactly the requested order, with the minimum cycle
length and deletion lower bound quantified over all witnesses. -/
def Witness (n : ℕ) (g r : ℝ) : Prop :=
  ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ LongCycles G g ∧ Hard G r

lemma chooseOdd (x : ℝ) (hx : 0 ≤ x) :
    ∃ d : ℕ, Odd (d+1) ∧ x ≤ (d:ℝ)+1 ∧ (d:ℝ)-1 ≤ x := by
  refine ⟨2*⌊(x+1)/2⌋₊,⟨_,rfl⟩,?_⟩
  push_cast
  constructor <;> linarith [Nat.floor_le (by positivity : 0 ≤ (x+1)/2),
    Nat.lt_floor_add_one ((x+1)/2)]

lemma assemble (m k n : ℕ) (ε L : ℝ) (hp : 0 < ε) (hm : 4 ≤ m)
    (he : expected m ≤ 1/1000) (hk : 0 < (k:ℝ))
    (h₁ : ε*m ≤ 0.0221*L) (hL : 0.4*L ≤ k) (h₂ : 10000*(m:ℝ) ≤ n) :
    Witness n (ε*n) ((m:ℝ) - 100*12^k) := by
  have hcard : Fintype.card (Fin (3*m)) = 3*m := Fintype.card_fin _
  have : Nonempty (Fin (3*m)) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨E,hs,hsize,hsp,_,hh⟩ := lemma_2_8 m k hm he hcard
  have hprop : Chain.Proper E := by
    rintro ⟨e,he⟩
    change ¬ e.IsDiag
    induction e using Sym2.ind with
    | _ a b => exact (mem_pairs.mp (hs he)).2.2
  obtain ⟨d,ho,hl,hu⟩ := chooseOdd (ε*n/k) (by positivity)
  have hn : 0 < (n:ℝ) := by
    have h : 4 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  have hc := subdivision_order ε L n m k (d+1) hn (by positivity) hk h₁
    hL (by linarith [(le_div_iff₀ hk).mp hu]) h₂
  have fit : 3*m + #E*d ≤ n := by
    have h : 3*(m:ℝ) + (#E:ℝ)*d ≤ n := by
      linarith [hc.1,hc.2,mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    exact_mod_cast h
  let z := n - (3*m + #E*d)
  refine ⟨Chain.Space E (fun _ => d) z,inferInstance,Chain.net E (fun _ => d) z,?_,?_,Chain.hard hprop hh ho z⟩
  · simp [Chain.Space,z,Fintype.card_sum,Fintype.card_sigma]
    omega
  · intro v p h
    exact le_trans (by linarith [(div_le_iff₀ hk).mp hl] :
      ε*n ≤ (k:ℝ)*(d+1)) (Chain.long hprop hsp d z v p h)

/-- Theorem 2.5, with no probabilistic or construction hypotheses. -/
theorem theorem_2_5 (κ : ℝ) (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ n : ℕ, 221 * (log (κ/ε) / ε) ≤ n →
        Witness n (ε*n) (0.022 * (log (κ/ε) / ε)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (firstMoment_limit.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/1000)))
  let B : ℝ := 10000*(1+1200*κ) + 100*(M+4)
  refine ⟨min 1 (κ/exp B),by positivity,?_⟩
  intro ε hp hu n hn
  let L := log (κ/ε)
  have h₁ := (le_min_iff.mp hu).1
  have hb : B ≤ L := by
    apply exp_le_exp.mp
    unfold L
    rw [exp_log (by positivity)]
    exact (le_div_iff₀ hp).mpr (by linarith [(le_div_iff₀ (exp_pos B)).mp (le_min_iff.mp hu).2])
  unfold B at hb
  have hl : 0 < L := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  let m := ⌊0.0221*(L/ε)⌋₊
  let k := ⌈0.4*L⌉₊
  have hm : M + 4 ≤ m := by
    apply Nat.le_floor
    push_cast
    have h : L ≤ L/ε := (le_div_iff₀ hp).mpr (by nlinarith)
    linarith [Nat.cast_nonneg (α:=ℝ) M]
  have hm' : (m:ℝ) ≤ 0.0221*(L/ε) := Nat.floor_le (by positivity)
  have hk : 0.4*L ≤ (k:ℝ) := Nat.le_ceil _
  change 221*(L/ε) ≤ (n:ℝ) at hn
  have hmul : (m:ℝ)*ε ≤ 0.0221*L := by
    apply (le_div_iff₀ hp).mp
    rwa [mul_div_assoc]
  obtain ⟨V,inst,G,hv,hg,hard⟩ := assemble m k n ε L hp (by omega) (hM m (by omega))
    (by linarith) (by linarith) hk (by linarith)
  refine ⟨V,inst,G,hv,hg,?_⟩
  intro S c hc
  exact (after_cycle_deletions ε κ L k m hp hκ hl rfl
    (by linarith [Nat.cast_nonneg (α:=ℝ) M])
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 0.4*L)).le
    (Nat.lt_floor_add_one _).le).trans (hard S c hc)

end MasterThesis.LowerBound
