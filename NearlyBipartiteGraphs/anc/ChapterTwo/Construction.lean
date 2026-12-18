module
public import ChapterTwo.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Fixed
open SimpleGraph Finset Real Filter
open scoped Classical

def five : Plan where
  r := 33
  s := 7
  b := 100
  q := 0.66
  D := 5.01
  β := 0.62
  u := 0.006125
  c := 0.0425
  hr := by norm_num
  hs := by norm_num
  hq := by norm_num
  hd := by norm_num
  ht := by norm_num
  hu := by norm_num
  decay := by norm_num [ratio]
  growth := by
    have h := log_lt_log (by positivity : (0:ℝ) < (5.01:ℝ)^40)
      (by norm_num : (5.01:ℝ)^40 < 2^93)
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  fit := by norm_num
  gain := by norm_num
  finiteSize := by
    intro m hm
    have h : (1000:ℝ) ≤ m := by exact_mod_cast hm
    have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    constructor
    · apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_choose_two]
      push_cast
      linarith
    · rw [Nat.cast_choose_two]
      push_cast
      constructor <;> linarith

namespace Plan

variable (P : Plan)

lemma assemble (m k n : ℕ) (ε L : ℝ) (hp : 0 < ε) (hm : 1000 ≤ m)
    (ha : (((P.r+P.s)*m).choose (P.r*m) : ℝ) * 2^(P.r*m) * P.q^(P.b*m) ≤ 1/2)
    (hk : 0 < (k:ℝ)) (h₁ : m*ε ≤ P.u*L) (h₂ : P.β*L ≤ k)
    (h₄ : 221*(m:ℝ) ≤ P.u*n) :
    Witness n (ε*n) (P.s*(m:ℝ) - P.D^k) := by
  let V := Fin ((P.r+P.s)*m)
  have hv : Fintype.card V = (P.r+P.s)*m := Fintype.card_fin _
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hv]; have := P.hr; positivity)
  obtain ⟨hM,hq,hd⟩ := P.finiteSize m hm
  obtain ⟨E,hs,hsize,hsp,hh⟩ := graph (V:=V) (P.b*m) (P.r*m) k
    (by rw [hv]; exact hM) P.hq P.hd (by rw [hv]; push_cast; exact hq)
    (by rw [hv]; push_cast; exact hd) (by rw [hv]; exact ha)
  have hprop : Chain.Proper E := by
    rintro ⟨e,he⟩
    change ¬ e.IsDiag
    induction e using Sym2.ind with
    | _ a b => exact (mem_pairs.mp (hs he)).2.2
  obtain ⟨d,ho,hl,hu⟩ := chooseOdd (ε*n/k) (by positivity)
  have hc := P.order ε L n m k d (by positivity) (by positivity) hk h₁ h₂
    ((le_div_iff₀ hk).mp hu) h₄
  have fit : (P.r+P.s)*m + #E*d ≤ n := by
    have hsize' : (#E:ℝ) ≤ P.b*(m:ℝ) := by exact_mod_cast hsize
    have h : (P.r+P.s:ℝ)*m + (#E:ℝ)*d ≤ n :=
      (add_le_add_right (mul_le_mul_of_nonneg_right hsize' (Nat.cast_nonneg d)) _).trans hc
    exact_mod_cast h
  let z := n - ((P.r+P.s)*m + #E*d)
  rw [hv] at hh
  push_cast at hh
  rw [show (P.r+P.s:ℝ)*m-P.r*m-P.D^k = P.s*m-P.D^k by ring] at hh
  refine ⟨Chain.Space E (fun _ => d) z,inferInstance,Chain.net E (fun _ => d) z,?_,?_,Chain.hard hprop hh ho z⟩
  · simp [Chain.Space,z,Fintype.card_sum,Fintype.card_sigma,hv]
    omega
  · intro v p h
    exact le_trans (by linarith [(div_le_iff₀ hk).mp hl] :
      ε*n ≤ (k:ℝ)*(d+1)) (Chain.long hprop hsp d z v p h)

theorem witness (κ : ℝ) (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ n : ℕ, 221 * (log (κ/ε) / ε) ≤ n →
        Witness n (ε*n) (P.c * (log (κ/ε) / ε)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp P.eventually_small
  have hu := P.hu
  have ht := P.ht
  have hg := sub_pos.mpr P.gain
  have hd : 0 < P.D := by linarith [P.hd]
  let B := 1 + M/P.u + ((P.s:ℝ)+P.D*κ)/(P.s*P.u-P.c)
  refine ⟨min 1 (κ/exp B),by positivity,?_⟩
  intro ε hp he n hn
  let L := log (κ/ε)
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
  have hb : B ≤ L := by
    apply exp_le_exp.mp
    unfold L
    rw [exp_log (by positivity)]
    exact (le_div_iff₀ hp).mpr (by linarith [(le_div_iff₀ (exp_pos B)).mp he₂])
  have hl : 0 < L := lt_of_lt_of_le (by unfold B; positivity) hb
  have hsmall : P.s*ε + P.D*κ ≤ (P.s*P.u-P.c)*L := by
    have h : ((P.s:ℝ)+P.D*κ)/(P.s*P.u-P.c) ≤ L := by
      unfold B at hb
      linarith [show 0 ≤ (M:ℝ)/P.u by positivity]
    linarith [(div_le_iff₀ hg).mp h,mul_le_mul_of_nonneg_left he₁
      (Nat.cast_nonneg P.s : (0:ℝ) ≤ P.s)]
  let m := ⌊P.u*(L/ε)⌋₊
  let k := ⌈P.β*L⌉₊
  have hm : M ≤ m := by
    apply Nat.le_floor
    have h : (M:ℝ)/P.u ≤ L := by
      unfold B at hb
      linarith [show 0 ≤ ((P.s:ℝ)+P.D*κ)/(P.s*P.u-P.c) by positivity]
    rw [mul_comm]
    exact (div_le_iff₀ hu).mp (h.trans (le_div_self hl.le hp he₁))
  have hm' : (m:ℝ) ≤ P.u*(L/ε) := Nat.floor_le (by positivity)
  have hk : P.β*L ≤ (k:ℝ) := Nat.le_ceil _
  change 221*(L/ε) ≤ (n:ℝ) at hn
  have hmul : (m:ℝ)*ε ≤ P.u*L := by
    apply (le_div_iff₀ hp).mp
    rwa [mul_div_assoc]
  obtain ⟨h₀,ha⟩ := hM m hm
  obtain ⟨V,inst,G,hv,hc,hh⟩ := P.assemble m k n ε L hp h₀ ha
    (lt_of_lt_of_le (mul_pos ht hl) hk) hmul hk
    (by linarith [mul_le_mul_of_nonneg_left hn hu.le])
  refine ⟨V,inst,G,hv,hc,?_⟩
  intro S c h
  exact (P.losses ε κ L k m hp hκ hl rfl hsmall
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ P.β*L)).le
    (Nat.lt_floor_add_one _).le).trans (hh S c h)

end Plan

theorem degree_five (κ : ℝ) (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ n : ℕ, 221 * (log (κ/ε) / ε) ≤ n →
        Witness n (ε*n) (0.0425 * (log (κ/ε) / ε)) :=
  five.witness κ hκ

/-- Average degree 50/11. The rational surplus in q and D absorbs
the finite population corrections for every m ≥ 1000. -/
def improved : Plan where
  r := 28
  s := 5
  b := 75
  q := 0.6401
  D := 4.547
  β := 0.6601
  u := 0.008762
  c := 0.0438
  hr := by norm_num
  hs := by norm_num
  hq := by norm_num
  hd := by norm_num
  ht := by norm_num
  hu := by norm_num
  decay := by norm_num [ratio]
  growth := by
    have h := log_lt_log (by positivity : (0:ℝ) < (4.547:ℝ)^27)
      (by norm_num : (4.547:ℝ)^27 < 2^59)
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  fit := by norm_num
  gain := by norm_num
  finiteSize := by
    intro m hm
    have h : (1000:ℝ) ≤ m := by exact_mod_cast hm
    have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    constructor
    · apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_choose_two]
      push_cast
      linarith
    · rw [Nat.cast_choose_two]
      push_cast
      constructor <;> linarith

theorem vertex_lower (κ : ℝ) (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ n : ℕ, 221 * (log (κ/ε) / ε) ≤ n →
        Witness n (ε*n) (0.0438 * (log (κ/ε) / ε)) :=
  improved.witness κ hκ

end MasterThesis.LowerBound.Fixed
