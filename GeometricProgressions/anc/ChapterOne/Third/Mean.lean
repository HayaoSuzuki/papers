module
public import ChapterOne.Third.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Average the two recurrences over bases coprime to six. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

open Density Propagation Filter Topology

def Avg (f : ℕ → ℕ) (s : ℝ) :=
  Tendsto (fun N : ℕ => (total 6 f N : ℝ) / N) atTop (𝓝 s)

namespace Avg
variable {f g h : ℕ → ℕ} {s v : ℝ}

lemma plus (hf : Avg f s) (hg : Avg g v) : Avg (fun x => f x + g x) (s+v) := by
  apply (Tendsto.add hf hg).congr'
  filter_upwards with N
  simp only [total,sum_add_distrib,Nat.cast_add,add_div]

lemma cancel (hf : Avg f s) (hg : Avg g v) (he : ∀ x, f x = g x + h x) :
    Avg h (s-v) := by
  apply (Tendsto.sub hf hg).congr'
  filter_upwards with N
  simp only [total,he,sum_add_distrib,Nat.cast_add,add_div,add_sub_cancel_left]

lemma scale (hf : Avg f s) (h0 : f 0 = 0) (ha : 0 < a) :
    Avg (fun x => f (x/a)) (1/(a : ℝ)*s) := by
  apply (Chains.Lift.dilation ha hf).congr'
  filter_upwards with N
  rw [scale_total h0]
  rfl

lemma jump (ha : 0 < a) : Avg (step a) (weight 6 / a) := by
  apply (initialLimit 6 a (by decide) ha).congr'
  filter_upwards with N
  simp only [total,step,← sum_filter,sum_const,smul_eq_mul,mul_one,threshold_count _ _ _ ha]

end Avg

def correction (d : ℕ) : ℝ :=
  (1 / (second d : ℝ) - 1 / (clip d : ℝ) + 1 / (6 * (pivot d : ℝ))) / 2

theorem mean (hd : 10 ≤ d) :
    Avg (G d) (defect d (index d) + correction d) := by
  have hz := posZ d
  have hm : 0 < clip d := hz.trans_le (le_max_left _ _)
  have ht := (pivot_bounds d).1
  have g : Avg (G d) (weight 6 * series (G d)) :=
    (G_lower (by omega : 2 ≤ d)).mean (Nat.succ_pos d) (by decide) (dvd_refl _)
  have f : Avg (F d (index d)) (defect d (index d)) := packingLimit d (index d)
  have e := g.cancel (h := extra d) f (by
    intro x
    unfold extra
    have := G_base (by omega : 2 ≤ d) x
    omega)
  have u := e.scale (by simp [extra,G_zero]) (by decide : 0 < 3)
  have p := (e.plus (Avg.jump hm)).cancel (h := pulse d) (u.plus (Avg.jump hz)) (by
    intro x
    have := decompose hd x
    omega)
  have h0 : pulse d 0 = 0 := by rw [pulse,ite_eq_right (by omega)]
  have l := p.plus (Avg.jump (by omega : 0 < 4*pivot d))
  have r := (p.scale h0 (by decide : 0 < 2)).plus (Avg.jump (by omega : 0 < 3*pivot d))
  simp only [repeat_pulse hd] at l
  have eq := tendsto_nhds_unique (show Tendsto _ _ _ from l) r
  have w : weight 6 = 1/3 := by norm_num [weight,show Nat.totient 6 = 2 by decide]
  rw [w] at eq
  push_cast at eq
  have goal : weight 6 * series (G d) = defect d (index d) + correction d := by
    rw [w,correction]
    simp only [div_eq_mul_inv,mul_inv_rev] at eq ⊢
    linarith only [eq]
  rwa [← goal]

theorem integer (hd : 10 ≤ d) :
    integerAlpha d ≤ 1 - (defect d (index d) + correction d) := by
  classical
  apply csSup_le
  · exact ⟨upperDensity ∅,∅,fun _ _ _ _ => ⟨0,by omega,by simp⟩,rfl⟩
  rintro _ ⟨A,hf,rfl⟩
  have lim := (tendsto_const_nhds (x := (1:ℝ))).sub (mean hd)
  rw [← lim.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) lim.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not, Nat.card_Ioc, Nat.sub_zero]
  have cmp : total 6 (G d) n ≤ #(holes A n) := by
    rw [holes_eq_sum]
    exact sum_le_sum fun u hu => G_gaps (by omega) hf n u (mem_Ioc.mp (mem_filter.mp hu).1).1
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (show countA A n + total 6 (G d) n ≤ n by omega)

end MasterThesis.Simplex.Third
