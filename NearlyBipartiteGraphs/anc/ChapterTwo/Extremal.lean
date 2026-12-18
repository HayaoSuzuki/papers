module
public import ChapterTwo.Construction
public import ChapterTwo.Growth
public import ChapterTwo.Cages
public import ChapterTwo.Section2_4.«2_9»
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Fixed
open SimpleGraph Finset Real Filter
open scoped Classical

open MasterThesis.Layers

def lo (ε x : ℝ) := (max 0 (x/(x+2)-ε))^2
def hi (x : ℝ) := π^2/2 * (x/(x+1))^2

lemma edge_upper {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} {ε : ℝ}
    (hp : 0 < ε) (hx : 1 < ε*n) (hv : Fintype.card V = n) (hc : OddLong G (ε*n)) :
    Covered G true (hi (ε*n) / ε^2) := by
  let t := ⌈(ε*n-1)/2⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (by linarith)
  have he : (ε*n-1)/2 ≤ t := Nat.le_ceil _
  have hg : OddGirthAtLeast G (2*t+1) := by
    intro v w hw ho
    have h := hc v w hw ho
    obtain ⟨k,hk⟩ := ho
    rw [hk] at h
    push_cast at h
    have hki : t ≤ k := Nat.ceil_le.mpr (by linarith)
    omega
  apply (relaxed_cut hg ht).weaken
  rw [hv]
  have h : (n:ℝ)/(t+1:ℝ) ≤ 2*(ε*n/(ε*n+1))/ε := by
    rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ ε*n by positivity)]
  unfold hi
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : (0:ℝ) ≤ π^2/8) using 1
  ring

lemma edge_example (n : ℕ) (ε : ℝ) (hp : 0 < ε) (hx : 1 < ε*n) :
    ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧ OddLong G (ε*n) ∧
      ∀ r, Covered G true r → lo ε (ε*n) / ε^2 ≤ r := by
  obtain ⟨d,ho,hl,hh⟩ := chooseOdd (ε*n) (by positivity)
  have hd : 2 ≤ d := by
    have h : (0:ℝ) < d := by linarith
    have h' : 0 < d := by exact_mod_cast h
    rw [Nat.odd_iff] at ho
    omega
  let b := n/(d+1)
  let z := n-(d+1)*b
  have hb : max 0 (ε*n/(ε*n+2)-ε) ≤ ε*b := by
    refine max_le (by positivity) ?_
    have h : (n:ℝ) < ((d:ℝ)+1)*(b+1:ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ n (by omega : 0 < d+1)
    have h' : (n:ℝ) ≤ (ε*n+2)*(b+1:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (d:ℝ)+1 ≤ ε*n+2)
        (by positivity : 0 ≤ (b:ℝ)+1)]
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h' hp.le]
  refine ⟨Blowup.Space d b z,inferInstance,Blowup.graph d b z,?_,?_,?_⟩
  · have h : (d+1)*b ≤ n := Nat.mul_div_le _ _
    simp [Blowup.Space,z]
    omega
  · intro v p _ h
    exact hl.trans (by exact_mod_cast Blowup.odd_length p h)
  · intro r h
    have he : (b:ℝ)^2 ≤ r := by
      by_cases h0 : b = 0
      · obtain ⟨_,_,hF,_⟩ := h
        rw [h0,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
        exact le_trans (by positivity) hF
      · have : NeZero b := ⟨h0⟩
        exact Blowup.edge_cost hd ho z h
    refine le_trans ?_ he
    apply (div_le_iff₀ (by positivity : 0 < ε^2)).mpr
    simpa only [lo,mul_pow,mul_comm] using pow_le_pow_left₀ (le_max_left _ _) hb 2

theorem edge_bounds (n : ℕ) (ε : ℝ) (hp : 0 < ε) (hx : 1 < ε*n) :
    Bounds n ε true (lo ε (ε*n) / ε^2) (hi (ε*n) / ε^2) := by
  apply extrema (fun _ _ _ hv hg => edge_upper hp hx hv hg)
  obtain ⟨V,i,G,hv,hg,hh⟩ := edge_example n ε hp hx
  exact ⟨V,i,G,hv,hg,fun h => lower_e h hh⟩

def twoBallUpper (x : ℝ) := 3.1752 * (x/(x-81))^2

theorem large_edge_bounds (n : ℕ) (ε : ℝ) (hp : 0 < ε) (hx : 1601 ≤ ε*n) :
    Bounds n ε true (lo ε (ε*n) / ε^2) (twoBallUpper (ε*n) / ε^2) := by
  apply extrema
  · intro V inst G hv hg
    have h := large_girth (G:=G) (ε:=ε) (by rw [hv]; exact hx) (by rw [hv]; exact hg)
    rw [hv] at h
    apply h.weaken
    unfold twoBallUpper
    have hpos : 0 < ε*n-81 := by linarith
    apply le_of_eq
    field_simp
  · obtain ⟨V,i,G,hv,hg,hh⟩ := edge_example n ε hp (by linarith)
    exact ⟨V,i,G,hv,hg,fun h => lower_e h hh⟩

lemma uniform_estimates {ε x δ : ℝ} (hd : 0 < δ) (he : ε ≤ δ/4)
    (hx : 1601 + 1000/δ ≤ x) :
    1-δ ≤ lo ε x ∧ twoBallUpper x ≤ 3.1752+δ := by
  have hx' : 1601 ≤ x := by linarith [show 0 < 1000/δ by positivity]
  have hb := (div_le_iff₀ hd).mp (by linarith : 1000/δ ≤ x-1601)
  constructor
  · have h : 1-δ/2 ≤ max 0 (x/(x+2)-ε) := by
      apply le_trans _ (le_max_right _ _)
      rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ x+2 by linarith)]
    unfold lo
    linarith [sq_nonneg (max 0 (x/(x+2)-ε)-1)]
  · have h0 : 0 < x-81 := by linarith
    have h1 : 1 ≤ x/(x-81) := (le_div_iff₀ h0).mpr (by linarith)
    have h2 : x/(x-81) ≤ 2 := (div_le_iff₀ h0).mpr (by linarith)
    have hh : x/(x-81) ≤ 1+δ/12 := (div_le_iff₀ h0).mpr (by linarith)
    unfold twoBallUpper
    linarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]

/-- The same threshold works for every prescribed order in the range. -/
theorem extremal_bounds (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 1 < K ∧ ∀ κ : ℝ, 0 < κ →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ n : ℕ, 221 * (log (κ/ε) / ε) ≤ n →
    Bounds n ε false (0.1235 * (log (κ/ε) / ε)) ((2+δ)/ε * log (K/ε)) ∧
    Bounds n ε true ((1-δ)/ε^2) ((3.1752+δ)/ε^2) := by
  obtain ⟨K,hK,hup⟩ := uniform_bounds.{0} δ hd
  refine ⟨K,hK,?_⟩
  intro κ hκ
  obtain ⟨ε₀,h₀,hlo⟩ := Cubic.Quaternion.vertex_lower κ hκ
  let B := 1601 + 1000/δ
  refine ⟨min ε₀ (min 1 (min (δ/4) (κ/exp B))),by positivity,?_⟩
  intro ε hp hu n hn
  obtain ⟨he,h₁,h₂,h₃⟩ := show ε ≤ ε₀ ∧ ε ≤ 1 ∧ ε ≤ δ/4 ∧ ε ≤ κ/exp B by
    simpa only [le_min_iff] using hu
  constructor
  · apply extrema (fun V _ G hv hg =>
      (hup V G ε hp h₁ (by rw [hv]; exact hg)).1)
    obtain ⟨W,i,H,hw,hg,hh⟩ := hlo ε hp he n hn
    exact ⟨W,i,H,hw,fun v p h _ => hg v p h,fun h => lower_v h hh⟩
  · have hlog : B ≤ log (κ/ε) := by
      rw [← exp_le_exp,exp_log (by positivity)]
      exact (le_div_iff₀ hp).mpr (by linarith [(le_div_iff₀ (exp_pos B)).mp h₃])
    have hx : B ≤ ε*n := by
      rw [← mul_div_assoc] at hn
      linarith [(div_le_iff₀ hp).mp hn,show 0 < B by unfold B; positivity]
    have hx' : 1601 ≤ ε*n := by
      unfold B at hx
      linarith [show 0 < 1000/δ by positivity]
    obtain ⟨m,hm,hl,hr⟩ := large_edge_bounds n ε hp hx'
    obtain ⟨ha,hb⟩ := uniform_estimates hd h₂ hx
    exact ⟨m,hm,(div_le_div_of_nonneg_right ha (sq_nonneg ε)).trans hl,
      hr.trans (div_le_div_of_nonneg_right hb (sq_nonneg ε))⟩

end MasterThesis.LowerBound.Fixed
