module
public import ChapterTwo.RemoteBall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset Real
variable {m q j c : ℕ} {n : ℝ} {b : ℕ → ℝ}

/-- Costs are measured in twentieths of the decrease in squared order. -/
def Choice (m D k c : ℕ) :=
  ∀ (b : ℕ → ℝ) {n : ℝ}, 0 < n → Monotone b → b 0 = 0 → (∀ i, b i ≤ n) →
    ∃ i L, i ≤ D ∧ Window b n i L c ∧ (k < m → k+i+1 ≤ L) ∧ (m ≤ k → m ≤ L)

lemma window_of_four {i L : ℕ} (lo : 35 ≤ c) (mono : Monotone b)
    (h0 : b 0 = 0) (top : ∀ k, b k ≤ n)
    (le : 4*(L:ℝ)*(b (i+1)-b i)*(b (i+2)-b (i+1)) ≤ 7*(n^2-(n-b (i+1))^2)) :
    Window b n i L c := by
  have pos : 0 ≤ b (i+1) := h0 ▸ mono (Nat.zero_le _)
  have nz := pow_le_pow_left₀ (sub_nonneg.mpr (top (i+1))) (sub_le_self n pos) 2
  unfold Window
  have lc : (35:ℝ) ≤ c := by exact_mod_cast lo
  linarith only [le,mul_le_mul_of_nonneg_right lc (sub_nonneg.mpr nz)]

lemma first_failure {L : ℕ} (lo : 35 ≤ c) (mono : Monotone b)
    (h0 : b 0 = 0) (top : ∀ k, b k ≤ n) (big : ¬Window b n 0 L c) :
    14*n < 4*(L:ℝ)*b 2 + (7-4*(L:ℝ))*b 1 := by
  by_contra! le
  apply big
  apply window_of_four lo mono h0 top
  norm_num [h0]
  linarith only [mul_le_mul_of_nonneg_right le (show 0 ≤ b 1 from h0 ▸ mono (by decide : 0 ≤ 1))]

lemma fourth (hm : 41 ≤ m) (lo : 35 ≤ c) : Choice m 2 10 c := by
  intro b n hn mono h0 top
  by_cases h : Window b n 0 11 c
  · exact ⟨0,11,by decide,h,by omega,by omega⟩
  have fail := first_failure lo mono h0 top h
  norm_num at fail
  have lim : 22*(n-b 2) ≤ 15*n := by linarith [mono (by decide : 0 ≤ 1)]
  refine ⟨2,13,le_rfl,window_of_four lo mono h0 top ?_,by omega,by omega⟩
  norm_num
  have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr (top 2))) lim 2
  linarith only [sq,sq_nonneg n,sq_nonneg (45*(n-b 3)-26*(n-b 2)),
    mul_le_mul_of_nonneg_left (top 4) (sub_nonneg.mpr (mono (by decide : 2 ≤ 3)))]

lemma fifth (hm : 41 ≤ m) (lo : 35 ≤ c) : Choice m 3 13 c := by
  intro b n hn mono h0 top
  by_cases h : Window b n 0 14 c
  · exact ⟨0,14,by decide,h,by omega,by omega⟩
  by_cases h' : Window b n 1 15 c
  · exact ⟨1,15,by decide,h',by omega,by omega⟩
  have fail := first_failure lo mono h0 top h
  norm_num at fail
  have pos : 0 ≤ b 1 := h0 ▸ mono (by decide : 0 ≤ 1)
  have lb : n ≤ 4*b 2 := by linarith
  have more : 7*(2*n-b 2) < 60*(b 3-b 2) := by
    by_contra! le
    apply h'
    apply window_of_four lo mono h0 top
    norm_num
    linarith only [mul_le_mul_of_nonneg_right le (pos.trans (mono (by decide : 1 ≤ 2))),
      mul_nonneg pos (sub_nonneg.mpr (mono (by decide : 2 ≤ 3)))]
  have lim : 5*(n-b 3) ≤ 3*n := by linarith
  refine ⟨3,17,le_rfl,window_of_four lo mono h0 top ?_,by omega,by omega⟩
  norm_num
  have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr (top 3))) lim 2
  linarith only [sq,sq_nonneg n,sq_nonneg (61*(n-b 4)-34*(n-b 3)),
    mul_le_mul_of_nonneg_left (top 5) (sub_nonneg.mpr (mono (by decide : 3 ≤ 4)))]

/-- The long walks are only needed while their projections fit around the cycle. -/
def Room (m q c : ℕ) :=
  35 ≤ c ∧ 4*(q+1)+24 ≤ m ∧ ∀ j : ℕ, 3 ≤ j → m < 4*(q+1)+8*j → 25*m ≤ 2*c*j^2

def lengthCap (m q j : ℕ) := if 4*(q+1)+8*j ≤ m then 4*j-1 else m

lemma later (space : Room m q c) (hj : 3 ≤ j) :
    Choice m (2*j-2) (2*j+1+lengthCap m q j) c := by
  intro b n hn mono h0 top
  obtain ⟨i,hi,le⟩ := window b hn (by omega : 0 < j) mono h0 top
  let L := if 4*(q+1)+8*j ≤ m then 8*j-1 else m
  have bound : 25*L ≤ 2*c*j^2 := by
    unfold L
    split
    · have low := Nat.mul_le_mul_right (j^2) space.1
      have : 3*j ≤ j^2 := by simpa [sq] using Nat.mul_le_mul_right j hj
      rw [mul_assoc]
      omega
    · exact space.2.2 j hj (by omega)
  refine ⟨i,L,by omega,?_,?_,?_⟩
  · have rate : 20*(L:ℝ)*sin (π/(4*j))^2 ≤ c := by
      have lower : (3:ℝ) ≤ j := by exact_mod_cast hj
      have lim : 25*(L:ℝ) ≤ 2*c*(j:ℝ)^2 := by exact_mod_cast bound
      have trig : sin (π/(4*j))^2 ≤ (π/(4*j))^2 := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (by positivity)
        ((div_le_iff₀ (by positivity)).mpr (by nlinarith [pi_pos]))) (sin_le (by positivity)) 2
      apply le_trans (mul_le_mul_of_nonneg_left trig (by positivity : 0 ≤ 20*(L:ℝ)))
      field_simp
      have pi : π^2 ≤ 10 := by nlinarith [pi_lt_d2,pi_pos]
      linarith only [lim,mul_le_mul_of_nonneg_right pi (Nat.cast_nonneg (α:=ℝ) L)]
    have pos : 0 ≤ b (i+1) := h0 ▸ mono (Nat.zero_le _)
    have nz := pow_le_pow_left₀ (sub_nonneg.mpr (top (i+1))) (sub_le_self n pos) 2
    unfold Window
    linarith only [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 20*(L:ℝ)),
      mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr nz)]
  all_goals unfold L lengthCap; split <;> omega

end MasterThesis.Layers.Bridge.Rim
