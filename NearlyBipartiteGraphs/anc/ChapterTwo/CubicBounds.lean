module
public import ChapterTwo.SignedPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Cubic
open SimpleGraph Finset Real Filter
open scoped Classical

/-- The input to the subdivision argument. The implicit constant for
short-cycle losses is independent of both parameters. -/
def SourceWith (g : ℕ → ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
    ∃ G : SimpleGraph (Fin (5000*m)), Subcubic G ∧ Thin G (g k) ∧
      ∃ σ : G.edgeFinset → Fin 2, Resistant G.edgeFinset σ (a*(5000*m)-C*2^k)

abbrev Source := SourceWith id

theorem elementary : Source 0.0922 := by
  refine ⟨5,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  intro k hk
  obtain ⟨G,hg,ht,lo,hi⟩ := base (Fin (5000*m)) k hk
  rw [Fintype.card_fin] at lo hi
  obtain ⟨σ,hσ⟩ := signing G.edgeFinset m hm (Fintype.card_fin _) (by omega)
  refine ⟨G,hg,ht,σ,?_⟩
  intro c
  have h := hσ c
  have h' : 461*m ≤ #(faults G.edgeFinset σ c) + 5*2^k := by omega
  have hh : 461*(m:ℝ) ≤ (#(faults G.edgeFinset σ c):ℝ) + 5*2^k := by exact_mod_cast h'
  linarith

lemma fit {α β d ε L : ℝ} {n m k l : ℕ} (hp : 0 < ε) (hl : 0 < L)
    (ha : 0.9 ≤ α) (hβ : 0 < β) (had : α ≤ d*β) (hcost : 2.5*α/221+1.5*d ≤ 1)
    (hn : 221*(L/ε) ≤ (n:ℝ)) (hm : 5000*(m:ℝ) ≤ α*(L/ε))
    (hk : β*L ≤ (k:ℝ)) (hu : (l:ℝ) ≤ ε*n/k + 1) :
    5000*m + 7500*m*l ≤ n := by
  have hα : 0 < α := by linarith
  have hd : 0 < d := pos_of_mul_pos_left (hα.trans_le had) hβ.le
  have h₁ : 5000*(m:ℝ)*ε ≤ α*L := by
    exact (le_div_iff₀ hp).mp (by rwa [mul_div_assoc])
  have h₂ : 221*(5000*(m:ℝ)) ≤ α*n := by linarith [mul_le_mul_of_nonneg_left hn hα.le]
  have hpos : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have h₃ : ((l:ℝ)-1)*k ≤ ε*n := (le_div_iff₀ hpos).mp (by linarith)
  have h₄ : 5000*(m:ℝ)*(l-1) ≤ d*n := by
    apply le_of_mul_le_mul_right _ hpos
    have h₅ : α*L ≤ d*k := by
      linarith only [mul_le_mul_of_nonneg_right had hl.le,mul_le_mul_of_nonneg_left hk hd.le]
    linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 5000*(m:ℝ)),
      mul_le_mul_of_nonneg_right (h₁.trans h₅) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h : 5000*(m:ℝ) + 7500*m*l ≤ n := by
    linarith only [h₂,h₄,mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact_mod_cast h

def Lower (b : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ n : ℕ, 221 * (log (κ/ε) / ε) ≤ n →
      Witness n (ε*n) (b * (log (κ/ε) / ε))

theorem amplifyWith {g : ℕ → ℕ} {α β d a b : ℝ} (hs : SourceWith g a)
    (ha : 0 < a) (hb : b < α*a) (hα : 0.9 ≤ α) (hβ : 0 < β)
    (had : α ≤ d*β) (hcost : 2.5*α/221+1.5*d ≤ 1)
    (hgrow : ∀ k : ℕ, β*k ≤ 1.4426*(g k:ℝ)) :
    Lower b := by
  obtain ⟨C,hC,hs⟩ := hs
  obtain ⟨M,hM⟩ := eventually_atTop.mp hs
  intro κ hκ
  have hd := sub_pos.mpr hb
  have hαp : 0 < α := by linarith
  let B := 10000*((M:ℝ)+1) + (5000*a+2*C*κ)/(α*a-b)
  refine ⟨min 1 (κ/exp B),by positivity,?_⟩
  intro ε hp he n hn
  let L := log (κ/ε)
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
  have hB : B ≤ L := by
    apply exp_le_exp.mp
    unfold L
    rw [exp_log (by positivity)]
    exact (le_div_iff₀ hp).mpr (by linarith [(le_div_iff₀ (exp_pos B)).mp he₂])
  have hl : 10000*((M:ℝ)+1) ≤ L := by
    unfold B at hB
    linarith [show 0 < (5000*a+2*C*κ)/(α*a-b) by positivity]
  have hL : 0 < L := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  let m := ⌊α*(L/ε)/5000⌋₊
  let k := ⌈1.4426*L⌉₊
  have hm : M+1 ≤ m := by
    apply Nat.le_floor
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hα (by positivity : 0 ≤ L/ε),hl,
      le_div_self hL.le hp he₁,Nat.cast_nonneg (α:=ℝ) M]
  have hk : 1.4426*L ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : 2 ≤ k := by
    have : (2:ℝ) ≤ k := by linarith [Nat.cast_nonneg (α:=ℝ) M]
    exact_mod_cast this
  have hkβ : β*L ≤ (g k:ℝ) := by
    linarith only [hgrow k,mul_le_mul_of_nonneg_left hk hβ.le]
  have ht : (0:ℝ) < g k := lt_of_lt_of_le (by positivity) hkβ
  change 221*(L/ε) ≤ (n:ℝ) at hn
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  let l := ⌈ε*n/g k⌉₊
  have hl' : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hlen : ε*n ≤ (g k:ℝ)*l := by
    rw [mul_comm (g k:ℝ)]
    exact (div_le_iff₀ ht).mp (Nat.le_ceil (ε*n/g k))
  have hf := fit (m:=m) hp hL hα hβ had hcost hn (by
    have : (m:ℝ) ≤ α*(L/ε)/5000 := Nat.floor_le (by positivity)
    linarith) hkβ (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε*n/g k)).le
  have hm' : 0 < m := by omega
  have : Nonempty (Fin (5000*m)) := Fintype.card_pos_iff.mp (by simp; omega)
  obtain ⟨G,hg,htg,σ,hr⟩ := hM m (by omega) k hk'
  have hedges : #G.edgeFinset ≤ 7500*m := by
    have h := sum_le_sum (s:=univ) (fun v _ => hg v)
    rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    omega
  obtain ⟨V,inst,H,hv,hc,hh⟩ := realize hg htg hr hl' hlen (by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right l hedges) _).trans hf)
  have pow : (2:ℝ)^k ≤ 2*(κ/ε) := by
    calc
      _ = exp (↑k * log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
      _ ≤ exp (L + log 2) := by
        apply exp_le_exp.mpr
        have ku : (k:ℝ) ≤ 1.4426*L+1 := (Nat.ceil_lt_add_one (by positivity)).le
        linarith [mul_le_mul_of_nonneg_right ku (log_pos (by norm_num : (1:ℝ)<2)).le,
          mul_lt_mul_of_pos_right log_two_lt_d9 hL]
      _ = 2*(κ/ε) := by unfold L; rw [exp_add,exp_log (by positivity),exp_log (by norm_num)]; ring
  have loss : 5000*a + C*(2*(κ/ε)) ≤ (α*a-b)*(L/ε) := by
    have h : (5000*a+2*C*κ)/(α*a-b) ≤ L := by
      unfold B at hB
      linarith [Nat.cast_nonneg (α:=ℝ) M]
    field_simp
    linarith [(div_le_iff₀ hd).mp h,mul_le_mul_of_nonneg_left he₁ ha.le]
  refine ⟨V,inst,H,hv,hc,?_⟩
  intro S c h
  apply le_trans _ (hh S c h)
  have hmlo : α*(L/ε)/5000 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [loss,mul_le_mul_of_nonneg_left pow hC.le,mul_lt_mul_of_pos_left hmlo ha]

theorem amplify {a b : ℝ} (hs : Source a) (ha : 0 < a) (hb : b < 0.9513*a) :
    Lower b := by
  apply amplifyWith (β:=1.4426) (d:=0.65944) hs ha hb <;> norm_num

theorem vertex_lower : Lower 0.0877 :=
  amplify elementary (by norm_num) (by norm_num)

/-- This second result explicitly requires the external cubic graph estimate. -/
theorem from_maxcut (h : Source 0.11415) : Lower 0.1085 :=
  amplify h (by norm_num) (by norm_num)

/-- The larger girth available at cost O(2^k) from small cubic graphs. -/
def target (k : ℕ) := 4*((k+2)/3)

def CageInput : Prop :=
  ∃ D : ℕ, ∀ m k : ℕ, 2 ≤ k →
    ∃ G : SimpleGraph (Fin (5000*m)), Subcubic G ∧ Thin G (target k) ∧
      7500*m ≤ #G.edgeFinset + D*2^k

theorem cage_signing (h : CageInput) : SourceWith target 0.0922 := by
  obtain ⟨D,h⟩ := h
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  intro k hk
  obtain ⟨G,hg,ht,lo⟩ := h m k hk
  have hi := sum_le_sum (s:=univ) (fun v _ => hg v)
  rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hi
  obtain ⟨σ,hσ⟩ := signing G.edgeFinset m hm (Fintype.card_fin _) (by omega)
  refine ⟨G,hg,ht,σ,?_⟩
  intro c
  have hc := hσ c
  have h' : 461*m ≤ #(faults G.edgeFinset σ c) + D*2^k := by omega
  have hh : 461*(m:ℝ) ≤ (#(faults G.edgeFinset σ c):ℝ) + D*(2:ℝ)^k := by exact_mod_cast h'
  linarith [show (0:ℝ) ≤ 2^k by positivity]

theorem from_cages (h : CageInput) : Lower 0.1165 := by
  apply amplifyWith (α:=1.2636) (β:=1.9234) (d:=0.657) (cage_signing h)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro k
    have H : 4*(k:ℝ) ≤ 3*target k := by
      exact_mod_cast (show 4*k ≤ 3*target k by unfold target; omega)
    linarith [Nat.cast_nonneg (α:=ℝ) k]

end MasterThesis.LowerBound.Cubic
