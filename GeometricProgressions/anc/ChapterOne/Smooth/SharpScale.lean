module
public import ChapterOne.Smooth.RowWindow
public import ChapterOne.Simplex.Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The remainder after the first two terms is of exact order 4^(-d).
The additional omissions use only integer ratios, including powers of 2. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Strips
open Finset Filter Topology Density Exponents
variable {A : Set ℕ} {N d u : ℕ}

lemma baseline (hd : 2 ≤ d) (hf : IntFree A d) (hu : 0 < u) (N : ℕ) :
    F d (index d) (N/u) ≤ #(gaps A N u) := by
  obtain ⟨n,b,hw⟩ := width_exists d (N/u)
  rw [count_eq hd (index_spec d).1 (index_spec d).2 hw]
  exact axes_lower hw (axes_gaps (int_axes hf) hu N)

lemma row_two (hd : 2 ≤ d) (hf : IntFree A d) (hu : 0 < u)
    (hz : second d ≤ N/u) : 2 ≤ #((gaps A N u).filter fun z => z.2 = 0) := by
  classical
  let C := ((gaps A N u).filter fun z => z.2 = 0).image Prod.fst
  have cov : Covers (d+1) (mixed (d+1) 1 + 1) C := by
    intro a s hs fit
    obtain ⟨i,hi,miss⟩ := hf (u*2^a) (2^s) (by positivity)
      (one_lt_pow₀ (by decide) hs.ne')
    refine ⟨i,by omega,mem_image.mpr ⟨(a+s*i,0),mem_filter.mpr ⟨(mem_gaps hu).mpr ?_,rfl⟩,rfl⟩⟩
    simp only [pow_zero,mul_one]
    have he := second_eq hd
    rw [PrimeSet.W_prime Nat.prime_two (by omega)] at he
    have bound : 2^(a+s*i) ≤ N/u := by
      apply le_trans _ (he.le.trans hz)
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.mul_le_mul_left s hi
      rw [Nat.add_sub_cancel] at fit
      omega
    apply mem_filter.mpr
    rw [pow_add,pow_mul,← mul_assoc]
    rw [pow_add,pow_mul] at bound
    exact ⟨mem_Ioc.mpr ⟨by positivity,by
      rw [mul_assoc, Nat.mul_comm u]; exact (Nat.le_div_iff_mul_le hu).mp bound⟩,miss⟩
  exact le_trans (show 2 ≤ #C from mixed_lower (by omega) 1 cov) card_image_le

lemma split_gaps (hu : 0 < u) :
    #(gaps A N (u*3)) + #((gaps A N u).filter fun z => z.2 = 0) ≤ #(gaps A N u) := by
  rw [← card_filter_add_card_filter_not (s := gaps A N u) (fun z => z.2 = 0),add_comm]
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn (fun z => (z.1,z.2+1))
  · rintro ⟨x,y⟩ h
    have e : u*(2^x*3^(y+1)) = u*3*(2^x*3^y) := by rw [pow_succ]; ac_rfl
    exact mem_filter.mpr ⟨(mem_gaps hu).mpr (e.symm ▸ (mem_gaps (by positivity)).mp h),
      Nat.succ_ne_zero _⟩
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ h
    simpa using h

theorem int_window (hd : 2 ≤ d) (hf : IntFree A d) (hu : 0 < u)
    (lo : 3 * pivot d ≤ N/u) (hi : N/u < 4 * pivot d) :
    F d (index d) (N/u) + 1 ≤ #(gaps A N u) := by
  have a := (level_le_iff d (index d) (N/u/3) (slot d)).mp
    ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by rw [mul_comm]; exact lo))
  rw [Nat.div_div_eq_div_mul] at a
  have e := window_count hi
  have b := baseline hd hf (show 0 < u*3 by positivity) N
  have c := row_two hd hf hu ((pivot_bounds d).2.1.trans lo)
  have h := split_gaps (A := A) (N := N) hu
  omega

theorem integer_bound (hd : 2 ≤ d) :
    integerAlpha d ≤ 1 - defect d (index d) - bonus d := by
  classical
  have pos := (pivot_bounds d).1
  let a := 3 * pivot d
  let b := 4 * pivot d
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have eq : bonus d = weight 6 / a - weight 6 / b := by
    norm_num [weight,show Nat.totient 6 = 2 by decide,bonus,a,b]
    field_simp
    ring
  apply csSup_le
  · exact ⟨upperDensity ∅,∅,fun _ _ _ _ => ⟨0,by omega,by simp⟩,rfl⟩
  rintro _ ⟨A,hf,rfl⟩
  have lim := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((packingLimit d (index d)).add (initialLimit 6 a (by decide) ha)).sub
      (initialLimit 6 b (by decide) hb))
  rw [eq,show 1 - defect d (index d) - (weight 6 / a - weight 6 / b) =
    1 - (defect d (index d) + weight 6 / a - weight 6 / b) by ring,← lim.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) lim.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not, Nat.card_Ioc, Nat.sub_zero]
  have cmp : (∑ u ∈ seeds 6 0 n, F d (index d) (n/u)) + #(seeds 6 0 (n/a)) ≤
      #(holes A n) + #(seeds 6 0 (n/b)) := by
    rw [holes_eq_sum,← threshold_count _ _ _ ha,← threshold_count _ _ _ hb,
      card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro u hu
    have hu' := (mem_Ioc.mp (mem_filter.mp hu).1).1
    have := baseline hd hf hu' n
    have extra := int_window (N := n) hd hf hu'
    unfold a b
    split_ifs <;> omega
  rw [le_sub_iff_add_le,← add_div,← sub_div,← add_div,div_le_iff₀ (by positivity),one_mul,
    ← add_sub_assoc,sub_le_iff_le_add]
  exact_mod_cast (show countA A n + ((∑ u ∈ seeds 6 0 n, F d (index d) (n/u)) +
    #(seeds 6 0 (n/a))) ≤ n + #(seeds 6 0 (n/b)) by omega)

theorem sharp_remainder (a : ℕ → ℝ) (ha : ∀ d, a d = alpha (d+1) ∨ a d = integerAlpha d) :
    ∀ᶠ d in atTop,
      1/(72*4^d) ≤ 1 - a d - (1/2^(d+1) + coefficient d / 3^d) ∧
      1 - a d - (1/2^(d+1) + coefficient d / 3^d) ≤ (1+tailC)/4^d := by
  filter_upwards [sandwich,expansion a ha,eventually_ge_atTop 2] with d bounds old hd
  refine ⟨?_,old.2⟩
  have ha' : a d ≤ integerAlpha d := (ha d).elim
    (fun h => h.le.trans bounds.2.1) (fun h => h.le)
  have h := second_le d
  have hb : 1/(72*4^d : ℝ) ≤ bonus d := by
    refine le_trans (one_div_le_one_div_of_le ?_ ?_) (bonus_lower d)
    · unfold second
      positivity
    · have hc : (second d : ℝ) ≤ 4^d * 2 := by exact_mod_cast h
      linarith only [hc]
  rw [← defect_formula]
  linarith only [hb,ha',integer_bound hd]

end MasterThesis.Simplex.Strips
