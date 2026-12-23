module
public import ChapterOne.Smooth.GridTail
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The horizontal rows above the first k rows are available in addition to
the two-prime packing. Splicing before the second ternary threshold keeps
the entire ternary correction. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Strips
open Finset Density Filter Topology Propagation
variable {d X L M : ℕ}

def start (d i : ℕ) := 2^d * 3^(d+1+i)

def rows (d M X : ℕ) := #((range M).filter fun i => start d i ≤ X)

def mass (d M : ℕ) := ∑ i ∈ range M, 1 / (start d i : ℝ)

/-- Every progression used for F lives at height at most d. -/
lemma bottom (hd : 2 ≤ d) {C : Finset (ℕ × ℕ)} (cov : GridCover d X C) :
    F d (index d) X ≤ #(C.filter fun z => z.2 ≤ d) := by
  obtain ⟨n,b,hw⟩ := width_exists d X
  rw [count_eq hd (index_spec d).1 (index_spec d).2 hw]
  let A := C.filter (fun z => z.2 ≤ d)
  let left := fun p : ℕ × ℕ => p.1 < n
  have hc := cov.axes_diag.1
  have hv : range n ⊆ (A.filter left).image Prod.fst := by
    intro i hi
    have hin := mem_range.mp hi
    obtain ⟨t,ht,hit⟩ := hc.2 i 0 ((hw.1 i).mp hin)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨hit,by simpa using ht⟩,hin⟩,rfl⟩
  have hh : range b ⊆ (A.filter (fun p => ¬left p)).image Prod.snd := by
    intro j hj
    have ok := (hw.2 j).mp (mem_range.mp hj)
    have low : j ≤ d := by
      by_contra! far
      have bad := (hw.1 n).mpr (calc
        2^n*3^d ≤ 2^(d+n)*3^j := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) far.le)
        _ ≤ X := ok)
      omega
    obtain ⟨t,_,ht⟩ := hc.1 n j ok
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,low⟩,
      not_lt.mpr (Nat.le_add_right n t)⟩,rfl⟩
  change b+n ≤ #A
  rw [Nat.add_comm,← card_filter_add_card_filter_not (s := A) left]
  simpa only [card_range] using Nat.add_le_add ((card_le_card hv).trans card_image_le)
    ((card_le_card hh).trans card_image_le)

/-- Removing the bottom k rows leaves an exact translated simplex. -/
theorem strip_recursion (hd : 2 ≤ d) (X : ℕ) :
    F d (index d) X + gridTau d (X / 3^(d+1)) ≤ gridTau d X := by
  obtain ⟨C,_,eq,hc⟩ := gridTau_spec d X
  let U := C.filter fun z => ¬z.2 ≤ d
  let D := U.image (fun z => (z.1,z.2-(d+1)))
  have top : GridCover d (X / 3^(d+1)) D := by
    rintro p ⟨h,v,w,ne,linear⟩
    let q := fun t => ((p t).1,(p t).2+(d+1))
    have ok : IsGridAP d X q := by
      refine ⟨?_,v,w,ne,?_⟩
      · intro t ht
        apply mem_grid.mpr
        dsimp [q]
        rw [pow_add,← mul_assoc]
        exact (Nat.le_div_iff_mul_le (by positivity)).mp (mem_grid.mp (h t ht))
      intro t ht
      obtain ⟨a,b⟩ := linear t ht
      simp only [q,Nat.cast_add]
      exact ⟨a,by omega⟩
    obtain ⟨t,ht,hit⟩ := hc q ok
    exact ⟨t,ht,mem_image.mpr ⟨q t,mem_filter.mpr ⟨hit,by dsimp [q]; omega⟩,by simp [q]⟩⟩
  rw [← eq,← card_filter_add_card_filter_not (s := C) (fun z => z.2 ≤ d)]
  exact Nat.add_le_add (bottom hd hc) ((gridTau_le top).trans card_image_le)

theorem strips_lower (hd : 2 ≤ d) (M : ℕ) :
    Lower 6 (d+1) (fun X => F d (index d) X + rows d M X) := by
  constructor
  · intro x y h
    exact Nat.add_le_add ((grid_lower_cost hd).mono h)
      (card_le_card (fun i hi => mem_filter.mpr
        ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h⟩))
  intro X
  rw [tau_six (by omega)]
  apply le_trans _ (strip_recursion hd X)
  apply Nat.add_le_add_left
  obtain ⟨C,_,eq,hc⟩ := gridTau_spec d (X / 3^(d+1))
  have sub : (range M).filter (fun i => start d i ≤ X) ⊆ C.image Prod.snd := by
    intro i hi
    have ge := (mem_filter.mp hi).2
    unfold start at ge
    rw [Nat.add_comm (d+1),pow_add,← mul_assoc] at ge
    obtain ⟨t,_,ht⟩ := hc.axes_diag.1.1 0 i
      ((Nat.le_div_iff_mul_le (by positivity)).mpr ge)
    exact mem_image.mpr ⟨_,ht,rfl⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq eq

lemma rows_full (h : ∀ i < L, start d i ≤ X) : rows d L X = L := by
  rw [rows,filter_true_of_mem (fun i hi => h i (mem_range.mp hi)),card_range]

lemma rows_mean (d M : ℕ) : Mean 6 (rows d M) (mass d M) := by
  have e (n : ℕ) : total 6 (rows d M) n = ∑ i ∈ range M, #(seeds 6 0 (n/start d i)) := by
    unfold total rows
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← card_filter,threshold_count _ _ _ (by unfold start; positivity)]
  unfold Mean mass
  simpa only [e,Nat.cast_sum,mul_sum,one_mul,div_eq_mul_inv,sum_mul] using
    (tendsto_finsetSum (range M) fun i _ =>
      initialLimit 6 (start d i) (by decide) (by unfold start; positivity))

def edge (d : ℕ) := 3 ^ Exponents.mixed (d+1) 1

lemma edge_iff (hd : 2 ≤ d) (x : ℕ) : edge d ≤ x ↔ 1 < PrimeSet.tau 3 (d+1) x := by
  rw [← PrimeSet.W_le_iff (by decide : 1 < 3) (Nat.succ_pos d),
    PrimeSet.W_prime Nat.prime_three (by omega)]
  rfl

/-- Rows below half the second ternary threshold contribute their full
reciprocals. The last row may be used just up to that threshold. -/
def gain (d L M : ℕ) :=
  (mass d M - ((M-L : ℕ) : ℝ) / edge d) / 3

theorem strip_series_to (hd : 2 ≤ d) (safe : ∀ i < L, 2 * start d i ≤ edge d)
    (lm : L ≤ M) {u : ℕ → ℕ} (hτ : Lower 6 (d+1) u)
    (high : ∀ x, edge d ≤ x → PrimeSet.tau 6 (d+1) x ≤ u x)
    (low : ∀ x, x < edge d → F d (index d) x + rows d M x ≤ u x) :
    defect d (index d) + (ternaryGain d + gain d L M) ≤
      weight 6 * series u := by
  let f := fun x => F d (index d) x + rows d L x
  let g := spliceFace 2 3 (d+1) 1 f
  have hf : Lower 6 (d+1) f := strips_lower hd L
  have growth (x : ℕ) (h : 1 < PrimeSet.tau 3 (d+1) x) : f x ≤ f (x/2)+1 := by
    have he := (edge_iff hd x).mpr h
    have u (i) (hi : i < L) := safe i hi
    have a := rows_full (L := L) (d := d) (X := x/2) (fun i hi => by have := u i hi; omega)
    have b := rows_full (L := L) (d := d) (X := x) (fun i hi => by have := u i hi; omega)
    unfold f
    have := grid_growth d (index d) x
    omega
  have pair := face_tail_splice Nat.prime_two (by decide : 0 < 3) (by decide)
      (Nat.succ_pos d) hf growth
  have hg : Lower 6 (d+1) g := pair.1
  have step (x : ℕ) : g x + rows d M x ≤ u x + rows d L x +
      (if edge d ≤ x then M-L else 0) := by
    unfold g spliceFace f
    by_cases h : edge d ≤ x
    · have hx := (edge_iff hd x).mp h
      rw [ite_eq_right (by omega),ite_eq_left h]
      have a := rows_full (L := L) (d := d) (X := x) (fun i hi => by have := safe i hi; omega)
      have b : rows d M x ≤ M := (card_filter_le _ _).trans (card_range _).le
      change PrimeSet.tau 6 (d+1) x + _ ≤ _
      have := high x h
      omega
    have hx := mt (edge_iff hd x).mpr h
    rw [ite_eq_left (by omega),ite_eq_right h]
    have := low x (by omega)
    omega
  have pos : 0 < edge d := by unfold edge; positivity
  have bound (n : ℕ) : total 6 g n + total 6 (rows d M) n ≤
      total 6 u n + total 6 (rows d L) n +
        (M-L) * #(seeds 6 0 (n/edge d)) := by
    have h := sum_le_sum (s := seeds 6 0 n) fun a _ => step (n/a)
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,
      smul_eq_mul,threshold_count _ _ _ pos,Nat.mul_comm _ (M-L)] at h
    exact h
  have cmp : weight 6 * series g + weight 6 * mass d M ≤
      weight 6 * series u + weight 6 * mass d L +
        (M-L : ℕ) * (weight 6 / edge d) := by
    apply le_of_tendsto_of_tendsto'
      ((hg.mean (Nat.succ_pos d) (by decide : 0 < 6) (dvd_refl _)).add (rows_mean d M))
      (((hτ.mean (Nat.succ_pos d) (by decide : 0 < 6) (dvd_refl _)).add (rows_mean d L)).add
       ((initialLimit 6 (edge d) (by decide) pos).const_mul ((M-L : ℕ) : ℝ)))
    intro n
    simp only [← mul_div_assoc,← add_div,← Nat.cast_mul,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bound n)) (by positivity)
  have eq : defect d (index d) + weight 6 * mass d L = weight 6 * series f := by
    apply tendsto_nhds_unique _ (hf.mean (Nat.succ_pos d) (by decide : 0 < 6) (dvd_refl _))
    have packing := (packingLimit d (index d)).add (rows_mean d L)
    simp only [total] at packing ⊢
    simpa only [f,sum_add_distrib,Nat.cast_add,add_div] using packing
  have tail : (1-1/(2:ℝ)) * series f + series (excess 3 (d+1) 1) ≤
      (1-1/(2:ℝ)) * series g := by simpa only [Nat.cast_ofNat] using pair.2
  have w : weight 6 = 1/3 := by norm_num [weight,show Nat.totient 6 = 2 by decide]
  rw [w] at cmp eq ⊢
  unfold ternaryGain gain
  simp only [div_eq_mul_inv] at cmp eq tail ⊢
  linarith only [cmp,eq,tail]

theorem strip_series (hd : 2 ≤ d) (safe : ∀ i < L, 2 * start d i ≤ edge d)
    (lm : L ≤ M) :
    defect d (index d) + (ternaryGain d + gain d L M) ≤
      weight 6 * series (PrimeSet.tau 6 (d+1)) := by
  exact strip_series_to hd safe lm ⟨PrimeSet.tau_mono _ (Nat.succ_pos d),fun _ => le_rfl⟩
    (fun _ _ => le_rfl) (fun x _ => (strips_lower hd M).le x)

theorem strip_upper (hd : 2 ≤ d) (safe : ∀ i < L, 2 * start d i ≤ edge d) (lm : L ≤ M) :
    alpha (d+1) ≤ axesBound d - ternaryGain d - gain d L M - Rescale.gain d := by
  rw [sub_sub (axesBound d)]
  exact grid_upper_of_series hd (strip_series hd safe lm)

/-- The second omission on the ternary axis first occurs at this scale. -/
theorem edge_eq (hd : 2 ≤ d) :
    edge d = 3^(2*d + (d+1)%2) := by
  unfold edge
  congr 1
  by_cases even : (d+1)%2 = 0
  · rw [even,add_zero]
    refine le_antisymm ?_ (Vertical.second hd (by decide))
    have mf : (d+1).minFac = 2 := by
      have lo := (Nat.minFac_prime (by omega : d+1 ≠ 1)).two_le
      have up := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (Nat.dvd_of_mod_eq_zero even)
      omega
    apply Exponents.mixed_le (by omega)
    intro C hc
    have eq : Exponents.threshold (d+1) = 2*d+1 := by simp [Exponents.threshold,mf]
    rw [← eq] at hc
    have := Exponents.threshold_lower (by omega) hc
    omega
  rw [show (d+1)%2 = 1 by omega]
  apply le_antisymm
  · apply Exponents.mixed_le (by omega)
    intro C hc
    have h := hc.blocks (a := 0) (r := 2) (by omega) (by omega)
    exact h.trans (card_filter_le _ _)
  by_contra! small
  have cover : Exponents.Covers (d+1) (Exponents.mixed (d+1) 1 + 1) {d} := by
    intro a s hs fit
    rw [Nat.add_sub_cancel] at fit
    by_cases one : s = 1
    · subst s; rw [one_mul] at fit
      exact ⟨d-a,by omega,by rw [mem_singleton,one_mul]; omega⟩
    have two : s = 2 := by
      by_contra! no
      have := Nat.mul_le_mul_right d (show 3 ≤ s by omega)
      omega
    subst s
    exact ⟨d/2,by omega,by rw [mem_singleton]; omega⟩
  have := Exponents.mixed_lower (by omega) 1 cover
  rw [card_singleton] at this
  omega

theorem first_safe (hd : 5 ≤ d) : 2 * start d 0 ≤ edge d := by
  have h : 6*2^d ≤ 3^d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ d _ ih =>
      rw [pow_succ,pow_succ]
      omega
  rw [edge_eq (by omega),start,add_zero,pow_succ]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.le_add_right (2*d) ((d+1)%2)))
  rw [two_mul d,pow_add]
  calc
    _ = (6*2^d)*3^d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- Uniform explicit improvement for length at least six. -/
theorem first_row (hd : 5 ≤ d) :
    alpha (d+1) ≤ axesBound d - ternaryGain d - 1/(3*(start d 0 : ℝ)) - Rescale.gain d := by
  have h := strip_upper (d := d) (L := 1) (M := 1) (by omega)
    (fun i hi => by rw [show i = 0 by omega]; exact first_safe hd) le_rfl
  have eq : gain d 1 1 = 1/(3*(start d 0 : ℝ)) := by
    simp only [gain,mass,sum_range_one,Nat.sub_self,Nat.cast_zero,zero_div,sub_zero]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rwa [eq] at h

/-- Corrections for the four columns of the general comparison table. -/
theorem short_rows :
    (alpha 3 ≤ axesBound 2 - ternaryGain 2 - 1/324 - Rescale.gain 2) ∧
    (alpha 4 ≤ axesBound 3 - ternaryGain 3 - 1/17496 - Rescale.gain 3) ∧
    (alpha 5 ≤ axesBound 4 - ternaryGain 4 - 23/236196 - Rescale.gain 4) ∧
    (alpha 6 ≤ axesBound 5 - ternaryGain 5 - 1/69984 - Rescale.gain 5) := by
  have one (d : ℕ) (h : 2 * start d 0 ≤ edge d) (i : ℕ) (hi : i < 1) :
      2 * start d i ≤ edge d := by rw [show i = 0 by omega]; exact h
  refine ⟨?_,?_,?_,?_⟩
  · have h := strip_upper (M := 1) (by decide : 2 ≤ 2)
      (one 2 (by rw [edge_eq le_rfl]; decide)) le_rfl
    have e : gain 2 1 1 = 1/324 := by norm_num [gain,mass,start,sum_range_succ]
    rwa [e] at h
  · have h := strip_upper (L := 0) (M := 1) (by decide : 2 ≤ 3) (by intros; omega) (by decide)
    have e : gain 3 0 1 = 1/17496 := by
      rw [gain,edge_eq (by decide)]
      norm_num [mass,start,sum_range_succ]
    rwa [e] at h
  · have h := strip_upper (M := 2) (by decide : 2 ≤ 4)
      (one 4 (by rw [edge_eq (by decide)]; decide)) (by decide)
    have e : gain 4 1 2 = 23/236196 := by
      rw [gain,edge_eq (by decide)]
      norm_num [mass,start,sum_range_succ]
    rwa [e] at h
  · have h := first_row (by decide : 5 ≤ 5)
    norm_num [start] at h ⊢
    exact h

theorem length_22 :
    alpha 22 ≤ axesBound 21 - ternaryGain 21 - 1093/143928333151519113216 - Rescale.gain 21 := by
  have safe (i : ℕ) (hi : i < 7) : 2 * start 21 i ≤ edge 21 := by
    rw [edge_eq (by decide)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show 21+1+i ≤ 21+1+6 by omega)))).trans (by decide)
  have h := strip_upper (by decide : 2 ≤ 21) safe le_rfl
  have eq : gain 21 7 7 = 1093/143928333151519113216 := by
    norm_num [gain,mass,start,sum_range_succ]
  rwa [eq] at h

end MasterThesis.Simplex.Strips
