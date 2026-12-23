module
public import MixedVanDerWaerden.Scan
public import MixedVanDerWaerden.Strips
public import MixedVanDerWaerden.Four
public import MixedVanDerWaerden.Additive
public import MixedVanDerWaerden.StarEight
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bounds for a family of rectangles using four columns at each end. -/
@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset

variable {p b n : ℕ}

private def core (p b : ℕ) := (range b).image (fun i => p+3-1+i*p)
private def band (p b : ℕ) := insert (p+6) (((range b) ×ˢ (range 4)).image
  (fun ij => p+2+ij.1*p+ij.2))

private lemma three_steps (hr : p % 6 = 1) (u : ℕ) (hu : p < u) (hk : u ≤ p+3) :
    ∃ d, 2 ≤ d ∧ d ≤ 3 ∧ d ∣ u := by
  by_cases mid : u = p+2
  · exact ⟨3,by decide,by decide,by omega⟩
  · exact ⟨2,by decide,by decide,by omega⟩

private lemma small_row (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 3 ≤ b)
    (hn : n = (b+1)*p+5) {C : Finset ℕ} (hc : Covers (p+3) n C) (sub : ∀ z ∈ C, z < n)
    (le : #C ≤ b) : #C = b ∧ C = core p b := by
  refine rigid (k := p+3) (b := b) (n := n) (D := 3) (g := p) (e := 3)
    (by omega) (by decide) hb rfl (by change 15 < p+3; omega) (three_steps hr) ?_ hc sub le
  have := Nat.le_mul_of_pos_left p (show 0 < b by omega)
  rw [Nat.succ_mul] at hn
  rw [Nat.sub_mul,one_mul]
  omega

private lemma extreme {C : Finset ℕ} {f : ℕ → ℕ} (hl : 19 ≤ p)
    (hr : p % 6 = 1) (big : 2*(p+3) ≤ n) (hc : Covers (p+3) n C)
    (one : #(C ∩ range 4) ≤ 1) (pos : 0 < #(C ∩ range 4))
    (limit : ∀ i < b, f i ≤ 8)
    (describe : ∀ z ∈ C, 4 ≤ z → z < 2*p+6 → ∃ i < b, z + f i = p+6+i*p)
    (next : ∀ i, i+1 < b → f i ≤ f (i+1)) (i : ℕ) (hi : i < b) (first : i ≠ 0) :
    0 < f i := by
  by_contra! positive
  have mono (i : ℕ) (hi : i < b) : f 0 ≤ f i ∧ (0 < i → f 1 ≤ f i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := next i hi
      have := ih (by omega)
      by_cases h : i = 0
      · subst i; exact ⟨this.1.trans (next 0 hi),fun _ => le_rfl⟩
      omega
  obtain ⟨m,hm⟩ := card_pos.mp pos
  have lt := mem_range.mp (mem_inter.mp hm).2
  have only (u : ℕ) (hu : u ∈ C) (small : u < 2*p+6) : u = m ∨ u = p+6 := by
    by_cases h : u < 4
    · exact Or.inl (card_le_one.mp one _ (mem_inter.mpr ⟨hu,mem_range.mpr h⟩) _ hm)
    obtain ⟨j,hj,eu⟩ := describe u hu (by omega) small
    have := limit j hj
    have mm := mono i hi
    have jlt : j < 2 := by
      by_contra! large
      have := Nat.mul_le_mul_right p large
      omega
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp only [zero_mul,one_mul] at eu <;> omega
  obtain ⟨r,hr,h₁⟩ := hc (m+1) 1 (by decide) (by omega)
  have := only _ h₁ (by omega)
  obtain ⟨s,hs,h₂⟩ := hc 0 2 (by decide) (by omega)
  have := only _ h₂ (by omega)
  omega

/-- All but one point of a light row meeting the first four columns
belong to four translates of the rigid cover and one extra column. -/
private lemma early (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 3 ≤ b)
    (hn : n = (b+1)*p+5) {C : Finset ℕ} (hc : Covers (p+3) n C) (sub : ∀ z ∈ C, z < n)
    (le : #C ≤ b+1) (pos : 0 < #(C ∩ range 4)) :
    #(C ∩ range 4) ≤ 1 ∧ #(C \ band p b) ≤ 1 := by
  have big : 2*(p+3) ≤ n := by
    have := Nat.mul_le_mul_right p (show 4 ≤ b+1 by omega)
    omega
  let S := C \ range 4
  let T := S.image (fun z => z-4)
  have parts : #S + #(C ∩ range 4) = #C := card_sdiff_add_card_inter _ _
  have ge (z : ℕ) (hz : z ∈ S) : 4 ≤ z := by
    have := (mem_sdiff.mp hz).2
    simp only [mem_range] at this
    omega
  have hT : Covers (p+3) (n-4) T := by
    intro a s hs h
    obtain ⟨i,hi,hit⟩ := hc (a+4) s hs (by omega)
    exact ⟨i,hi,mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hit,by simp only [mem_range]; omega⟩,
      by omega⟩⟩
  have subT : ∀ z ∈ T, z < n-4 := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have := sub u (mem_sdiff.mp hu).1
    omega
  have size : #T ≤ #S := card_image_le
  obtain ⟨count,f,limit,_,all,next⟩ :=
    stability (k := p+3) (n := n-4) (D := 3) (b := b) (g := p) (e := 3) (t := 4)
      (by omega) (by decide) hb rfl (by change 19 < p+3; omega) (three_steps hr)
      (by omega) hT subT (by omega)
  have describe (z : ℕ) (hz : z ∈ S) : ∃ i < b, z + f i = p+6+i*p := by
    obtain ⟨i,hi,eq⟩ := all _ (mem_image.mpr ⟨z,hz,rfl⟩ : z-4 ∈ T)
    have := ge z hz
    exact ⟨i,hi,by omega⟩
  have one : #(C ∩ range 4) ≤ 1 := by omega
  have inBand (z : ℕ) (hz : z ∈ S) : z ∈ band p b := by
    obtain ⟨i,hi,eq⟩ := describe z hz
    have lim := limit i hi
    by_cases positive : 0 < f i
    · apply mem_insert_of_mem
      exact mem_image.mpr ⟨(i,4-f i),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr
        (by change 4-f i < 4; omega)⟩,by dsimp; omega⟩
    by_cases first : i = 0
    · have : z = p+6 := by subst i; rw [zero_mul] at eq; omega
      exact this.symm ▸ mem_insert_self _ _
    exact (positive (extreme hl hr big hc one pos (fun j hj => (limit j hj).trans (by decide))
      (fun u hu h _ => describe u (mem_sdiff.mpr ⟨hu,by simp only [mem_range]; omega⟩))
      (fun j hj => (next j hj).1) i hi first)).elim
  refine ⟨one,(card_le_card ?_).trans one⟩
  intro z hz
  obtain ⟨h,miss⟩ := mem_sdiff.mp hz
  exact mem_inter.mpr ⟨h,Classical.byContradiction fun no => miss (inBand z (mem_sdiff.mpr ⟨h,no⟩))⟩

private lemma outside {k : ℕ} (R : ℕ → Finset ℕ)
    (cols : ∀ z < n, ∃ y < k, z ∈ R y) (B : Finset ℕ) :
    n ≤ #B + ∑ y ∈ range k, #(R y \ B) := by
  have h : range n ⊆ B ∪ (range k).biUnion (fun y => R y \ B) := by
    intro z hz
    by_cases h : z ∈ B
    · exact mem_union_left _ h
    obtain ⟨y,hy,hit⟩ := cols z (mem_range.mp hz)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_range.mpr hy,mem_sdiff.mpr ⟨hit,h⟩⟩)
  simpa only [card_range] using (card_le_card h).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

private lemma excess {δ : ℕ} (hd : δ ≤ 1) (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 3 ≤ b)
    (hn : n = (b+1)*p+5) (R : ℕ → Finset ℕ)
    (rows : ∀ y < p+3, Covers (p+3) n (R y)) (sub : ∀ y < p+3, ∀ z ∈ R y, z < n)
    (cols : ∀ z < n, ∃ y < p+3, z ∈ R y)
    (budget : ∑ y ∈ range (p+3), #(R y) ≤ (p+3)*b+p+δ) :
    ∑ y ∈ range (p+3), (#(R y) - (b+1)) ≤ δ := by
  have cost (y : ℕ) (hy : y ∈ range (p+3)) :
      #(R y \ core p b) + (b+1)*b + b*(#(R y)-(b+1)) ≤ (b+1)*#(R y) := by
    have le : #(R y \ core p b) ≤ #(R y) := card_le_card sdiff_subset
    by_cases small : #(R y) ≤ b
    · obtain ⟨eq,form⟩ := small_row hl hr hb hn (rows y (mem_range.mp hy))
        (sub y (mem_range.mp hy)) small
      have h : R y \ core p b = ∅ := by simp [form]
      rw [h,card_empty,eq,zero_add,show b-(b+1) = 0 by omega,mul_zero,add_zero]
    rw [Nat.mul_sub,Nat.succ_mul b (#(R y)),Nat.mul_comm (b+1) b]
    have := Nat.mul_le_mul_left b (show b+1 ≤ #(R y) by omega)
    omega
  have total := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,← mul_sum,Nat.mul_left_comm (p+3) (b+1)] at total
  have := outside R cols (core p b)
  have bound : #(core p b) ≤ b := card_image_le.trans (card_range _).le
  have h := Nat.mul_le_mul_left (b+1) budget
  rw [Nat.mul_add,Nat.mul_add] at h
  by_contra! far
  have u := Nat.mul_le_mul_left b far
  rw [Nat.mul_succ] at u
  rw [Nat.succ_mul b δ] at h
  omega

private lemma light (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 3 ≤ b)
    (hn : n = (b+1)*p+5) (R : ℕ → Finset ℕ)
    (rows : ∀ y < p+3, Covers (p+3) n (R y)) (sub : ∀ y < p+3, ∀ z ∈ R y, z < n)
    (cols : ∀ z < n, ∃ y < p+3, z ∈ R y)
    (budget : ∑ y ∈ range (p+3), #(R y) ≤ (p+3)*b+p)
    (a : ℕ) (ha : a < p+3) : #(R a) ≤ b+1 := by
  have h := excess (δ := 0) (by decide) hl hr hb hn R rows sub cols budget
  have := (single_le_sum (s := range (p+3)) (f := fun y => #(R y)-(b+1))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr ha)).trans h
  omega

private lemma band_size : #(band p b) ≤ b*4+1 := by
  apply (card_insert_le _ _).trans
  have h := card_image_le (s := (range b) ×ˢ (range 4))
    (f := fun ij => p+2+ij.1*p+ij.2)
  rw [card_product,card_range,card_range] at h
  exact Nat.add_le_add_right h 1

private lemma weighted (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 3 ≤ b)
    (hn : n = (b+1)*p+5) {C : Finset ℕ} (hc : Covers (p+3) n C)
    (sub : ∀ z ∈ C, z < n) (le : #C ≤ b+1) :
    #(C \ band p b) + b*#(C ∩ range 4) + (b+1)*b ≤ (b+1)*#C := by
  by_cases small : #C ≤ b
  · obtain ⟨eq,form⟩ := small_row hl hr hb hn hc sub small
    have a : C ⊆ band p b := by
      intro z hz
      rw [form] at hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨(i,0),mem_product.mpr ⟨hi,mem_range.mpr (by decide : 0 < 4)⟩,
        rfl⟩
    have empty : C ∩ range 4 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨h,hz⟩ := mem_inter.mp hz
      rw [form] at h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have := mem_range.mp hz
      omega
    rw [sdiff_eq_empty_iff_subset.mpr a,empty,card_empty,eq,mul_zero,zero_add,zero_add]
  rw [show #C = b+1 by omega,Nat.mul_succ]
  by_cases pos : 0 < #(C ∩ range 4)
  · obtain ⟨a,c⟩ := early hl hr hb hn hc sub le pos
    rw [show #(C ∩ range 4) = 1 by omega,mul_one]
    omega
  rw [show #(C ∩ range 4) = 0 by omega,mul_zero]
  have : #(C \ band p b) ≤ #C := card_le_card sdiff_subset
  omega

/-- The strengthened lower bound does not require primality of p
or the upper bound b ≤ p used in the construction. -/
theorem rectangle_lower (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 3 ≤ b)
    (hn : n = (b+1)*p+5) (R : ℕ → Finset ℕ)
    (rows : ∀ y < p+3, Covers (p+3) n (R y)) (sub : ∀ y < p+3, ∀ z ∈ R y, z < n)
    (cols : ∀ z < n, ∃ y < p+3, z ∈ R y) :
    (p+3)*b+p+1 ≤ ∑ y ∈ range (p+3), #(R y) := by
  by_contra! low
  have all : range 4 ⊆ (range (p+3)).biUnion (fun y => R y ∩ range 4) := by
    intro z hz
    obtain ⟨y,hy,hit⟩ := cols z (by have := mem_range.mp hz; omega)
    exact mem_biUnion.mpr ⟨y,mem_range.mpr hy,mem_inter.mpr ⟨hit,hz⟩⟩
  have left := (card_le_card all).trans card_biUnion_le
  rw [card_range] at left
  have total := sum_le_sum (s := range (p+3)) (fun y hy =>
    weighted hl hr hb hn (rows y (mem_range.mp hy)) (sub y (mem_range.mp hy))
      (light hl hr hb hn R rows sub cols (by omega) y (mem_range.mp hy)))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,← mul_sum,Nat.mul_left_comm (p+3) (b+1)] at total
  have := outside R cols (band p b)
  have := band_size (p := p) (b := b)
  have h := Nat.mul_le_mul_left (b+1) (show (∑ y ∈ range (p+3), #(R y)) ≤ (p+3)*b+p by omega)
  rw [Nat.mul_add] at h
  have := Nat.mul_le_mul_left b left
  omega

private lemma heavy_left (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 3 ≤ b)
    (hn : n = (b+1)*p+5) (R : ℕ → Finset ℕ)
    (rows : ∀ y < p+3, Covers (p+3) n (R y)) (sub : ∀ y < p+3, ∀ z ∈ R y, z < n)
    (cols : ∀ z < n, ∃ y < p+3, z ∈ R y)
    (budget : ∑ y ∈ range (p+3), #(R y) ≤ (p+3)*b+p+1)
    (a : ℕ) (ha : a < p+3) (heavy : b+2 ≤ #(R a)) :
    #(R a) = b+2 ∧ 0 < #(R a ∩ range 4) := by
  let f := fun y => #(R y) - (b+1)
  have cap : ∑ y ∈ range (p+3), f y ≤ 1 := excess le_rfl hl hr hb hn R rows sub cols budget
  have ma := mem_range.mpr ha
  have le : f a ≤ 1 := (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) ma).trans cap
  have eq : #(R a) = b+2 := by unfold f at le; omega
  refine ⟨eq,?_⟩
  by_contra! no
  have cost (y : ℕ) (hy : y ∈ range (p+3)) :
      #(R y \ band p b) + b*#(R y ∩ range 4) + (b+1)*b +
        (if y = a then b else 0) ≤ (b+1)*#(R y) := by
    split
    · rename_i h
      subst y
      have l : #(R a \ band p b) ≤ #(R a) := card_le_card sdiff_subset
      rw [show #(R a ∩ range 4) = 0 by omega,mul_zero,eq,Nat.mul_add,Nat.mul_two]
      omega
    rename_i ne
    have pair : ({a,y} : Finset ℕ) ⊆ range (p+3) := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption
    have vv := (sum_le_sum_of_subset pair (f := f)).trans cap
    rw [sum_pair (Ne.symm ne)] at vv
    unfold f at vv
    rw [add_zero]
    exact weighted hl hr hb hn (rows y (mem_range.mp hy)) (sub y (mem_range.mp hy)) (by omega)
  have all : range 4 ⊆ (range (p+3)).biUnion (fun y => R y ∩ range 4) := by
    intro z hz
    obtain ⟨y,hy,hit⟩ := cols z (by have := mem_range.mp hz; omega)
    exact mem_biUnion.mpr ⟨y,mem_range.mpr hy,mem_inter.mpr ⟨hit,hz⟩⟩
  have left := (card_le_card all).trans card_biUnion_le
  rw [card_range] at left
  have total := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_id,← mul_sum,← mul_sum,Nat.mul_left_comm (p+3) (b+1),sum_ite_eq',ite_eq_left ma] at total
  have := outside R cols (band p b)
  have := band_size (p := p) (b := b)
  have h := Nat.mul_le_mul_left (b+1) budget
  rw [Nat.mul_add,Nat.mul_add,mul_one] at h
  have := Nat.mul_le_mul_left b left
  omega

private def revRow (n : ℕ) (C : Finset ℕ) := C.image (fun z => n-1-z)

private lemma revFacts {C : Finset ℕ} (hc : Covers (p+3) n C) (sub : ∀ z ∈ C, z < n) :
    Covers (p+3) n (revRow n C) ∧ (∀ z ∈ revRow n C, z < n) ∧ #(revRow n C) = #C := by
  refine ⟨?_,?_,card_image_of_injOn ?_⟩
  · intro a s hs fit
    obtain ⟨i,hi,hit⟩ := hc (n-1-(a+s*(p+3-1))) s hs (by omega)
    have := Nat.mul_le_mul_left s (show i ≤ p+3-1 by omega)
    refine ⟨p+3-1-i,by omega,mem_image.mpr ⟨_,hit,?_⟩⟩
    rw [Nat.mul_sub s (p+3-1) i]
    omega
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have := sub u hu
    omega
  · intro x hx y hy eq
    have := sub x hx
    have := sub y hy
    dsimp at eq
    omega

private def middle (n : ℕ) (C : Finset ℕ) := C.filter (fun z => 4 ≤ z ∧ z+4 < n)

private lemma parts {C : Finset ℕ} (big : 8 ≤ n) (sub : ∀ z ∈ C, z < n) :
    #(middle n C) + #(C ∩ range 4) + #(revRow n C ∩ range 4) = #C := by
  let S := C.filter (fun z => z+4 < n)
  have left : S ∩ range 4 = C ∩ range 4 := by
    ext z
    simp only [S,mem_inter,mem_filter,mem_range]
    grind
  have mid : S \ range 4 = middle n C := by
    ext z
    simp only [S,middle,mem_filter,mem_sdiff,mem_range]
    grind
  have right : revRow n C ∩ range 4 = revRow n (C \ S) := by
    ext z
    constructor
    · intro h
      obtain ⟨hz,lt⟩ := mem_inter.mp h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      have := mem_range.mp lt
      exact mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,fun h => by
        have := (mem_filter.mp h).2; omega⟩,rfl⟩
    intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_sdiff.mp hu
    have : ¬ u+4 < n := fun lt => b (mem_filter.mpr ⟨a,lt⟩)
    exact mem_inter.mpr ⟨mem_image.mpr ⟨u,a,rfl⟩,mem_range.mpr (by omega)⟩
  rw [← mid,← left,card_sdiff_add_card_inter, right, revRow,card_image_of_injOn]
  · rw [add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
  intro x hx y hy eq
  have := sub x (mem_sdiff.mp hx).1
  have := sub y (mem_sdiff.mp hy).1
  dsimp at eq
  omega

private lemma mid_upper {C : Finset ℕ} (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 7 ≤ b)
    (hn : n = (b+1)*p+5) (hc : Covers (p+3) n C) (small : #(middle n C) ≤ b) :
    #(middle n C) = b ∧
    (#(C ∩ range 4) ≤ 1 → ∀ z ∈ middle n C, z = p+6 ∨
      ∃ i < b, p+i*p ≤ z+2 ∧ z ≤ p+5+i*p) := by
  have big : 2*p+10 ≤ n := by
    have := Nat.mul_le_mul_right p (show 8 ≤ b+1 by omega)
    omega
  let T := (middle n C).image (fun z => z-4)
  have hT : Covers (p+3) (n-8) T := by
    intro a s hs h
    obtain ⟨i,hi,hit⟩ := hc (a+4) s hs (by omega)
    have := Nat.mul_le_mul_left s (show i ≤ p+3-1 by omega)
    exact ⟨i,hi,mem_image.mpr ⟨_,mem_filter.mpr ⟨hit,by omega⟩,by omega⟩⟩
  have subT : ∀ z ∈ T, z < n-8 := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have := (mem_filter.mp hu).2
    omega
  have size : #T ≤ #(middle n C) := card_image_le
  obtain ⟨count,f,limit,_,all,next⟩ :=
    stability_eight hl hb (three_steps hr) (by omega) hT subT (by omega)
  have desc (z : ℕ) (hz : z ∈ middle n C) : ∃ i < b, z + f i = p+6+i*p := by
    obtain ⟨i,hi,eq⟩ := all _ (mem_image.mpr ⟨z,hz,rfl⟩ : z-4 ∈ T)
    have := (mem_filter.mp hz).2
    exact ⟨i,hi,by omega⟩
  refine ⟨by omega,?_⟩
  intro one z hz
  obtain ⟨i,hi,eq⟩ := desc z hz
  by_cases positive : 0 < f i
  · have := limit i hi
    exact Or.inr ⟨i,hi,by omega⟩
  by_cases first : i = 0
  · subst i; rw [zero_mul] at eq; exact Or.inl (by omega)
  have pos : 0 < #(C ∩ range 4) := by
    obtain ⟨j,hj,hit⟩ := hc 0 1 (by decide) (by omega)
    simp only [zero_add,one_mul] at hit
    by_cases e : j < 4
    · exact card_pos.mpr ⟨j,mem_inter.mpr ⟨hit,mem_range.mpr e⟩⟩
    obtain ⟨l,ll,el⟩ := desc j (mem_filter.mpr ⟨hit,by omega⟩)
    have := limit l ll
    have le : f 0 ≤ f i := by
      clear eq positive first
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact (ih (by omega)).trans (next i hi).1
    by_cases lz : l = 0
    · subst l; rw [zero_mul] at el; omega
    have := Nat.le_mul_of_pos_left p (by omega : 0 < l)
    omega
  exact (positive (extreme hl hr (by omega) hc one pos limit
    (fun u hu h lt => desc u (mem_filter.mpr ⟨hu,by omega⟩))
    (fun j hj => (next j hj).1) i hi first)).elim

private def wide (p b n : ℕ) :=
  insert (p+6) (insert (n-1-(p+6))
    (((range b) ×ˢ (range 7)).image (fun ij => p-1+ij.1*p+ij.2)))

private lemma wide_size : #(wide p b n) ≤ b*7+2 := by
  have h := card_image_le (s := (range b) ×ˢ (range 7))
    (f := fun ij => p-1+ij.1*p+ij.2)
  rw [card_product,card_range,card_range] at h
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right h 1)) 1)

private lemma two_sides {C : Finset ℕ} (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 7 ≤ b)
    (hn : n = (b+1)*p+5) (hc : Covers (p+3) n C) (sub : ∀ z ∈ C, z < n)
    (heavy : b+2 ≤ #C → #C = b+2 ∧ 0 < #(C ∩ range 4) ∧ 0 < #(revRow n C ∩ range 4)) :
    #(C \ wide p b n) + b*#(C ∩ range 4) + b*#(revRow n C ∩ range 4) + (b+1)*b ≤
      (b+1)*#C := by
  have big : 8 ≤ n := by
    have := Nat.mul_le_mul_right p (show 8 ≤ b+1 by omega)
    omega
  have sum := parts big sub
  have le : #(middle n C) ≤ #C := card_filter_le _ _
  by_cases more : b < #(middle n C)
  · have bound : #(C \ wide p b n) ≤ #C := card_le_card sdiff_subset
    have h := Nat.mul_le_mul_left b (show b+1+#(C ∩ range 4)+#(revRow n C ∩ range 4) ≤ #C by omega)
    rw [Nat.mul_add,Nat.mul_add] at h
    rw [Nat.succ_mul b (#C),Nat.mul_comm (b+1) b]
    omega
  obtain ⟨eq,front⟩ := mid_upper hl hr hb hn hc (by omega)
  have one : #(C ∩ range 4) ≤ 1 ∧ #(revRow n C ∩ range 4) ≤ 1 := by
    by_cases h : b+2 ≤ #C
    · have := heavy h; omega
    omega
  obtain ⟨rc,rs,rcard⟩ := revFacts hc sub
  have midrev : #(middle n (revRow n C)) ≤ b := by
    have h : middle n (revRow n C) ⊆ revRow n (middle n C) := by
      intro z hz
      obtain ⟨a,ma⟩ := mem_filter.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp a
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,by omega⟩,rfl⟩
    exact (card_le_card h).trans (card_image_le.trans eq.le)
  have back := (mid_upper hl hr hb hn rc midrev).2 one.2
  have cover : middle n C ⊆ wide p b n := by
    intro z hz
    obtain ⟨a,ma⟩ := mem_filter.mp hz
    have rev : n-1-z ∈ middle n (revRow n C) :=
      mem_filter.mpr ⟨mem_image.mpr ⟨z,a,rfl⟩,by omega⟩
    unfold wide
    rcases front one.1 z hz with h | ⟨i,hi,lo,up⟩
    · rw [h]; exact mem_insert_self _ _
    apply mem_insert_of_mem
    rcases back _ rev with h | ⟨j,hj,lo',up'⟩
    · rw [show z = n-1-(p+6) by omega]; exact mem_insert_self _ _
    apply mem_insert_of_mem
    have lower : p-1+i*p ≤ z := by
      by_contra! low
      have e : (b+1)*p = b*p+p := Nat.succ_mul b p
      rcases le_or_gt (i+j+1) b with sm | lg
      · have h := Nat.mul_le_mul_right p sm
        rw [Nat.succ_mul,Nat.add_mul] at h
        omega
      have t := Nat.mul_le_mul_right p (show b+1 ≤ i+j+1 by omega)
      rw [Nat.succ_mul,Nat.succ_mul,Nat.add_mul] at t
      omega
    exact mem_image.mpr ⟨(i,z-(p-1+i*p)),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr
      (by change z-(p-1+i*p) < 7; omega)⟩,by dsimp; omega⟩
  have inc : C \ wide p b n ⊆ C \ middle n C := sdiff_subset_sdiff (Subset.refl _) cover
  have dif := (card_le_card inc).trans_eq (card_sdiff_of_subset (filter_subset _ _))
  have h := congrArg (fun u => b*u) sum
  rw [Nat.mul_add,Nat.mul_add,eq] at h
  rw [Nat.succ_mul b (#C),Nat.succ_mul]
  omega

/-- Counting the first four and the last four columns together. -/
theorem rectangle_both (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 7 ≤ b)
    (hn : n = (b+1)*p+5) (R : ℕ → Finset ℕ)
    (rows : ∀ y < p+3, Covers (p+3) n (R y)) (sub : ∀ y < p+3, ∀ z ∈ R y, z < n)
    (cols : ∀ z < n, ∃ y < p+3, z ∈ R y) :
    (p+3)*b+p+2 ≤ ∑ y ∈ range (p+3), #(R y) := by
  by_contra! low
  let S := fun y => revRow n (R y)
  have rev (y : ℕ) (hy : y < p+3) := revFacts (rows y hy) (sub y hy)
  have cs : ∀ z < n, ∃ y < p+3, z ∈ S y := by
    intro z hz
    obtain ⟨y,hy,h⟩ := cols (n-1-z) (by omega)
    exact ⟨y,hy,mem_image.mpr ⟨_,h,by omega⟩⟩
  have budget : ∑ y ∈ range (p+3), #(R y) ≤ (p+3)*b+p+1 := by omega
  have bs : ∑ y ∈ range (p+3), #(S y) ≤ (p+3)*b+p+1 :=
    (sum_congr rfl (fun y hy => (rev y (mem_range.mp hy)).2.2)).le.trans budget
  have ends (U : ℕ → Finset ℕ) (cu : ∀ z < n, ∃ y < p+3, z ∈ U y) :
      b*4 ≤ b*∑ y ∈ range (p+3), #(U y ∩ range 4) := by
    have all : range 4 ⊆ (range (p+3)).biUnion (fun y => U y ∩ range 4) := by
      intro z hz
      obtain ⟨y,hy,hit⟩ := cu z (by have := mem_range.mp hz; omega)
      exact mem_biUnion.mpr ⟨y,mem_range.mpr hy,mem_inter.mpr ⟨hit,hz⟩⟩
    have left := (card_le_card all).trans card_biUnion_le
    rw [card_range] at left
    exact Nat.mul_le_mul_left b left
  have both (y : ℕ) (hy : y < p+3) (h : b+2 ≤ #(R y)) :
      #(R y) = b+2 ∧ 0 < #(R y ∩ range 4) ∧ 0 < #(revRow n (R y) ∩ range 4) := by
    obtain ⟨size,left⟩ := heavy_left hl hr (by omega) hn R rows sub cols budget y hy h
    exact ⟨size,left,(heavy_left hl hr (by omega) hn S (fun i hi => (rev i hi).1)
      (fun i hi => (rev i hi).2.1) cs bs y hy (by unfold S; rw [(rev y hy).2.2]; omega)).2⟩
  have total := sum_le_sum (s := range (p+3)) (fun y hy =>
    two_sides hl hr hb hn (rows y (mem_range.mp hy)) (sub y (mem_range.mp hy)) (both y (mem_range.mp hy)))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_id,← mul_sum,← mul_sum,← mul_sum,Nat.mul_left_comm (p+3) (b+1)] at total
  have := outside R cols (wide p b n)
  have := wide_size (p := p) (b := b) (n := n)
  have h := Nat.mul_le_mul_left (b+1) budget
  rw [Nat.mul_add,Nat.mul_add,mul_one] at h
  have := ends R cols
  have right := ends S cs
  unfold S at right
  omega

theorem rectangle_385 (R : ℕ → Finset ℕ)
    (rows : ∀ y < 22, Covers 22 385 (R y)) (sub : ∀ y < 22, ∀ z ∈ R y, z < 385)
    (cols : ∀ z < 385, ∃ y < 22, z ∈ R y) :
    439 ≤ ∑ y ∈ range 22, #(R y) := by
  exact rectangle_both (p := 19) (b := 19) le_rfl (by decide) (by decide) rfl R rows sub cols

/-- A colouring with 438 singleton colours and a final colour cannot
avoid even the horizontal and vertical progressions on this rectangle. -/
theorem mixed_rectangle (f : ℕ → ℕ → Option (Fin 438))
    (unique : ∀ y < 22, ∀ x < 385, ∀ v < 22, ∀ u < 385, ∀ c,
      f y x = some c → f v u = some c → y = v ∧ x = u)
    (rows : ∀ y < 22, ∀ a s : ℕ, 0 < s → a+s*21 < 385 →
      ∃ i < 22, ∃ c, f y (a+s*i) = some c)
    (cols : ∀ x < 385, ∃ y < 22, ∃ c, f y x = some c) : False := by
  let R := fun y => (range 385).filter (fun x => ∃ c, f y x = some c)
  have sub (y : ℕ) (_ : y < 22) (x : ℕ) (hx : x ∈ R y) : x < 385 :=
    mem_range.mp (mem_filter.mp hx).1
  have lower : 439 ≤ ∑ y ∈ range 22, #(R y) := by
    apply rectangle_385 R _ sub
    · intro x hx
      obtain ⟨y,hy,c,hit⟩ := cols x hx
      exact ⟨y,hy,mem_filter.mpr ⟨mem_range.mpr hx,c,hit⟩⟩
    · intro y hy a s hs he
      obtain ⟨i,hi,c,hit⟩ := rows y hy a s hs he
      have := Nat.mul_le_mul_left s (by omega : i ≤ 21)
      exact ⟨i,hi,mem_filter.mpr ⟨mem_range.mpr (by omega),c,hit⟩⟩
  let S := (range 22).sigma (α := fun _ => ℕ) R
  have existsCol (z : ↥S) : ∃ c, f z.val.1 z.val.2 = some c :=
    (mem_filter.mp (mem_sigma.mp z.property).2).2
  choose col hcol using existsCol
  have hy (z : ↥S) : z.val.1 < 22 := mem_range.mp (mem_sigma.mp z.property).1
  have hx (z : ↥S) : z.val.2 < 385 := sub _ (hy z) _ (mem_sigma.mp z.property).2
  have inj : Function.Injective col := by
    intro z w eq
    obtain ⟨h₁,h₂⟩ := unique _ (hy z) _ (hx z) _ (hy w) _ (hx w) _
      ((hcol z).trans (congrArg some eq)) (hcol w)
    exact Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂))
  have small : #S ≤ 438 := by simpa using Fintype.card_le_of_injective col inj
  unfold S at small
  rw [card_sigma] at small
  omega

/-- Use one row per residue class, followed by three identical optimal rows.
This construction is specific to the two coordinate directions. -/
theorem rectangle_upper (hp : p.Prime) (hl : 19 ≤ p) (hr : p % 6 = 1)
    (hb : 3 ≤ b) (ub : b ≤ p) (hn : n = (b+1)*p+5) :
    ∃ R : ℕ → Finset ℕ, (∀ y < p+3, Covers (p+3) n (R y)) ∧
      (∀ y < p+3, ∀ z ∈ R y, z < n) ∧ (∀ z < n, ∃ y < p+3, z ∈ R y) ∧
      (∑ y ∈ range (p+3), #(R y)) = (p+3)*b+p+5 := by
  have val : w₂ (p+3) (b+1) = n+1 := by
    have := Nat.le_mul_of_pos_left p (show 0 < b by omega)
    rw [prime_six_one hp (by omega) hr hb ub,Nat.sub_mul,one_mul,hn,Nat.succ_mul b p]
    omega
  have avoid : ¬ Forces (p+3) (b+1) n := by
    intro f
    have h := (least_length (by omega : 0 < p+3) (b+1)).2 f
    omega
  unfold Forces at avoid
  push Not at avoid
  obtain ⟨S,hS,ss⟩ := avoid
  let C := S.filter (· < n)
  have cov : Covers (p+3) n C := hS.restrict le_rfl
  have sub : ∀ z ∈ C, z < n := fun _ h => (mem_filter.mp h).2
  have size := (small_row hl hr hb hn cov sub ((card_filter_le _ _).trans (by omega))).1
  let F := fun y => (range n).filter (fun x => x % p = y)
  let R := fun y => if y < p then F y else C
  refine ⟨R,?_,?_,?_,?_⟩
  · intro y hy
    unfold R
    split
    · rename_i lt
      intro a s hs he
      have sl : s < p := by
        by_contra! large
        have h₁ := Nat.mul_le_mul_right p (show b+1 ≤ p+1 by omega)
        have h₂ := Nat.mul_le_mul_right (p+2) large
        rw [Nat.succ_mul p p] at h₁
        rw [Nat.mul_add,Nat.mul_two] at h₂
        rw [show p+3-1 = p+2 by omega] at he
        omega
      obtain ⟨i,hi,t,eq⟩ := residue hp.pos (a+(p-1-y)) s (Nat.coprime_of_lt_prime hs.ne' sl hp)
      have h := Nat.mul_le_mul_left s (show i ≤ p+3-1 by omega)
      refine ⟨i,by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
      have e : a+s*i+p = y+p*t := by omega
      have := congrArg (fun z => z % p) e
      simpa only [Nat.add_mod_right,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt] using this
    · exact cov
  · intro y _ z hz
    unfold R at hz
    split at hz
    · exact mem_range.mp (mem_filter.mp hz).1
    exact sub z hz
  · intro z hz
    have lt := Nat.mod_lt z hp.pos
    refine ⟨z%p,by omega,?_⟩
    unfold R
    rw [ite_eq_left lt]
    exact mem_filter.mpr ⟨mem_range.mpr hz,rfl⟩
  · have first : ∑ y ∈ range p, #(R y) = n := by
      have fib : #(range n) = ∑ y ∈ range p, #(F y) :=
        card_eq_sum_card_fiberwise (f := fun z => z%p) (fun z _ => mem_range.mpr (Nat.mod_lt z hp.pos))
      rw [card_range] at fib
      refine (sum_congr rfl ?_).trans fib.symm
      intro y hy
      simp only [R,ite_eq_left (mem_range.mp hy)]
    have tail : ∑ y ∈ range 3, #(R (p+y)) = 3*b := by
      simp [R,size]
    rw [sum_range_add,first,tail,hn,Nat.succ_mul,Nat.add_mul,Nat.mul_comm b p]
    omega

theorem rectangle_upper_385 :
    ∃ R : ℕ → Finset ℕ, (∀ y < 22, Covers 22 385 (R y)) ∧
      (∀ y < 22, ∀ z ∈ R y, z < 385) ∧ (∀ z < 385, ∃ y < 22, z ∈ R y) ∧
      (∑ y ∈ range 22, #(R y)) = 442 :=
  rectangle_upper (p := 19) (b := 19) (n := 385) (by decide) le_rfl (by decide)
    (by decide) le_rfl rfl

theorem box_385 (d : ℕ) :
    (∀ v ∈ BoxCosts 22 385 d, 22^d*439 ≤ v) ∧ 22^d*442 ∈ BoxCosts 22 385 d := by
  constructor
  · apply box_lower
    rintro t ⟨R,⟨rows,sub,cols⟩,rfl⟩
    exact rectangle_385 R rows sub cols
  · apply box_lift
    obtain ⟨R,rows,sub,cols,cost⟩ := rectangle_upper_385
    exact ⟨R,⟨rows,sub,cols⟩,cost⟩

/-- A translated rectangle in the exponents of two coprime bases. -/
def powerGrid (c u v n k : ℕ) : Finset ℕ :=
  ((range n) ×ˢ (range k)).image (fun xy => c*(u^xy.1*v^xy.2))

open scoped Classical in
/-- The omitted integers give a rectangular cover. It suffices to exclude
integer ratios, since each axis changes just one exponent. -/
theorem grid_cost {c u v k : ℕ} (hc : 0 < c) (hu : 1 < u) (hv : 1 < v)
    (cop : u.Coprime v) (A : Set ℕ)
    (avoid : ∀ a r : ℕ, 0 < a → 1 < r → ∃ i < k, a*r^i ∉ A) :
    #((powerGrid c u v n k).filter (· ∉ A)) ∈ RectCosts k n := by
  let R := fun y => (range n).filter (fun x => c*(u^x*v^y) ∉ A)
  refine ⟨R,⟨?_,fun _ _ _ h => mem_range.mp (mem_filter.mp h).1,?_⟩,?_⟩
  · intro y _ a s hs fit
    obtain ⟨i,hi,miss⟩ := avoid (c*(u^a*v^y)) (u^s)
      (Nat.mul_pos hc (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))))
      (Nat.one_lt_pow hs.ne' hu)
    have := Nat.mul_le_mul_left s (show i ≤ k-1 by omega)
    refine ⟨i,hi,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rw [pow_add,pow_mul,mul_right_comm (u^a),← mul_assoc]
    exact miss
  · intro x hx
    obtain ⟨i,hi,miss⟩ := avoid (c*u^x) v (Nat.mul_pos hc (Nat.pow_pos (by omega))) hv
    exact ⟨i,hi,mem_filter.mpr ⟨mem_range.mpr hx,by rwa [← mul_assoc]⟩⟩
  let S := (range k).sigma (α := fun _ => ℕ) R
  let f := fun z : Σ _ : ℕ, ℕ => c*(u^z.2*v^z.1)
  have eq : (powerGrid c u v n k).filter (· ∉ A) = S.image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hit,hz⟩ := mem_filter.mp hz
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hit
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      exact mem_image.mpr ⟨⟨y,x⟩,mem_sigma.mpr ⟨hy,mem_filter.mpr ⟨hx,hz⟩⟩,rfl⟩
    intro hz
    obtain ⟨⟨y,x⟩,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,h⟩ := mem_sigma.mp hm
    obtain ⟨hx,miss⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,miss⟩
  have le (x y i j : ℕ) (h : u^x*v^y = u^i*v^j) : x ≤ i := by
    have dv : u^x ∣ u^i*v^j := h ▸ dvd_mul_right _ _
    exact (Nat.pow_le_pow_iff_right hu).mp (Nat.le_of_dvd (Nat.pow_pos (by omega))
      (((cop.pow_left x).pow_right j).dvd_of_dvd_mul_right dv))
  have inj : Function.Injective f := by
    rintro ⟨y,x⟩ ⟨j,i⟩ h
    have h' : u^x*v^y = u^i*v^j := Nat.eq_of_mul_eq_mul_left hc h
    have e := le_antisymm (le _ _ _ _ h') (le _ _ _ _ h'.symm)
    subst i
    have h'' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < u)) h'
    have : y = j := le_antisymm ((Nat.pow_le_pow_iff_right hv).mp h''.le)
      ((Nat.pow_le_pow_iff_right hv).mp h''.ge)
    subst j
    rfl
  rw [eq,card_image_of_injective _ inj]
  exact (card_sigma _ _).symm

open scoped Classical in
theorem grid_385 {c u v : ℕ} (hc : 0 < c) (hu : 1 < u) (hv : 1 < v)
    (cop : u.Coprime v) (A : Set ℕ)
    (avoid : ∀ a r : ℕ, 0 < a → 1 < r → ∃ i < 22, a*r^i ∉ A) :
    439 ≤ #((powerGrid c u v 385 22).filter (· ∉ A)) := by
  obtain ⟨R,⟨rows,sub,cols⟩,eq⟩ := grid_cost (n := 385) hc hu hv cop A avoid
  rw [← eq]
  exact rectangle_385 R rows sub cols

/-- Every full block of 385 columns adds 54 hits to the ordinary column count. -/
theorem strip_22 {X m : ℕ} {R : ℕ → Finset ℕ} (cov : Strip 21 X R)
    (width : ∀ x < m, 2^x*3^21 ≤ X) :
    m + m/385*54 + rightRows 21 X m ≤ ∑ y ∈ range 22, #(R y) := by
  have h : RectLower 22 385 (385+54) := by
    rintro t ⟨S,⟨rows,sub,cols⟩,rfl⟩
    exact rectangle_385 S rows sub cols
  exact strip_lower cov width (h.repeat (m/385) (Nat.div_mul_le_self m 385))

set_option exponentiation.threshold 512 in
theorem strip_447 {R : ℕ → Finset ℕ} (cov : Strip 21 (2^384*3^21) R) :
    447 ≤ ∑ y ∈ range 22, #(R y) := by
  have h := strip_22 (m := 385) cov (fun x hx =>
    Nat.mul_le_mul_right (3^21) (Nat.pow_le_pow_right (by decide : 0 < 2) (show x ≤ 384 by omega)))
  have right : rightRows 21 (2^384*3^21) 385 = 8 := by decide +kernel
  rw [right] at h
  exact h

/-- Choose the largest parameter b whose rectangle fits the common width. -/
def extra22 (m : ℕ) :=
  let b := (m-24)/19
  if 7 ≤ b then 3*b-3 else if 3 ≤ b then 3*b-4 else 0

theorem adaptive_22 (m : ℕ) : RectLower 22 m (m+extra22 m) := by
  let b := (m-24)/19
  change RectLower 22 m (m + if 7 ≤ b then 3*b-3 else if 3 ≤ b then 3*b-4 else 0)
  by_cases small : b < 3
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
    exact column_bound _ _
  let w := (b+1)*19+5
  have fit : w ≤ m := by unfold w b at *; omega
  have base : RectLower 22 w (w+(if 7 ≤ b then 3*b-3 else 3*b-4)) := by
    rintro s ⟨R,⟨rows,sub,cols⟩,rfl⟩
    split
    · rename_i h
      have := rectangle_both (p := 19) (b := b) le_rfl (by decide) h rfl R rows sub cols
      rw [show 19+3 = 22 by decide] at this
      unfold w
      omega
    have := rectangle_lower (p := 19) (b := b) le_rfl (by decide) (by omega) rfl R rows sub cols
    rw [show 19+3 = 22 by decide] at this
    unfold w
    omega
  have h := base.add (column_bound 22 (m-w))
  rw [show w+(m-w) = m by omega,add_right_comm,show w+(m-w) = m by omega] at h
  rwa [ite_eq_left (show 3 ≤ b by omega)]

/-- Only axis-parallel progressions are needed for these bounds. -/
structure Staircase (d X : ℕ) (R : ℕ → Finset ℕ) : Prop where
  rows : ∀ y a s : ℕ, 0 < s → 2^(a+s*d)*3^y ≤ X → ∃ i ≤ d, a+s*i ∈ R y
  columns : ∀ y x : ℕ, 2^x*3^(y+d) ≤ X → ∃ i ≤ d, x ∈ R (y+i)

def layer22 (X m : ℕ) := m + extra22 m + rightRows 21 X m

def layers22 (X : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::rest => layer22 X m + layers22 (X/3^22) rest

def fits22 (X : ℕ) : List ℕ → Prop
  | [] => True
  | m::rest => 2^m*3^21 ≤ 2*X ∧ fits22 (X/3^22) rest

theorem layered_22 {X : ℕ} {R : ℕ → Finset ℕ} (h : Staircase 21 X R)
    (l : List ℕ) (fit : fits22 X l) :
    layers22 X l ≤ ∑ y ∈ range (22*l.length), #(R y) := by
  induction l generalizing R X with
  | nil => simp [layers22]
  | cons m l ih =>
    rw [fits22] at fit
    have cut (x : ℕ) (hx : x < m) : 2^x*3^21 ≤ X := by
      have u := (Nat.mul_le_mul_right (3^21) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show x+1 ≤ m by omega))).trans fit.1
      rw [pow_succ,mul_right_comm] at u
      omega
    have bottom : Strip 21 X R :=
      ⟨fun y _ => h.rows y, fun x hx => by simpa using h.columns 0 x (by simpa using hx)⟩
    have top : Staircase 21 (X/3^22) (fun y => R (22+y)) := by
      constructor
      · intro y a s hs he
        apply h.rows _ _ _ hs
        rw [Nat.add_comm 22,pow_add 3,← mul_assoc]
        exact (Nat.le_div_iff_mul_le (by decide)).mp he
      intro y x he
      simp only [← Nat.add_assoc]
      apply h.columns
      rw [Nat.add_assoc,Nat.add_comm 22,pow_add 3,← mul_assoc]
      exact (Nat.le_div_iff_mul_le (by decide)).mp he
    rw [layers22,List.length_cons,Nat.mul_succ,Nat.add_comm (22*l.length),sum_range_add]
    exact Nat.add_le_add (strip_lower bottom cut (adaptive_22 m)) (ih top fit.2)

set_option exponentiation.threshold 512 in
theorem simplex_2684 {R : ℕ → Finset ℕ} (h : Staircase 21 (2^384*3^21) R) :
    2684 ≤ ∑ y ∈ range 264, #(R y) := by
  let l := [385,350,315,280,245,210,175,140,106,71,36,1]
  have fit : fits22 (2^384*3^21) l := by
    simp only [l,fits22]
    decide +kernel
  have count : layers22 (2^384*3^21) l = 2684 := by
    unfold l
    decide +kernel
  rw [← count]
  exact layered_22 h l fit

end MixedVanDerWaerden
