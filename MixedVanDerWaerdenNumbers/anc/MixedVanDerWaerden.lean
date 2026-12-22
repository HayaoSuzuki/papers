module
public import MixedVanDerWaerden.Scan
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bounds for a family of rectangles using the first four columns. -/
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
  have mono (i : ℕ) (hi : i < b) : f 0 ≤ f i ∧ (0 < i → f 1 ≤ f i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := (next i hi).1
      have := ih (by omega)
      by_cases h : i = 0
      · subst i; exact ⟨this.1.trans (next 0 hi).1,fun _ => le_rfl⟩
      omega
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
    obtain ⟨m,hm⟩ := card_pos.mp pos
    have lt := mem_range.mp (mem_inter.mp hm).2
    have only (u : ℕ) (hu : u ∈ C) (small : u < 2*p+6) : u = m ∨ u = p+6 := by
      by_cases h : u < 4
      · exact Or.inl (card_le_one.mp one _ (mem_inter.mpr ⟨hu,mem_range.mpr h⟩) _ hm)
      obtain ⟨j,hj,eu⟩ := describe u (mem_sdiff.mpr ⟨hu,by simpa only [mem_range]⟩)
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

private lemma light (hl : 19 ≤ p) (hr : p % 6 = 1) (hb : 3 ≤ b)
    (hn : n = (b+1)*p+5) (R : ℕ → Finset ℕ)
    (rows : ∀ y < p+3, Covers (p+3) n (R y)) (sub : ∀ y < p+3, ∀ z ∈ R y, z < n)
    (cols : ∀ z < n, ∃ y < p+3, z ∈ R y)
    (budget : ∑ y ∈ range (p+3), #(R y) ≤ (p+3)*b+p)
    (a : ℕ) (ha : a < p+3) : #(R a) ≤ b+1 := by
  by_contra! heavy
  have cost (y : ℕ) (hy : y ∈ range (p+3)) :
      #(R y \ core p b) + (b+1)*b + (if y = a then b else 0) ≤ (b+1)*#(R y) := by
    have le : #(R y \ core p b) ≤ #(R y) := card_le_card sdiff_subset
    by_cases small : #(R y) ≤ b
    · obtain ⟨eq,form⟩ := small_row hl hr hb hn (rows y (mem_range.mp hy))
        (sub y (mem_range.mp hy)) small
      have h : R y \ core p b = ∅ := by simp [form]
      rw [h,card_empty,ite_eq_right (by rintro rfl; omega),eq,zero_add,add_zero]
    have u := Nat.mul_le_mul_left b (show b+1+(if y = a then 1 else 0) ≤ #(R y) by
      split <;> first | subst y; omega | omega)
    rw [Nat.mul_add, mul_ite, mul_one, mul_zero] at u
    rw [Nat.succ_mul b (#(R y)),Nat.mul_comm (b+1) b]
    omega
  have total := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,sum_ite_eq',ite_eq_left (mem_range.mpr ha),Nat.mul_left_comm (p+3) (b+1)] at total
  have := outside R cols (core p b)
  have bound : #(core p b) ≤ b := card_image_le.trans (card_range _).le
  have h := Nat.mul_le_mul_left (b+1) budget
  rw [Nat.mul_add] at h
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

theorem rectangle_385 (R : ℕ → Finset ℕ)
    (rows : ∀ y < 22, Covers 22 385 (R y)) (sub : ∀ y < 22, ∀ z ∈ R y, z < 385)
    (cols : ∀ z < 385, ∃ y < 22, z ∈ R y) :
    438 ≤ ∑ y ∈ range 22, #(R y) := by
  exact rectangle_lower (p := 19) (b := 19) le_rfl (by decide) (by decide) rfl R rows sub cols

/-- A colouring with 437 singleton colours and a final colour cannot
avoid even the horizontal and vertical progressions on this rectangle. -/
theorem mixed_rectangle (f : ℕ → ℕ → Option (Fin 437))
    (unique : ∀ y < 22, ∀ x < 385, ∀ v < 22, ∀ u < 385, ∀ c,
      f y x = some c → f v u = some c → y = v ∧ x = u)
    (rows : ∀ y < 22, ∀ a s : ℕ, 0 < s → a+s*21 < 385 →
      ∃ i < 22, ∃ c, f y (a+s*i) = some c)
    (cols : ∀ x < 385, ∃ y < 22, ∃ c, f y x = some c) : False := by
  let R := fun y => (range 385).filter (fun x => ∃ c, f y x = some c)
  have sub (y : ℕ) (_ : y < 22) (x : ℕ) (hx : x ∈ R y) : x < 385 :=
    mem_range.mp (mem_filter.mp hx).1
  have lower : 438 ≤ ∑ y ∈ range 22, #(R y) := by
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
  have small : #S ≤ 437 := by simpa using Fintype.card_le_of_injective col inj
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

end MixedVanDerWaerden
