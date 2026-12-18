module
public import MixedVanDerWaerden.Cover

@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset

variable {k n a b x y d j : ℕ} {C : Finset ℕ}

/-- In a tight interval of d blocks, a cover must represent every residue
modulo d exactly once. -/
lemma Covers.no_collision (h : Covers k n C) (hk : 0 < k) (hd : 0 < d)
    (hu : a+d*k ≤ n) (ht : before C (a+d*k) ≤ before C a + d)
    (hx : x ∈ C) (hy : y ∈ C) (hl : a ≤ x) (hr : y < a+d*k)
    (hxy : x < y) (hdiv : d ∣ y-x) : False := by
  let S := C.filter (fun z => a ≤ z ∧ z < a+d*k)
  let f := fun z : ℕ => (z-a)%d
  have sub : range d ⊆ S.image f := by
    intro r hr
    have := mem_range.mp hr
    have e : d*(k-1) + d = d*k := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ k from hk)]
    obtain ⟨i,hi,hit⟩ := h (a+r) d hd (by omega)
    have := Nat.mul_le_mul_left d (show i ≤ k-1 by omega)
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨hit,by omega⟩,?_⟩
    simp only [f, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (mem_range.mp hr)]
  have hs : #S ≤ d := by
    have e : before C a + #S = before C (a+d*k) := before_add C (by omega)
    omega
  have inj : Set.InjOn f ↑S := injOn_of_card_image_eq
    (le_antisymm card_image_le (hs.trans ((card_range d).ge.trans (card_le_card sub))))
  apply hxy.ne
  apply inj (show x ∈ S from mem_filter.mpr ⟨hx,by omega⟩)
    (show y ∈ S from mem_filter.mpr ⟨hy,by omega⟩)
  obtain ⟨t,ht⟩ := hdiv
  unfold f
  rw [show y-a = x-a + d*t by omega, Nat.add_mul_mod_self_left]

lemma Covers.tight (h : Covers k n C) (hk : 0 < k)
    (hu : a+b*k ≤ n) (ht : before C (a+b*k) ≤ before C a + b)
    (hj : j ≤ b) : before C (a+j*k) = before C a + j := by
  have e : a+j*k+(b-j)*k = a+b*k := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hj]
  have h₁ := h.jump hk (a := a) (r := j) (by omega)
  have h₂ := h.jump hk (a := a+j*k) (r := b-j) (by omega)
  rw [e] at h₂
  omega

/-- A gap at most k between hits cannot have a divisor from 2 through b
in an interval of b full blocks containing just b hits. -/
lemma Covers.forbid_gap (h : Covers k n C) (hk : 0 < k)
    (hu : b*k ≤ n) (ht : #C ≤ b) (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x < y) (hyx : y ≤ x+k) (hd : 2 ≤ d) (hdb : d ≤ b)
    (hdiv : d ∣ y-x) : False := by
  have tight (i : ℕ) (hi : i ≤ b) : before C (i*k) = i := by
    have he := h.tight hk (a := 0) (b := b) (by omega)
      (by have := before_le C (0+b*k); omega) hi
    simpa [before] using he
  have top : y < b*k := by
    by_contra! hle
    have := before_mono C hle
    have := tight b le_rfl
    have := before_hit hy
    have := before_le C (y+1)
    omega
  let i := min (x/k) (b-d)
  have hib : i+d ≤ b := by unfold i; omega
  have endpt : i*k+d*k ≤ b*k := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right k hib
  apply h.no_collision hk (by omega : 0 < d) (endpt.trans hu) _ hx hy _ _ hxy hdiv
  · rw [← Nat.add_mul, tight _ hib, tight i (by omega)]
  · exact (Nat.mul_le_mul_right k (min_le_left _ _)).trans (Nat.div_mul_le_self x k)
  · by_cases e : i = b-d
    · rw [← Nat.add_mul, e, Nat.sub_add_cancel hdb]; exact top
    have ee : i = x/k := by unfold i at *; omega
    have hi : x < (i+1)*k := by rw [ee, mul_comm]; exact Nat.lt_mul_div_succ x hk
    have hh := Nat.mul_le_mul_right k hd
    rw [Nat.succ_mul] at hi
    rw [Nat.two_mul] at hh
    omega

/-- A bound using only small divisors of the possible large gaps.
Here b+1 is the target number of omissions and g bounds the allowed gaps. -/
theorem gap_bound (hk : 3 ≤ k) (hb : 1 ≤ b) (g : ℕ)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ b ∧ d ∣ u) :
    w₂ k (b+1) ≤ max (b*k) (2*k + (b-1)*g) := by
  let N := max (b*k) (2*k + (b-1)*g)
  have hN : 2*k + (b-1)*g ≤ N := le_max_right _ _
  have hB : b*k ≤ N := le_max_left _ _
  apply (least_length (by omega : 0 < k) (b+1)).2
  change Forces k (b+1) N
  intro C hc
  by_contra! small
  have ht : #C ≤ b := by omega
  have step (i : ℕ) (hi : i ≤ b-1) :
      ∃ x ∈ C, x < k + i*g ∧ i ≤ before C x := by
    induction i with
    | zero =>
      obtain ⟨u,hu,hit⟩ := hc 0 1 (by decide) (by rw [one_mul]; omega)
      exact ⟨_,hit,by simp [hu],Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨x,hx,hl,hr⟩ := ih (by omega)
      have := Nat.mul_le_mul_right g (show i ≤ b-1 by omega)
      obtain ⟨u,hu,hit⟩ := hc (x+1) 1 (by decide) (by rw [one_mul]; omega)
      rw [one_mul] at hit
      have small : x+1+u-x ≤ g := by
        by_contra! big
        obtain ⟨d,hd,hdb,dv⟩ := divisors _ big (by omega)
        exact hc.forbid_gap (by omega) hB ht hx hit (by omega) (by omega) hd hdb dv
      refine ⟨_,hit,by rw [Nat.succ_mul]; omega,?_⟩
      exact (Nat.succ_le_succ hr).trans ((before_hit hx).trans_le
        (before_mono C (by omega : x+1 ≤ x+1+u)))
  obtain ⟨x,hx,hl,hr⟩ := step (b-1) le_rfl
  have := before_hit hx
  have := hc.jump (by omega) (a := x+1) (r := 1) (by rw [one_mul]; omega)
  have := before_le C (x+1+1*k)
  omega

/-- A local criterion for exactness. A length k progression has step at most b
and visits all residues modulo g. The two end gaps have size k-1. -/
theorem gap_exact {g e : ℕ} (hk : 3 ≤ k) (hb : 1 ≤ b)
    (hke : k = g+e) (he : 1 ≤ e) (heg : e ≤ g)
    (hsize : b*k ≤ 2*k+(b-1)*g) (hstep : 2*k+(b-1)*g ≤ (b+1)*(k-1)+1)
    (cop : ∀ s, 0 < s → s ≤ b → g.Coprime s)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ b ∧ d ∣ u) :
    w₂ k (b+1) = 2*k+(b-1)*g := by
  have up := gap_bound hk hb g divisors
  rw [max_eq_right hsize] at up
  refine le_antisymm up ?_
  let C := (range b).image (fun j => k-1+j*g)
  have hc : Covers k (2*k+(b-1)*g-1) C := by
    intro a s hs hl
    have sb : s ≤ b := by
      by_contra! big
      have := Nat.mul_le_mul_right (k-1) (show b+1 ≤ s by omega)
      omega
    obtain ⟨i,hi,t,ht⟩ := residue (by omega : 0 < g) (a+(g-e)) s (cop s hs sb)
    rw [Nat.mul_comm g t] at ht
    have tp : 1 ≤ t := by
      by_contra! zero
      rw [show t = 0 by omega, zero_mul] at ht
      omega
    by_cases one : t = 1
    · rw [one, one_mul] at ht
      have := Nat.le_mul_of_pos_left i hs
      refine ⟨i+g,by omega,mem_image.mpr ⟨s-1,mem_range.mpr (by omega),?_⟩⟩
      rw [Nat.mul_add, Nat.sub_mul, one_mul]
      have := Nat.le_mul_of_pos_left g hs
      omega
    have tb : t ≤ b+1 := by
      by_contra! big
      have low := Nat.mul_le_mul_right g (show b+2 ≤ t by omega)
      rw [Nat.add_mul, Nat.two_mul] at low
      have hi' : s*i+e ≤ s*(k-1) := by
        have hv := Nat.mul_le_mul_left s (show i+e ≤ k-1 by omega)
        rw [Nat.mul_add] at hv
        have := Nat.le_mul_of_pos_left e hs
        omega
      rw [Nat.sub_mul, one_mul] at hl
      have := Nat.le_mul_of_pos_left g hb
      omega
    refine ⟨i,by omega,mem_image.mpr ⟨t-2,mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_mul, Nat.two_mul]
    have := Nat.mul_le_mul_right g (show 2 ≤ t by omega)
    rw [Nat.two_mul] at this
    omega
  by_contra! small
  have hforce : Forces k (b+1) (w₂ k (b+1)) :=
    (least_length (by omega : 0 < k) (b+1)).1
  have h := hforce _ (hc.restrict (by omega))
  have hsizeC : #C ≤ b := card_image_le.trans (card_range _).le
  have := h.trans ((card_filter_le _ _).trans hsizeC)
  omega

/-- The five-colour specialization holds from k=10 onward in this residue class. -/
theorem five_colours (t : ℕ) : w₂ (6*t+10) 5 = 5*(6*t+10)-9 := by
  have two : (6*t+7).Coprime 2 := by
    rw [show 6*t+7 = 7+2*(3*t) by omega, Nat.coprime_add_mul_left_left]
    decide
  have three : (6*t+7).Coprime 3 := by
    rw [show 6*t+7 = 7+3*(2*t) by omega, Nat.coprime_add_mul_left_left]
    decide
  rw [show 5*(6*t+10)-9 = 2*(6*t+10)+(4-1)*(6*t+7) by omega]
  apply gap_exact (g := 6*t+7) (e := 3) (by omega) (by decide) (by omega)
    (by decide) (by omega) (by omega) (by omega)
  · intro s hs sb
    have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp
    · exact two
    · exact three
    · change (6*t+7).Coprime (2*2)
      exact Nat.coprime_mul_iff_right.mpr ⟨two,two⟩
  · intro u hu hl
    by_cases h : u = 6*t+9
    · exact ⟨3,by decide,by decide,by omega⟩
    · exact ⟨2,by decide,by decide,by omega⟩

theorem ten_five : w₂ 10 5 = 41 := five_colours 0

end MixedVanDerWaerden
