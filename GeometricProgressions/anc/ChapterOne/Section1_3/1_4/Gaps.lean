module
public import ChapterOne.Section1_3.«1_4».Mixed
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Exponents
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
    rw [two_mul] at hh
    omega

/-- A bound using only small divisors of the possible large gaps.
Here b+1 is the target number of omissions and g bounds the allowed gaps. -/
theorem gap_bound (hk : 3 ≤ k) (hb : 1 ≤ b) (g : ℕ)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ b ∧ d ∣ u) :
    mixed k b + 1 ≤ max (b*k) (2*k + (b-1)*g) := by
  let N := max (b*k) (2*k + (b-1)*g)
  have hN : 2*k + (b-1)*g ≤ N := le_max_right _ _
  have hB : b*k ≤ N := le_max_left _ _
  suffices mixed k b ≤ N-1 by change _ ≤ N; omega
  apply mixed_le hk
  intro C hc
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hc
  by_contra! ht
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

/-- A hit at i*k forces exactly i hits before it under the size hypothesis. -/
lemma column_zero (hk : 3 ≤ k) (h : Covers k ((k-1)*k+2) C) (ht : #C ≤ k)
    {i : ℕ} (hi : i < k) (hx : i*k ∈ C) :
    before C (i*k) = i ∧ before C (i*k+1) = i+1 := by
  have e : i*k + (k-1-i)*k = (k-1)*k := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (show i ≤ k-1 by omega)]
  have hl := h.jump (by omega) (a := 0) (r := i) (by omega)
  rw [zero_add] at hl
  have hr := (h.jump (by omega) (a := i*k+1) (r := k-1-i) (by omega)).trans (before_le C _)
  have := before_hit hx
  omega

lemma column_one (hk : 3 ≤ k) (h : Covers k ((k-1)*k+2) C) (ht : #C ≤ k)
    (hj : j < k) (hy : j*k+1 ∈ C) :
    before C (j*k+1) = j ∧ before C (j*k+2) = j+1 := by
  have e : j*k + (k-1-j)*k = (k-1)*k := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (show j ≤ k-1 by omega)]
  have hl := h.jump (by omega) (a := 1) (r := j) (by omega)
  rw [Nat.add_comm 1] at hl
  have hr := (h.jump (by omega) (a := j*k+2) (r := k-1-j) (by omega)).trans (before_le C _)
  have hh : before C (j*k+1) < before C (j*k+2) := before_hit hy
  omega

lemma adjacent_hits (hk : 3 ≤ k) (h : Covers k ((k-1)*k+2) C) (ht : #C ≤ k) :
    ∃ j, j+1 < k ∧ j*k+1 ∈ C ∧ (j+1)*k ∈ C := by
  obtain ⟨i,hi,hx⟩ := h 0 k (by omega) (by rw [zero_add, Nat.mul_comm k]; omega)
  obtain ⟨v,hv,hv'⟩ := h 1 k (by omega) (by rw [Nat.mul_comm k]; omega)
  rw [zero_add, Nat.mul_comm] at hx
  rw [Nat.add_comm, Nat.mul_comm] at hv'
  let S := (range k).filter (fun u => u*k+1 ∈ C)
  have ne : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_range.mpr hv,hv'⟩⟩
  let j := S.max' ne
  obtain ⟨hj',hy⟩ := mem_filter.mp (S.max'_mem ne)
  have hj : j < k := mem_range.mp hj'
  change j*k+1 ∈ C at hy
  obtain ⟨xi,xi'⟩ := column_zero hk h ht hi hx
  obtain ⟨yj,yj'⟩ := column_one hk h ht hj hy
  have ji : j < i := by
    by_contra! le
    have e : i*k+1+(j-i)*k = j*k+1 := by
      rw [Nat.add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le le]
    have := h.jump (by omega) (a := i*k+1) (r := j-i)
      (by have := Nat.mul_le_mul_right k (show j ≤ k-1 by omega); omega)
    rw [e] at this
    omega
  refine ⟨j,by omega,hy,?_⟩
  have top := Nat.mul_le_mul_right k (show j+1 ≤ k-1 by omega)
  have tight : before C ((j+1)*k) = j+1 := by
    have := h.tight (by omega) (a := 0) (b := i)
      (by rw [zero_add]; have := Nat.mul_le_mul_right k (show i ≤ k-1 by omega); omega)
      (by rw [zero_add]; omega) (show j+1 ≤ i by omega)
    simpa [before] using this
  rw [Nat.succ_mul] at top
  obtain ⟨u,hu,hit⟩ := h (j*k+2) 1 (by decide) (by rw [one_mul]; omega)
  rw [one_mul] at hit
  have low : (j+1)*k ≤ j*k+2+u := by
    by_contra! small
    have := before_mono C (show j*k+2 ≤ j*k+2+u by omega)
    have := before_hit hit
    have := before_mono C (show j*k+2+u+1 ≤ (j+1)*k by omega)
    omega
  have high : j*k+2+u ≠ (j+1)*k+1 := by
    intro e
    rw [e] at hit
    have : j+1 ≤ j := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hit⟩)
    omega
  rw [show (j+1)*k = j*k+2+u by rw [Nat.succ_mul] at low high ⊢; omega]
  exact hit

/-- An odd-length version of the upper estimate in Maran et al., Theorem 2.3.
The two central hits have equal parity. Tight windows exclude every other hit
in a surrounding interval of length 2*k. -/
theorem odd_next (hk : 3 ≤ k) (ho : k % 2 = 1) :
    mixed k k + 1 ≤ k*(k-1)+2 := by
  suffices mixed k k ≤ (k-1)*k+1 by rw [Nat.mul_comm k]; omega
  apply mixed_le hk
  intro C h
  by_contra! ht
  obtain ⟨j,hj,hy,hx⟩ := adjacent_hits hk h ht
  let y := j*k+1
  let x := (j+1)*k
  have xy : x = y+k-1 := by unfold x y; rw [Nat.succ_mul]; omega
  have yl : j+1 ≤ y := Nat.succ_le_succ (Nat.le_mul_of_pos_right j (by omega))
  have top : y+1+(k-1-j)*k = (k-1)*k+2 := by
    unfold y
    have e : j*k+(k-1-j)*k = (k-1)*k := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    omega
  obtain ⟨xi,_⟩ := column_zero hk h ht hj hx
  obtain ⟨_,yj⟩ := column_one hk h ht (show j < k by omega) hy
  change before C x = j+1 at xi
  change before C (y+1) = j+1 at yj
  have xle : x ≤ (k-1)*k := Nat.mul_le_mul_right k (by omega)
  have left (z : ℕ) (hz : z ∈ C) (lo : y ≤ z+(j+1)) (lt : z < y) : False := by
    let d := y-z
    have hd : 0 < d := by unfold d; omega
    have e : (j+1-d)*k+d*k = x := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show d ≤ j+1 by unfold d; omega)]
    have he : z+d = y := by unfold d; omega
    have size : k-1+d ≤ d*k := by
      have hmul := Nat.le_mul_of_pos_left (k-1) hd
      rw [Nat.mul_sub, mul_one] at hmul
      omega
    have hi := h.jump (by omega) (a := 0) (r := j+1-d) (by omega)
    rw [zero_add] at hi
    exact h.no_collision (by omega) hd (a := (j+1-d)*k) (by omega)
      (by rw [e]; omega) hz hy (by omega) (by omega) lt (dvd_refl d)
  have right (z : ℕ) (hz : z ∈ C) (lt : x < z) (up : z ≤ x+(k-1-j)) : False := by
    let d := z-x
    have hd : 0 < d := by unfold d; omega
    have he : x+d = z := by unfold d; omega
    have size : k-1+d ≤ d*k := by
      have hmul := Nat.le_mul_of_pos_left (k-1) hd
      rw [Nat.mul_sub, mul_one] at hmul
      omega
    have jt := h.tight (by omega) (a := y+1) (b := k-1-j) top.le
      (by have := before_le C (y+1+(k-1-j)*k); omega) (show d ≤ k-1-j by omega)
    have := Nat.mul_le_mul_right k (show d ≤ k-1-j by omega)
    exact h.no_collision (by omega) hd (a := y+1) (by omega)
      jt.le hx hz (by omega) (by omega) lt (dvd_refl d)
  have fit : x+(k-1-j) < (k-1)*k+2 := by
    have hm := Nat.le_mul_of_pos_left (k-1) (show 0 < k-1-j by omega)
    rw [Nat.mul_sub, mul_one] at hm
    omega
  let a := y-(j+1) + j%2
  obtain ⟨i,hi,hit⟩ := h a 2 (by decide) (by unfold a; omega)
  rcases lt_trichotomy (a+2*i) y with lt | eq | gt
  · exact left _ hit (by unfold a; omega) lt
  · unfold a at eq; omega
  rcases lt_trichotomy (a+2*i) x with lt | eq | gt'
  · have := before_mono C (show y+1 ≤ a+2*i by omega)
    have := before_hit hit
    have := before_mono C (show a+2*i+1 ≤ x by omega)
    omega
  · unfold a at eq; omega
  · exact right _ hit gt' (by unfold a; omega)

theorem prime_next (hk : 3 ≤ k) (hp : k.Prime) :
    mixed k k + 1 = k*(k-1)+2 := by
  apply le_antisymm (odd_next hk (hp.eq_two_or_odd.resolve_left (by omega)))
  obtain ⟨C,_,hc,ht⟩ := threshold_exact hk
  unfold threshold at hc
  rw [hp.minFac_eq] at hc ht
  by_contra! small
  have h := mixed_lower hk k (hc.restrict (m := mixed k k + 1) (by omega))
  exact (h.trans_le (card_filter_le _ _)).ne ht.symm

/-- A local criterion for exactness. A length k progression has step at most b
and visits all residues modulo g. The two end gaps have size k-1. -/
theorem gap_exact {g e : ℕ} (hk : 3 ≤ k) (hb : 1 ≤ b)
    (hke : k = g+e) (he : 1 ≤ e) (heg : e ≤ g)
    (hsize : b*k ≤ 2*k+(b-1)*g) (hstep : 2*k+(b-1)*g ≤ (b+1)*(k-1)+1)
    (cop : ∀ s, 0 < s → s ≤ b → g.Coprime s)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ b ∧ d ∣ u) :
    mixed k b + 1 = 2*k+(b-1)*g := by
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
      rw [Nat.add_mul, two_mul] at low
      have hi' : s*i+e ≤ s*(k-1) := by
        have hv := Nat.mul_le_mul_left s (show i+e ≤ k-1 by omega)
        rw [Nat.mul_add] at hv
        have := Nat.le_mul_of_pos_left e hs
        omega
      rw [Nat.sub_mul, one_mul] at hl
      have := Nat.le_mul_of_pos_left g hb
      omega
    refine ⟨i,by omega,mem_image.mpr ⟨t-2,mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_mul, two_mul]
    have := Nat.mul_le_mul_right g (show 2 ≤ t by omega)
    rw [two_mul] at this
    omega
  by_contra! small
  have h := mixed_lower hk b (hc.restrict (m := mixed k b+1) (by omega))
  have hsizeC : #C ≤ b := card_image_le.trans (card_range _).le
  exact (h.trans_le (card_filter_le _ _)).not_ge hsizeC

/-- The five-colour specialization holds from k=10 onward in this residue class. -/
theorem five_colours (t : ℕ) : mixed (6*t+10) 4 + 1 = 5*(6*t+10)-9 := by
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

theorem ten_five : mixed 10 4 + 1 = 41 := five_colours 0

end MasterThesis.Exponents
