module
public import MixedVanDerWaerden.Cover
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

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

/-- Only differences that actually fit in the interval need to be tested. -/
theorem gap_lower {g e : ℕ} (hk : 3 ≤ k) (hb : 1 ≤ b)
    (hke : k = g+e) (he : 1 ≤ e) (heg : e ≤ g)
    (steps : ∀ s, 0 < s → s*(k-1)+1 < 2*k+(b-1)*g → s ≤ b ∧ g.Coprime s) :
    2*k+(b-1)*g ≤ w₂ k (b+1) := by
  let C := (range b).image (fun j => k-1+j*g)
  have hc : Covers k (2*k+(b-1)*g-1) C := by
    intro a s hs hl
    obtain ⟨sb,cop⟩ := steps s hs (by omega)
    obtain ⟨i,hi,t,ht⟩ := residue (by omega : 0 < g) (a+(g-e)) s cop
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
  refine le_antisymm up (gap_lower hk hb hke he heg ?_)
  intro s hs hl
  have sb : s ≤ b := by
    by_contra! big
    have := Nat.mul_le_mul_right (k-1) (show b+1 ≤ s by omega)
    omega
  exact ⟨sb,cop s hs sb⟩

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

/- Number the hits from one, and adjoin the two boundary points.
In the zero-based interval, x i is one past the i-th hit. -/
private lemma ranks (C : Finset ℕ) (inside : ∀ z ∈ C, z < n) :
    ∃ x : ℕ → ℕ, x 0 = 0 ∧ x (#C+1) = n+1 ∧
      (∀ i ≤ #C, before C (x i) = i) ∧
      (∀ i ≤ #C, before C (x (i+1)-1) = i ∧ 0 < x (i+1)) ∧
      (∀ i < #C, x (i+1)-1 ∈ C) := by
  have top : before C n = #C := congrArg Finset.card (filter_true_of_mem inside)
  have existsHit (i : ℕ) (hi : i < #C) :
      ∃ z ∈ C, before C z = i ∧ before C (z+1) = i+1 := by
    have ex : ∃ z, i < before C (z+1) :=
      ⟨n,lt_of_lt_of_le (by omega : i < before C n) (before_mono C (by omega))⟩
    let z := Nat.find ex
    have up : i < before C (z+1) := Nat.find_spec ex
    have low : before C z ≤ i := by
      by_cases hz : z = 0
      · simp [hz,before]
      have h := Nat.find_min ex (show z-1 < z by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      omega
    have eq := before_add C (show z ≤ z+1 by omega)
    have sub : C.filter (fun t => z ≤ t ∧ t < z+1) ⊆ {z} := by
      intro t ht
      have := (mem_filter.mp ht).2
      exact mem_singleton.mpr (by omega)
    have hcard := card_le_card sub
    rw [card_singleton] at hcard
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #(C.filter (fun t => z ≤ t ∧ t < z+1)) by omega)
    have htz := mem_singleton.mp (sub ht)
    exact ⟨z,htz ▸ (mem_filter.mp ht).1,by omega,by omega⟩
  choose f hf using existsHit
  let x : ℕ → ℕ
    | 0 => 0
    | i+1 => if h : i < #C then f i h + 1 else n+1
  refine ⟨x,rfl,by simp [x],?_,?_,?_⟩
  · rintro (_|i) hi
    · simp [x,before]
    · simpa [x, show i < #C by omega] using (hf i (by omega)).2.2
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · simp [x,top]
    · simp [x,lt,(hf i lt).2.1]
  · intro i hi
    simpa [x,hi] using (hf i hi).1

/-- Control the span of every prefix with at least D internal hits.
The rightmost long internal gap pays for the preceding short prefix. -/
private lemma local_span {g e D m : ℕ} (x : ℕ → ℕ)
    (zero : x 0 = 0) (step : ∀ i < m, x (i+1) ≤ x i + k)
    (window : ∀ i j, 0 < i → i+1 < j → j ≤ m → D < j → x i + g < x (i+1) →
      ∃ a d, a < i ∧ i+1 < a+d+1 ∧ a+d+1 ≤ j ∧ d ≤ D ∧ x (a+d+1) ≤ x a + d*k)
    (hk : k = g+e) (hd : 2 ≤ D) (size : 2*D*e ≤ k)
    (big : D < m) : x m ≤ m*g + 2*e ∧
      (2*D*e < k → x m = m*g + 2*e →
        ∀ i, 0 < i → i < m → x i = k+(i-1)*g) := by
  have crude (j : ℕ) (hj : j ≤ m) : x j ≤ j*k := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (step j hj).trans (Nat.add_le_add_right (ih (by omega)) _)
  have run (a l : ℕ) (hl : a+l ≤ m)
      (h : ∀ t, a ≤ t → t < a+l → x (t+1) ≤ x t + g) :
      x (a+l) ≤ x a + l*g := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul,← Nat.add_assoc (x a)]
      exact (h (a+l) (by omega) (by omega)).trans
        (Nat.add_le_add_right (ih (by omega) (fun t ht hu => h t ht (by omega))) _)
  suffices ∀ j ≤ m, D < j → x j ≤ j*g + 2*e ∧
      (2*D*e < k → x j = j*g + 2*e →
        ∀ i, 0 < i → i < j → x i = k+(i-1)*g) from this m le_rfl big
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hD
    let bad := fun i => 0 < i ∧ i+1 < j ∧ x i + g < x (i+1)
    by_cases has : ∃ i, bad i
    · obtain ⟨u,hu⟩ := has
      let i := Nat.findGreatest bad j
      have hi : bad i := Nat.findGreatest_spec (by unfold bad at hu; omega : u ≤ j) hu
      obtain ⟨a,d,ha,hi',hend,hd',hwin⟩ := window i j hi.1 hi.2.1 hj hD hi.2.2
      have pre : x a ≤ a*g + D*e := by
        by_cases h : D < a
        · have := (ih a (by omega) (by omega) h).1
          have := Nat.mul_le_mul_right e hd
          omega
        have := crude a (by omega)
        rw [hk,Nat.mul_add] at this
        have := Nat.mul_le_mul_right e (show a ≤ D by omega)
        omega
      have post : x j ≤ x (a+d+1) + (j-(a+d+1))*g + e := by
        by_cases eq : a+d+1 = j
        · rw [eq]; omega
        let l := j-1-(a+d+1)
        have eq' : a+d+1+l = j-1 := by unfold l; omega
        have tail := run (a+d+1) l (by omega) (by
          intro t ht hu
          by_contra! large
          have ht' : bad t := ⟨by omega,by omega,large⟩
          have : t ≤ i := Nat.le_findGreatest (by omega : t ≤ j) ht'
          omega)
        rw [eq'] at tail
        have last := step (j-1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at last
        rw [show j-(a+d+1) = l+1 by omega,Nat.succ_mul]
        omega
      have cost := Nat.mul_le_mul_right e hd'
      rw [Nat.mul_assoc] at size
      rw [hk,Nat.mul_add] at hwin
      have eq : j*g = (a*g+d*g+g) + (j-(a+d+1))*g := by
        rw [← Nat.add_mul,← Nat.succ_mul,← Nat.add_mul,Nat.add_sub_of_le hend]
      constructor
      · omega
      intro strict
      rw [Nat.mul_assoc] at strict
      omega
    · have ok (a l : ℕ) (ha : 0 < a) (hl : a+l < j) :
          x (a+l) ≤ x a + l*g := by
        apply run a l (by omega)
        intro t ht hu
        by_contra! h
        exact has ⟨t,by unfold bad; omega⟩
      have first : x 1 ≤ k := by simpa [zero] using step 0 (by omega)
      have last := step (j-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at last
      have pre (i : ℕ) (hi : 0 < i) (hij : i < j) : x i ≤ k+(i-1)*g := by
        have h := ok 1 (i-1) (by decide) (by omega)
        rw [Nat.add_sub_of_le hi] at h
        omega
      constructor
      · have h := pre (j-1) (by omega) (by omega)
        rw [Nat.sub_sub,Nat.sub_mul,Nat.two_mul] at h
        have := Nat.mul_le_mul_right g (show 2 ≤ j by omega)
        rw [Nat.two_mul] at this
        omega
      intro _ eq i hi hij
      have h := ok i (j-1-i) hi (by omega)
      rw [Nat.add_sub_of_le (show i ≤ j-1 by omega)] at h
      have decomp : j*g = (i-1)*g+(j-1-i)*g+2*g := by
        rw [← Nat.add_mul,← Nat.add_mul,show i-1+(j-1-i)+2 = j by omega]
      have := pre i hi hij
      omega

private lemma local_cover {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D)
    (hke : k = g+e) (size : 2*D*e ≤ k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u)
    (hc : Covers k n C) (sub : ∀ z ∈ C, z < n) (big : D ≤ #C) :
    n+1 ≤ (#C+1)*g + 2*e ∧
      (2*D*e < k → n+1 = (#C+1)*g + 2*e →
        C = (range #C).image (fun i => k-1+i*g)) := by
  obtain ⟨x,zero,top,rank,prev,hit⟩ := ranks C sub
  have bound (i : ℕ) (hi : i ≤ #C) : x (i+1)-1 ≤ n := by
    rcases hi.eq_or_lt with rfl | lt
    · rw [top]; omega
    exact (sub _ (hit i lt)).le
  have step (i : ℕ) (hi : i < #C+1) : x (i+1) ≤ x i + k := by
    by_contra! far
    have h := bound i (by omega)
    have jump := hc.jump (by omega : 0 < k) (a := x i) (r := 1) (by rw [one_mul]; omega)
    rw [one_mul,rank i (by omega)] at jump
    have := before_mono C (show x i + k ≤ x (i+1)-1 by omega)
    have := (prev i (by omega)).1
    omega
  have window : ∀ i j, 0 < i → i+1 < j → j ≤ #C+1 → D < j → x i + g < x (i+1) →
      ∃ a d, a < i ∧ i+1 < a+d+1 ∧ a+d+1 ≤ j ∧ d ≤ D ∧ x (a+d+1) ≤ x a + d*k := by
    intro i j hi hij hj hdj large
    obtain ⟨d,hd',hdD,dv⟩ := divisors (x (i+1)-x i) (by omega)
      (by have := step i (by omega); omega)
    let a := min (i-1) (j-1-d)
    have ha : a < i := by unfold a; omega
    have hu : i+1 < a+d+1 := by unfold a; omega
    have hr : a+d+1 ≤ j := by unfold a; omega
    refine ⟨a,d,ha,hu,hr,hdD,?_⟩
    by_contra! far
    have h := bound (a+d) (by omega)
    have fit : x a + d*k ≤ n := by omega
    have cnt := before_mono C (show x a + d*k ≤ x (a+d+1)-1 by omega)
    rw [(prev (a+d) (by omega)).1] at cnt
    have jump := hc.jump (by omega : 0 < k) fit
    rw [rank a (by omega)] at jump
    have left : x a ≤ x i - 1 := by
      by_contra! hlt
      have w := before_mono C (show x i ≤ x a by omega)
      rw [rank i (by omega),rank a (by omega)] at w
      omega
    have right : x (i+1)-1 < x a + d*k := by
      by_contra! hle
      have w := before_mono C hle
      rw [(prev i (by omega)).1] at w
      omega
    have h₁ := hit (i-1) (by omega)
    rw [Nat.sub_add_cancel hi] at h₁
    have pos := (prev (i-1) (by omega)).2
    rw [Nat.sub_add_cancel hi] at pos
    apply hc.no_collision (by omega : 0 < k) (by omega : 0 < d) fit _
      h₁ (hit i (by omega)) left right (by omega)
    · rwa [show x (i+1)-1-(x i-1) = x (i+1)-x i by omega]
    · rw [rank a (by omega)]
      exact cnt
  obtain ⟨span,rigid⟩ := local_span x zero step window hke hd size (by omega)
  rw [top] at span rigid
  refine ⟨span,fun strict eq => Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have lt := mem_range.mp hi
    have h := hit i lt
    rw [rigid strict eq (i+1) (by omega) (by omega),Nat.add_sub_cancel] at h
    rwa [show k-1+i*g = k+i*g-1 by omega]
  · rw [card_image_of_injective _ (by
        intro i j eq
        exact Nat.eq_of_mul_eq_mul_right (by
          have := Nat.le_mul_of_pos_left e (show 0 < 2*D by omega)
          omega : 0 < g) (Nat.add_left_cancel eq)),card_range]

/-- The size hypothesis for the local bound is independent of b once b ≥ D. -/
theorem local_bound {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D) (hb : D ≤ b)
    (hke : k = g+e) (size : 2*D*e ≤ k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u) :
    w₂ k (b+1) ≤ 2*k+(b-1)*g := by
  let n := 2*k+(b-1)*g
  apply (least_length (by omega : 0 < k) (b+1)).2
  change Forces k (b+1) n
  intro S cover
  let C := S.filter (· < n)
  have hc : Covers k n C := cover.restrict le_rfl
  have sub : ∀ z ∈ C, z < n := fun _ h => (mem_filter.mp h).2
  have big : D ≤ #C := by
    have hN : D*k ≤ n := by
      have h := Nat.mul_le_mul_right g (show D-1 ≤ b-1 by omega)
      rw [Nat.sub_mul,one_mul] at h
      rw [Nat.mul_assoc] at size
      rw [hke,Nat.mul_add]
      unfold n
      omega
    have := hc.jump (by omega : 0 < k) (a := 0) (r := D) (by omega)
    have := before_le C (0+D*k)
    omega
  have span := (local_cover hk hd hke size divisors hc sub big).1
  rw [Nat.succ_mul] at span
  by_contra! small
  have hs : #C ≤ b := (card_filter_le _ _).trans (by omega)
  have h := Nat.mul_le_mul_right g hs
  unfold n at span
  rw [Nat.sub_mul,one_mul] at span
  omega

theorem local_exact {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D) (hb : D ≤ b)
    (hke : k = g+e) (he : 1 ≤ e) (size : 2*D*e ≤ k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u)
    (steps : ∀ s, 0 < s → s*(k-1)+1 < 2*k+(b-1)*g → s ≤ b ∧ g.Coprime s) :
    w₂ k (b+1) = 2*k+(b-1)*g := by
  have := Nat.mul_le_mul_right e (show 2 ≤ 2*D by omega)
  exact le_antisymm (local_bound hk hd hb hke size divisors)
    (gap_lower hk (by omega) hke he (by omega) steps)

/-- Even when b ≥ g, a prime gap works if every possible step is below g. -/
theorem prime_gap {D g e : ℕ} (hd : 2 ≤ D) (hb : D ≤ b) (hbk : b+3 ≤ k)
    (hke : k = g+e) (he : 2 ≤ e) (size : 2*D*e ≤ k) (prime : g.Prime)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u) :
    w₂ k (b+1) = 2*k+(b-1)*g := by
  apply local_exact (by omega) hd hb hke (by omega) size divisors
  intro s hs fits
  have h : 4*e ≤ k := (Nat.mul_le_mul_right e (by omega : 4 ≤ 2*D)).trans size
  have bg := Nat.mul_le_mul_right g (show b+3 ≤ k from hbk)
  rw [Nat.add_mul,Nat.mul_comm k g] at bg
  rw [Nat.sub_mul,one_mul] at fits
  have pos := Nat.le_mul_of_pos_left g (by omega : 0 < b)
  constructor
  · by_contra! large
    have h₁ := Nat.mul_le_mul_right (k-1) (show b+1 ≤ s by omega)
    rw [Nat.add_mul,one_mul,Nat.mul_sub,mul_one,
      show b*k = b*g+b*e by rw [hke,Nat.mul_add]] at h₁
    have h₂ := Nat.mul_le_mul_left (b-1) he
    rw [Nat.mul_two,Nat.sub_mul,one_mul] at h₂
    omega
  · apply Nat.coprime_of_lt_prime (by omega) _ prime
    by_contra! large
    have h₁ := Nat.mul_le_mul_right (k-1) (show g ≤ s by omega)
    rw [Nat.mul_sub,mul_one] at h₁
    omega

theorem prime_six_one {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) (hr : p % 6 = 1)
    (hb : 3 ≤ b) (hu : b ≤ p) :
    w₂ (p+3) (b+1) = 2*(p+3)+(b-1)*p := by
  apply prime_gap (D := 3) (e := 3) (by decide) hb (by omega) rfl (by decide) (by omega) hp
  intro u hg hk
  by_cases mid : u = p+2
  · exact ⟨3,by decide,by decide,by omega⟩
  · exact ⟨2,by decide,by decide,by omega⟩

theorem prime_endpoint {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) (hr : p % 6 = 1) :
    w₂ (p+3) (p+1) = p*p+p+6 ∧ p*p+p+6 < p*(p+3) := by
  rw [prime_six_one hp hl hr (by omega) le_rfl, Nat.sub_mul, one_mul, Nat.mul_add]
  have := Nat.le_mul_of_pos_left p hp.pos
  rw [Nat.mul_add p, Nat.mul_comm p 3]
  omega

theorem twenty_colours : w₂ 22 20 = 386 :=
  prime_six_one (p := 19) (b := 19) (by decide) le_rfl (by decide) (by decide) le_rfl

/-- Rigidity on the last interval before the threshold. The conclusion
also applies when the indicated set fails to cover and no small cover exists. -/
theorem rigid {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D) (hb : D ≤ b)
    (hke : k = g+e) (strict : 2*D*e < k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u)
    (hn : n+1 = 2*k+(b-1)*g) (hc : Covers k n C)
    (sub : ∀ z ∈ C, z < n) (small : #C ≤ b) :
    #C = b ∧ C = (range b).image (fun i => k-1+i*g) := by
  have pos : 0 < g := by
    have := Nat.le_mul_of_pos_left e (show 0 < 2*D by omega)
    omega
  have big : D ≤ #C := by
    have hN : D*k ≤ n := by
      have h := Nat.mul_le_mul_right g (show D-1 ≤ b-1 by omega)
      rw [Nat.sub_mul,one_mul] at h
      rw [Nat.mul_assoc] at strict
      rw [hke,Nat.mul_add]
      omega
    have := hc.jump (by omega : 0 < k) (a := 0) (r := D) (by omega)
    have := before_le C (0+D*k)
    omega
  obtain ⟨span,unique⟩ := local_cover hk hd hke strict.le divisors hc sub big
  have val : n+1 = (b+1)*g + 2*e := by
    have := Nat.le_mul_of_pos_left g (show 0 < b by omega)
    rw [Nat.sub_mul,one_mul] at hn
    rw [Nat.succ_mul]
    omega
  have eq : #C = b := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right (show #C+1 < b+1 by omega) pos
    omega
  rw [eq] at unique
  exact ⟨eq,unique strict val⟩

/-- Horizontal and vertical progressions suffice for this bound. R y lists
the columns of the selected points in row y of an n by k rectangle. -/
theorem rectangle {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D) (hb : D ≤ b)
    (hke : k = g+e) (strict : 2*D*e < k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u)
    (hn : n+1 = 2*k+(b-1)*g) (R : ℕ → Finset ℕ)
    (rows : ∀ y < k, Covers k n (R y)) (sub : ∀ y < k, ∀ z ∈ R y, z < n)
    (cols : ∀ z < n, ∃ y < k, z ∈ R y) :
    n + (b+1)*(k*b) ≤ b + (b+1)*(∑ y ∈ range k, #(R y)) := by
  let A := (range b).image (fun i => k-1+i*g)
  have cost (y : ℕ) (hy : y ∈ range k) :
      #(R y \ A) + (b+1)*b ≤ (b+1)*#(R y) := by
    by_cases small : #(R y) ≤ b
    · obtain ⟨eq,hA⟩ := rigid hk hd hb hke strict divisors hn
        (rows y (mem_range.mp hy)) (sub y (mem_range.mp hy)) small
      have : R y \ A = ∅ := by change R y = A at hA; simp [hA]
      simp [this,eq]
    · have le : #(R y \ A) ≤ #(R y) := card_le_card sdiff_subset
      have := Nat.mul_le_mul_left b (show b+1 ≤ #(R y) by omega)
      rw [Nat.mul_comm (b+1) b, Nat.succ_mul b (#(R y))]
      omega
  have total := sum_le_sum cost
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,← mul_sum,
    Nat.mul_left_comm k (b+1)] at total
  have all : range n ⊆ A ∪ (range k).biUnion (fun y => R y \ A) := by
    intro z hz
    by_cases h : z ∈ A
    · exact mem_union_left _ h
    obtain ⟨y,hy,hit⟩ := cols z (mem_range.mp hz)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_range.mpr hy,mem_sdiff.mpr ⟨hit,h⟩⟩)
  have bound := (card_le_card all).trans ((card_union_le _ _).trans
    (Nat.add_le_add (show #A ≤ b from card_image_le.trans (card_range b).le) card_biUnion_le))
  rw [card_range] at bound
  omega

theorem rectangle_385 (R : ℕ → Finset ℕ)
    (rows : ∀ y < 22, Covers 22 385 (R y)) (sub : ∀ y < 22, ∀ z ∈ R y, z < 385)
    (cols : ∀ z < 385, ∃ y < 22, z ∈ R y) :
    437 ≤ ∑ y ∈ range 22, #(R y) := by
  have h := rectangle (k := 22) (D := 3) (b := 19) (g := 19) (e := 3) (by decide)
    (by decide) (by decide) rfl (by decide) (by
      intro u hg hk
      by_cases mid : u = 21
      · exact ⟨3,by decide,by decide,by omega⟩
      · exact ⟨2,by decide,by decide,by omega⟩) rfl R rows sub cols
  omega

/-- A colouring with 436 singleton colours and a final colour cannot
avoid even the horizontal and vertical progressions on this rectangle. -/
theorem mixed_rectangle (f : ℕ → ℕ → Option (Fin 436))
    (unique : ∀ y < 22, ∀ x < 385, ∀ v < 22, ∀ u < 385, ∀ c,
      f y x = some c → f v u = some c → y = v ∧ x = u)
    (rows : ∀ y < 22, ∀ a s : ℕ, 0 < s → a+s*21 < 385 →
      ∃ i < 22, ∃ c, f y (a+s*i) = some c)
    (cols : ∀ x < 385, ∃ y < 22, ∃ c, f y x = some c) : False := by
  let R := fun y => (range 385).filter (fun x => ∃ c, f y x = some c)
  have sub (y : ℕ) (_ : y < 22) (x : ℕ) (hx : x ∈ R y) : x < 385 :=
    mem_range.mp (mem_filter.mp hx).1
  have lower : 437 ≤ ∑ y ∈ range 22, #(R y) := by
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
  have small : #S ≤ 436 := by simpa using Fintype.card_le_of_injective col inj
  unfold S at small
  rw [card_sigma] at small
  omega

/-- First cutoff on the chain of powers, with exponents starting at zero. -/
theorem prime_chain {p q : ℕ} (hp : p.Prime) (hl : 19 ≤ p) (hr : p % 6 = 1)
    (hb : 3 ≤ b) (hu : b ≤ p) (hq : 1 < q) :
    IsLeast {X : ℕ | ∃ m : ℕ, q^m ≤ X ∧ Forces (p+3) (b+1) (m+1)}
      (q^((b+1)*p+5)) := by
  have least := least_length (by omega : 0 < p+3) (b+1)
  have eq : w₂ (p+3) (b+1) = (b+1)*p+5+1 := by
    rw [prime_six_one hp hl hr hb hu,Nat.sub_mul,one_mul,Nat.succ_mul b p]
    have := Nat.le_mul_of_pos_left p (by omega : 0 < b)
    omega
  rw [eq] at least
  refine ⟨⟨_,le_rfl,least.1⟩,?_⟩
  rintro X ⟨m,hm,hforce⟩
  have h := least.2 (show m+1 ∈ {n | Forces (p+3) (b+1) n} from hforce)
  exact (Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_of_succ_le_succ h)).trans hm

end MixedVanDerWaerden
