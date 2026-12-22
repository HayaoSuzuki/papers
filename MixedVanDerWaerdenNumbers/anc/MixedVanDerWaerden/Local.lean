module
public import MixedVanDerWaerden.Cover
public import Mathlib.Data.Nat.Prime.Basic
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

/-- The factor L_D in the span estimate. -/
def charge (D : ℕ) := max 4 (2*D-1)

lemma charge_ge (D : ℕ) : 4 ≤ charge D := le_max_left _ _

private lemma choose_window {D i d : ℕ}
    (hd : 2 ≤ d) (hdD : d ≤ D) (hi : 0 < i) (hij : i+1 < j) (hj : D < j) :
    ∃ a, a < i ∧ i+1 < a+d+1 ∧ a+d+1 ≤ j ∧
      (a = D → d = D → D = 2 ∨ a+d+1 = j) := by
  by_cases done : i-1 = D ∧ d = D ∧ D ≠ 2 ∧ D+d+1 < j
  · exact ⟨D-1,by omega⟩
  exact ⟨min (i-1) (j-1-d),by omega⟩

private def Bad (g : ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  x i + g < x (i+1) ∨ 2 ∣ x (i+1) - x i

private lemma pay {a d D e : ℕ} (hd : 2 ≤ D) (hd' : d ≤ D)
    (edge : a = D → d = D → D = 2 ∨ a+d+1 = j) :
    (if D < a then 2*e else a*e) + d*e + (if a+d+1 = j then 0 else e)
      ≤ charge D * e + e := by
  have h : (if D < a then 2 else a) + d + (if a+d+1 = j then 0 else 1) ≤ charge D + 1 := by
    unfold charge
    split_ifs <;> omega
  have h' := Nat.mul_le_mul_right e h
  simp only [Nat.add_mul,ite_mul,zero_mul,one_mul] at h'
  exact h'

/-- Control the span of every prefix with at least D internal hits.
A long or even internal gap forces a loss of at least k - (charge D)*e. -/
private lemma local_span {g e D m : ℕ} (x : ℕ → ℕ)
    (zero : x 0 = 0) (step : ∀ i < m, x (i+1) ≤ x i + k)
    (window : ∀ i j, 0 < i → i+1 < j → j ≤ m → D < j → Bad g x i →
      ∃ a d, a < i ∧ i+1 < a+d+1 ∧ a+d+1 ≤ j ∧ d ≤ D ∧ x (a+d+1) ≤ x a + d*k ∧
        (a = D → d = D → D = 2 ∨ a+d+1 = j))
    (hk : k = g+e) (hd : 2 ≤ D) (size : charge D * e ≤ k)
    (big : D < m) : x m ≤ m*g + 2*e ∧
      (∀ t, charge D * e + t < k → x m + t = m*g + 2*e →
        ∀ i, 0 < i → i+1 < m → ¬ Bad g x i) := by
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
      (∀ t, charge D * e + t < k → x j + t = j*g + 2*e →
        ∀ i, 0 < i → i+1 < j → ¬ Bad g x i) from this m le_rfl big
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hD
    let bad := fun i => 0 < i ∧ i+1 < j ∧ Bad g x i
    by_cases has : ∃ i, bad i
    · obtain ⟨u,hu⟩ := has
      let i := Nat.findGreatest bad j
      have hi : bad i := Nat.findGreatest_spec (by unfold bad at hu; omega : u ≤ j) hu
      obtain ⟨a,d,ha,hi',hend,hd',hwin,edge⟩ := window i j hi.1 hi.2.1 hj hD hi.2.2
      have pre : x a ≤ a*g + (if D < a then 2*e else a*e) := by
        split
        · exact (ih a (by omega) (by omega) (by omega)).1
        have h := crude a (by omega)
        rwa [hk,Nat.mul_add] at h
      have post : x j ≤ x (a+d+1) + (j-(a+d+1))*g +
          (if a+d+1 = j then 0 else e) := by
        split
        · rename_i eq
          rw [eq]; omega
        let l := j-1-(a+d+1)
        have eq' : a+d+1+l = j-1 := by unfold l; omega
        have tail := run (a+d+1) l (by omega) (by
          intro t ht hu
          by_contra! large
          have ht' : bad t := ⟨by omega,by omega,Or.inl large⟩
          have : t ≤ i := Nat.le_findGreatest (by omega : t ≤ j) ht'
          omega)
        rw [eq'] at tail
        have last := step (j-1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at last
        rw [show j-(a+d+1) = l+1 by omega,Nat.succ_mul]
        omega
      have cost := pay (e := e) hd hd' edge
      rw [hk,Nat.mul_add] at hwin
      have eq : j*g = (a*g+d*g+g) + (j-(a+d+1))*g := by
        rw [← Nat.add_mul,← Nat.succ_mul,← Nat.add_mul,Nat.add_sub_of_le hend]
      constructor
      · omega
      intro t strict
      omega
    · have ok (a l : ℕ) (ha : 0 < a) (hl : a+l < j) :
          x (a+l) ≤ x a + l*g := by
        apply run a l (by omega)
        intro t ht hu
        by_contra! h
        exact has ⟨t,by omega,by omega,Or.inl h⟩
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
      exact fun _ _ _ i hi hij h => has ⟨i,hi,hij,h⟩

/-- A nearly extremal cover is an ordered perturbation of the equally
spaced set. Offsets are nondecreasing with constant parity for odd g. -/
def Profile (C : Finset ℕ) (k g b t : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < b, f i ≤ t) ∧
    (∀ i < b, k-1+i*g-f i ∈ C) ∧
    (∀ z ∈ C, ∃ i < b, z+f i = k-1+i*g) ∧
    (∀ i, i+1 < b → f i ≤ f (i+1) ∧ ¬ 2 ∣ g+f i-f (i+1))

private lemma profile_of_steps {g e t : ℕ} (hke : k = g+e) (hk : 3 ≤ k)
    (x : ℕ → ℕ) (zero : x 0 = 0)
    (step : ∀ i < #C+1, x (i+1) ≤ x i + k)
    (hit : ∀ i < #C, x (i+1)-1 ∈ C)
    (rank : ∀ i ≤ #C, before C (x i) = i)
    (eq : x (#C+1)+t = (#C+1)*g + 2*e)
    (safe : ∀ i, 0 < i → i+1 < #C+1 → ¬ Bad g x i) :
    Profile C k g #C t := by
  have mono (i j : ℕ) (hi : i < j) (hj : j ≤ #C) : x i < x j := by
    by_contra! h
    have w := before_mono C h
    rw [rank j hj,rank i (by omega)] at w
    omega
  have inc (i : ℕ) (hi : i+1 < #C) : x (i+1+1) ≤ x (i+1)+g :=
    le_of_not_gt (fun h => safe (i+1) (by omega) (by omega) (Or.inl h))
  have up (i : ℕ) (hi : i < #C) : x (i+1) ≤ k+i*g := by
    induction i with
    | zero => simpa [zero] using step 0 (by omega)
    | succ i ih =>
      rw [Nat.succ_mul]
      have := inc i hi
      have := ih (by omega)
      omega
  let f := fun i => k+i*g-x (i+1)
  have next (i : ℕ) (hi : i+1 < #C) : f i ≤ f (i+1) ∧ ¬ 2 ∣ g+f i-f (i+1) := by
    have ne : ¬ 2 ∣ x (i+1+1)-x (i+1) := fun h =>
      safe (i+1) (by omega) (by omega) (Or.inr h)
    have := inc i hi
    have := up i (by omega)
    have h := up (i+1) hi
    unfold f
    rw [Nat.succ_mul] at h ⊢
    omega
  have all : C = (range #C).image (fun i => x (i+1)-1) := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact hit i (mem_range.mp hi)
    rw [card_image_of_injOn,card_range]
    intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    change x (i+1)-1 = x (j+1)-1 at h
    have := mono 0 (i+1) (by omega) hi'
    have := mono 0 (j+1) (by omega) hj'
    rcases lt_trichotomy i j with lt|eq|gt
    · have := mono (i+1) (j+1) (by omega) hj'; omega
    · exact eq
    · have := mono (j+1) (i+1) (by omega) hi'; omega
  refine ⟨f,?_,?_,?_,next⟩
  · intro i hi
    have chain (j : ℕ) (hj : j < #C) (ij : i ≤ j) : f i ≤ f j := by
      induction j with
      | zero => rw [show i = 0 by omega]
      | succ j ih =>
        by_cases h : i = j+1
        · rw [h]
        exact (ih (by omega) (by omega)).trans (next j hj).1
    apply (chain (#C-1) (by omega) (by omega)).trans
    have := step #C (by omega)
    have := Nat.le_mul_of_pos_left g (show 0 < #C by omega)
    unfold f
    rw [Nat.sub_add_cancel (by omega),Nat.sub_mul,one_mul]
    rw [Nat.succ_mul] at eq
    omega
  · intro i hi
    have := up i hi
    unfold f
    rw [show k-1+i*g-(k+i*g-x (i+1)) = x (i+1)-1 by omega]
    exact hit i hi
  · intro z hz
    rw [all] at hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have lt := mem_range.mp hi
    have := mono 0 (i+1) (by omega) lt
    have := up i lt
    exact ⟨i,lt,by unfold f; omega⟩

/-- When D = e = 3, overlapping windows exclude a bad gap even
after deleting eight positions, as soon as there are seven hits. -/
private lemma overlapping {p m : ℕ} (x : ℕ → ℕ) (hp : 19 ≤ p) (hm : 8 ≤ m)
    (zero : x 0 = 0) (step : ∀ i < m, x (i+1) ≤ x i + (p+3))
    (prefixBound : ∀ j, 3 < j → j ≤ m → x j ≤ j*p + 6 ∧
      (j*p+3 < x j → ∀ i, 0 < i → i+1 < j → ¬ Bad p x i))
    (window : ∀ i, 0 < i → i+1 < m → Bad p x i →
      ∃ d, 2 ≤ d ∧ d ≤ 3 ∧ ∀ a, a < i → i+1 < a+d+1 → a+d+1 ≤ m →
        x (a+d+1) ≤ x a + d*(p+3))
    (near : m*p ≤ x m + 2) : ∀ i, 0 < i → i+1 < m → ¬ Bad p x i := by
  classical
  intro u hu um bu
  let bad := fun i => 0 < i ∧ i+1 < m ∧ Bad p x i
  let i := Nat.findGreatest bad m
  have hi : bad i := Nat.findGreatest_spec (by omega : u ≤ m) ⟨hu,um,bu⟩
  obtain ⟨ip,im,bi⟩ := hi
  have tail (a : ℕ) (ia : i < a) (am : a ≤ m) : a*p ≤ x a + (if a = m then 2 else 5) := by
    induction am using Nat.decreasingInduction with
    | self => simpa using near
    | of_succ a ha ih =>
      have lower := ih (by omega)
      rw [Nat.succ_mul] at lower
      by_cases endpt : a+1 = m
      · have := step a ha
        split_ifs at * <;> omega
      have good : x (a+1) ≤ x a + p := by
        by_contra! h
        have : a ≤ i := Nat.le_findGreatest (P := bad) ha.le ⟨by omega,by omega,Or.inl h⟩
        omega
      split_ifs at * <;> omega
  have x1 := step 0 (by omega)
  rw [zero,zero_add] at x1
  have x2 := step 1 (by omega)
  have x3 := step 2 (by omega)
  simp only [Nat.reduceAdd] at x2 x3
  obtain ⟨d,lo,up,w⟩ := window i ip im bi
  have forbid (a : ℕ) (ai : a < i) (ia : i+1 < a+d+1) (am : a+d+1 ≤ m)
      (pre : x a + (d*3) ≤ a*p + (if a+d+1 = m then 15 else 12)) : False := by
    have h := tail (a+d+1) (by omega) am
    rw [Nat.succ_mul,Nat.add_mul] at h
    have v := w a ai ia am
    rw [Nat.mul_add] at v
    split_ifs at * <;> omega
  by_cases small : i ≤ 4
  · by_cases first : i = 1
    · exact forbid 0 (by omega) (by omega) (by omega) (by rw [zero,zero_mul]; split <;> omega)
    by_cases second : i ≤ 3 ∧ i ≤ d
    · exact forbid 1 (by omega) (by omega) (by omega) (by rw [one_mul]; split <;> omega)
    by_cases third : i = 3
    · exact forbid 2 (by omega) (by omega) (by omega) (by rw [Nat.two_mul]; split <;> omega)
    have fourth : i = 4 := by omega
    by_cases early : 2*p+3 < x 2
    · have b1 : Bad p x 1 := Or.inl (by change x 1 + p < x 2; omega)
      obtain ⟨v,hv,uv,c⟩ := window 1 (by decide) (by omega) b1
      have z := c 0 (by omega) (by omega) (by omega)
      have l := tail 5 (by omega) (by omega)
      have x4 := step 3 (by omega)
      have x5 := step 4 (by omega)
      simp only [Nat.reduceAdd] at x4 x5
      rw [ite_eq_right (by omega)] at l
      rcases (show v = 2 ∨ v = 3 by omega) with rfl | rfl <;> simp only [zero_add, zero, Nat.reduceAdd] at z <;> omega
    by_cases two : d = 2
    · exact forbid 3 (by omega) (by omega) (by omega) (by split <;> omega)
    exact forbid 2 (by omega) (by omega) (by omega) (by split <;> omega)
  by_cases last : i+1+1 = m ∧ d = 3
  · have := (prefixBound (m-4) (by omega) (by omega)).1
    exact forbid (m-4) (by omega) (by omega) (by omega) (by split <;> omega)
  obtain ⟨a,eq⟩ : ∃ a, i = a+1 := ⟨i-1,by omega⟩
  have pre := prefixBound a (by omega) (by omega)
  by_cases enough : d = 2 ∨ x a ≤ a*p+3
  · exact forbid a (by omega) (by omega) (by omega) (by split <;> omega)
  have run (j : ℕ) (pos : 0 < j) (ja : j < a) : x j ≤ j*p+3 := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j = 0
      · subst j; simpa using x1
      have := ih (by omega) (by omega)
      have good : x (j+1) ≤ x j+p := le_of_not_gt
        (fun h => pre.2 (by omega) j (by omega) ja (Or.inl h))
      rw [Nat.succ_mul]
      omega
  have := run (a-1) (by omega) (by omega)
  exact forbid (a-1) (by omega) (by omega) (by omega) (by split <;> omega)

private lemma local_cover {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D)
    (hke : k = g+e) (size : charge D * e ≤ k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u)
    (hc : Covers k n C) (sub : ∀ z ∈ C, z < n) (big : D ≤ #C) :
    n+1 ≤ (#C+1)*g + 2*e ∧
      (∀ t, charge D * e + t < k ∨ (D = 3 ∧ e = 3 ∧ 19 ≤ g ∧ 7 ≤ #C ∧ t ≤ 8) → n+1+t = (#C+1)*g + 2*e →
        Profile C k g #C t) := by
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
  have windows : ∀ i, 0 < i → i+1 < #C+1 → Bad g x i →
      ∃ d, 2 ≤ d ∧ d ≤ D ∧ ∀ a, a < i → i+1 < a+d+1 → a+d+1 ≤ #C+1 →
        x (a+d+1) ≤ x a + d*k := by
    intro i hi hij bad
    have lt : x i < x (i+1) := by
      by_contra! h
      have w := before_mono C h
      rw [rank _ (by omega), rank _ (by omega)] at w
      omega
    obtain ⟨d,hd',hdD,dv⟩ : ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ x (i+1)-x i := by
      rcases bad with large|even
      · exact divisors _ (by omega) (by have := step i (by omega); omega)
      · exact ⟨2,le_rfl,hd,even⟩
    refine ⟨d,hd',hdD,?_⟩
    intro a ha hu hr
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
  have window : ∀ i j, 0 < i → i+1 < j → j ≤ #C+1 → D < j → Bad g x i →
      ∃ a d, a < i ∧ i+1 < a+d+1 ∧ a+d+1 ≤ j ∧ d ≤ D ∧ x (a+d+1) ≤ x a + d*k ∧
        (a = D → d = D → D = 2 ∨ a+d+1 = j) := by
    intro i j hi hij hj hdj bad
    obtain ⟨d,hd',hdD,h⟩ := windows i hi (by omega) bad
    obtain ⟨a,ha,hu,hr,edge⟩ := choose_window hd' hdD hi hij hdj
    exact ⟨a,d,ha,hu,hr,hdD,h a ha hu (by omega),edge⟩
  obtain ⟨span,rigid⟩ := local_span x zero step window hke hd size (by omega)
  rw [top] at span rigid
  refine ⟨span,fun t strict eq => profile_of_steps hke hk x zero step hit rank
    (by rw [top]; exact eq) ?_⟩
  rcases strict with lt | ⟨rfl,rfl,hg,large,ht⟩
  · exact rigid t lt eq
  subst k
  apply overlapping x hg (by omega) zero step _ windows (by rw [top]; omega)
  intro j hj jm
  obtain ⟨lim,small⟩ := local_span (m := j) x zero (fun i hi => step i (by omega))
    (fun i l hi hil hl => window i l hi hil (by omega)) rfl hd size hj
  refine ⟨lim,fun h => small (j*g+6-x j) ?_ (by omega)⟩
  change 15 + _ < _
  omega

/-- The size hypothesis for the local bound is independent of b once b ≥ D. -/
theorem local_bound {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D) (hb : D ≤ b)
    (hke : k = g+e) (size : charge D * e ≤ k)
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
      have := Nat.mul_le_mul_right e (show D ≤ charge D by unfold charge; omega)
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
    (hke : k = g+e) (he : 1 ≤ e) (size : charge D * e ≤ k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u)
    (steps : ∀ s, 0 < s → s*(k-1)+1 < 2*k+(b-1)*g → s ≤ b ∧ g.Coprime s) :
    w₂ k (b+1) = 2*k+(b-1)*g := by
  have := Nat.mul_le_mul_right e (show 2 ≤ charge D by unfold charge; omega)
  exact le_antisymm (local_bound hk hd hb hke size divisors)
    (gap_lower hk (by omega) hke he (by omega) steps)

/-- Even when b ≥ g, a prime gap works if every possible step is below g. -/
theorem prime_gap {D g e : ℕ} (hd : 2 ≤ D) (hb : D ≤ b) (hbk : b+3 ≤ k)
    (hke : k = g+e) (he : 2 ≤ e) (size : charge D * e ≤ k) (prime : g.Prime)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u) :
    w₂ k (b+1) = 2*k+(b-1)*g := by
  apply local_exact (by omega) hd hb hke (by omega) size divisors
  intro s hs fits
  have h : 4*e ≤ k := (Nat.mul_le_mul_right e (charge_ge D)).trans size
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

theorem prime_six_one {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (hr : p % 6 = 1)
    (hb : 3 ≤ b) (hu : b ≤ p) :
    w₂ (p+3) (b+1) = 2*(p+3)+(b-1)*p := by
  apply prime_gap (D := 3) (e := 3) (by decide) hb (by omega) rfl (by decide)
    (by change 15 ≤ p+3; omega) hp
  intro u hg hk
  by_cases mid : u = p+2
  · exact ⟨3,by decide,by decide,by omega⟩
  · exact ⟨2,by decide,by decide,by omega⟩

theorem prime_endpoint {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (hr : p % 6 = 1) :
    w₂ (p+3) (p+1) = p*p+p+6 ∧ p*p+p+6 < p*(p+3) := by
  rw [prime_six_one hp hl hr (by omega) le_rfl, Nat.sub_mul, one_mul, Nat.mul_add]
  have := Nat.le_mul_of_pos_left p hp.pos
  rw [Nat.mul_add p, Nat.mul_comm p 3]
  omega

theorem twenty_colours : w₂ 22 20 = 386 :=
  prime_six_one (p := 19) (b := 19) (by decide) (by decide) (by decide) (by decide) le_rfl

/-- Covers close to the extremal length have small ordered displacements. -/
theorem stability {D g e t : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D) (hb : D ≤ b)
    (hke : k = g+e) (strict : charge D * e + t < k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u)
    (hn : n+1+t = (b+1)*g + 2*e) (hc : Covers k n C)
    (sub : ∀ z ∈ C, z < n) (small : #C ≤ b) :
    #C = b ∧ Profile C k g b t := by
  have := Nat.mul_le_mul_right e (show D ≤ charge D by unfold charge; omega)
  have := Nat.le_mul_of_pos_left e (show 0 < D by omega)
  have big : D ≤ #C := by
    have hN : D*k ≤ n := by
      have h := Nat.mul_le_mul_right g hb
      rw [Nat.succ_mul] at hn
      rw [hke,Nat.mul_add]
      omega
    have := hc.jump (by omega : 0 < k) (a := 0) (r := D) (by omega)
    have := before_le C (0+D*k)
    omega
  obtain ⟨span,close⟩ := local_cover hk hd hke (by omega) divisors hc sub big
  have eq : #C = b := by
    by_contra! h
    have := Nat.mul_le_mul_right g (show #C+1 ≤ b by omega)
    rw [Nat.succ_mul] at hn
    omega
  rw [eq] at close
  exact ⟨eq,close t (Or.inl strict) hn⟩

theorem stability_eight {p : ℕ} (hp : 19 ≤ p) (hb : 7 ≤ b)
    (divisors : ∀ u, p < u → u ≤ p+3 → ∃ d, 2 ≤ d ∧ d ≤ 3 ∧ d ∣ u)
    (hn : n+9 = (b+1)*p + 6) (hc : Covers (p+3) n C)
    (sub : ∀ z ∈ C, z < n) (small : #C ≤ b) :
    #C = b ∧ Profile C (p+3) p b 8 := by
  have big : 3 ≤ #C := by
    have := Nat.mul_le_mul_right p (show 8 ≤ b+1 by omega)
    have jump := hc.jump (by omega : 0 < p+3) (a := 0) (r := 3) (by omega)
    have := before_le C (0+3*(p+3))
    omega
  obtain ⟨span,close⟩ := local_cover (by omega) (by decide : 2 ≤ 3) rfl
    (by change 15 ≤ p+3; omega) divisors hc sub big
  have eq : #C = b := by
    by_contra! h
    have := Nat.mul_le_mul_right p (show #C+1 ≤ b by omega)
    rw [Nat.succ_mul] at hn
    omega
  rw [eq] at close
  exact ⟨eq,close 8 (Or.inr ⟨rfl,rfl,hp,hb,le_rfl⟩) (by omega)⟩

/-- Rigidity on the last interval before the threshold. The conclusion
also applies when the indicated set fails to cover and no small cover exists. -/
theorem rigid {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D) (hb : D ≤ b)
    (hke : k = g+e) (strict : charge D * e < k)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u)
    (hn : n+1 = 2*k+(b-1)*g) (hc : Covers k n C)
    (sub : ∀ z ∈ C, z < n) (small : #C ≤ b) :
    #C = b ∧ C = (range b).image (fun i => k-1+i*g) := by
  have val : n+1 = (b+1)*g + 2*e := by
    have := Nat.le_mul_of_pos_left g (show 0 < b by omega)
    rw [Nat.sub_mul,one_mul] at hn
    rw [Nat.succ_mul]
    omega
  obtain ⟨eq,f,hf,hit,all,_⟩ := stability hk hd hb hke (t := 0) strict divisors val hc sub small
  refine ⟨eq,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,h⟩ := all z hz
    exact mem_image.mpr ⟨i,mem_range.mpr hi,by have := hf i hi; omega⟩
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have h := hit i (mem_range.mp hi)
    rwa [show f i = 0 by have := hf i (mem_range.mp hi); omega,Nat.sub_zero] at h

/-- Horizontal and vertical progressions suffice for this bound. R y lists
the columns of the selected points in row y of an n by k rectangle. -/
theorem rectangle {D g e : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ D) (hb : D ≤ b)
    (hke : k = g+e) (strict : charge D * e < k)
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

/-- First cutoff on the chain of powers, with exponents starting at zero. -/
theorem prime_chain {p q : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (hr : p % 6 = 1)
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

/-- On [0,(k-1)g], the interior multiples of g meet every progression. -/
theorem boundary_lower {g : ℕ} (hg : g.Prime) (hk : g+2 ≤ k) :
    (k-1)*g+2 ≤ w₂ k (k-1) := by
  let C := (range (k-2)).image (fun j => (j+1)*g)
  have hpos := hg.pos
  have cov : Covers k ((k-1)*g+1) C := by
    intro a s hs he
    have sb : s ≤ g := by
      by_contra! h
      have := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < k-1)
      rw [Nat.mul_comm g] at this
      omega
    rcases sb.eq_or_lt with rfl|lt
    · rw [Nat.mul_comm s] at he
      have ha : a = 0 := by omega
      exact ⟨1,by omega,mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [ha]⟩⟩
    obtain ⟨i,hi,t,ht⟩ := residue hpos (a+(s-1)) s (Nat.coprime_of_lt_prime hs.ne' lt hg)
    have eq : a+s*(i+1) = t*g := by
      rw [Nat.mul_comm g] at ht
      rw [Nat.mul_succ]
      omega
    have ti : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega,zero_mul,Nat.mul_succ] at eq
      omega
    have tt : t < k-1 := by
      have h := Nat.mul_lt_mul_of_pos_left (show i+1 < k-1 by omega) hs
      exact Nat.lt_of_mul_lt_mul_right (by omega : t*g < (k-1)*g)
    refine ⟨i+1,by omega,mem_image.mpr ⟨t-1,mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_add_cancel ti,eq]
  by_contra! small
  have h := (least_length (by omega : 0 < k) (k-1)).1 _ (cov.restrict (by omega))
  have hC : #C ≤ k-2 := card_image_le.trans (card_range _).le
  have := h.trans ((card_filter_le _ _).trans hC)
  omega

private lemma offsets {g e t : ℕ} (odd : g % 2 = 1) (hke : k = g+e)
    (he : 2 ≤ e) (small : t+1 < g) (eg : e < g) (hg : 1 < g)
    (prof : Profile C k g b t) (cov : Covers k ((k-1)*g+2) C) : False := by
  obtain ⟨f,le,_,all,step⟩ := prof
  have parity (i : ℕ) (hi : i < b) : f i % 2 = f 0 % 2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := (step i hi).2
      have := ih (by omega)
      have := le (i+1) hi
      omega
  have get (a : ℕ) (ha : a ≤ 1) : (e-1-a) % 2 = f 0 % 2 := by
    obtain ⟨u,_,h⟩ := cov a g (by omega) (by rw [Nat.mul_comm g]; omega)
    obtain ⟨i,hi,eq⟩ := all _ h
    have low : a+f i < g := by have := le i hi; omega
    have hmod : a+f i = e-1 := by
      have ev : a+f i+g*u = e-1+g*(i+1) := by
        rw [Nat.mul_succ,Nat.mul_comm g i]; omega
      have h := congrArg (fun z => z % g) ev
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
        Nat.mod_eq_of_lt (show e-1 < g by omega)] using h
    rw [show e-1-a = f i by omega]
    exact parity i hi
  have := get 0 (by decide)
  have := get 1 le_rfl
  omega

/-- When the first step of size g becomes possible, the next two
residue classes force incompatible parities of the offsets. -/
theorem boundary {D g e : ℕ} (hd : 2 ≤ D) (hb : D ≤ k-2) (hke : k = g+e)
    (he : 2 ≤ e) (strict : charge D * e + (2*e-3) < k)
    (hg : g.Prime) (odd : g % 2 = 1)
    (divisors : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u) :
    w₂ k (k-1) = (k-1)*g+2 := by
  have := Nat.mul_le_mul_right e (charge_ge D)
  refine le_antisymm ?_ (boundary_lower hg (by omega))
  apply (least_length (by omega : 0 < k) (k-1)).2
  intro S cover
  by_contra! small
  let n := (k-1)*g+2
  let C := S.filter (· < n)
  have hc : Covers k n C := cover.restrict le_rfl
  have le : #C ≤ k-2 := (card_filter_le _ _).trans (by omega)
  have eq : n+1+(2*e-3) = (k-2+1)*g+2*e := by
    unfold n
    rw [show k-2+1 = k-1 by omega]; omega
  have prof := (stability (by omega) hd hb hke strict divisors eq hc
    (fun _ h => (mem_filter.mp h).2) le).2
  exact offsets odd hke he (by omega) (by omega) hg.one_lt prof hc

theorem prime_next {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) (hr : p % 6 = 1) :
    w₂ (p+3) (p+2) = (p+2)*p+2 := by
  apply boundary (D := 3) (e := 3) (by decide) (by omega) rfl (by decide)
    (by change 18 < p+3; omega) hp (by omega)
  intro u hu ht
  by_cases mid : u = p+2
  · exact ⟨3,by decide,by decide,by omega⟩
  · exact ⟨2,by decide,by decide,by omega⟩

theorem twenty_one_colours : w₂ 22 21 = 401 :=
  prime_next (p := 19) (by decide) le_rfl (by decide)

end MixedVanDerWaerden
