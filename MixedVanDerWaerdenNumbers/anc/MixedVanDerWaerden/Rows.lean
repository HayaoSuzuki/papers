module
public import MixedVanDerWaerden.Classification

/-! Evaluating all colour counts below k from a single interval of composite
integers ending at k. The upper bound on the least factors may vary with k. -/
@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset

variable {g k r p D n : ℕ}

private lemma cover_lower {C : Finset ℕ} (hk : 0 < k)
    (hc : Covers k n C) (size : #C < r) : n+1 ≤ w₂ k r := by
  by_contra! small
  have h := (least_length hk r).1 _ (hc.restrict (by omega))
  have := h.trans (card_filter_le _ _)
  omega

/-- If the first usable spacing is k-1 there is just one exceptional
progression to test. In zero-based coordinates it starts at zero. -/
theorem unit_drop (hg : 4 ≤ g) (hr : 3 ≤ r) (rough : r ≤ g.minFac)
    (even : 2 ∣ g+1) :
    w₂ (g+1) r = r*g + (if r = g.minFac then 2 else 1) := by
  let C := (range (r-1)).image (fun j => (j+1)*g)
  have small : #C < r := by
    have : #C ≤ r-1 := card_image_le.trans (card_range _).le
    omega
  have short (a s : ℕ) (hs : 0 < s) (he : a+s*g < r*g) :
      ∃ i < g+1, a+s*i ∈ C := by
    have lt : s < r := Nat.lt_of_mul_lt_mul_right (by omega : s*g < r*g)
    obtain ⟨i,hi,t,ht⟩ := residue (by omega : 0 < g) (a+(s-1)) s
      (Nat.coprime_of_lt_minFac hs.ne' (lt.trans_le rough))
    have eq : a+s*(i+1) = t*g := by
      rw [Nat.mul_comm g] at ht
      rw [Nat.mul_succ]
      omega
    have tp : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega,zero_mul,Nat.mul_succ] at eq
      omega
    have tr : t < r := by
      have := Nat.mul_le_mul_left s (show i+1 ≤ g by omega)
      exact Nat.lt_of_mul_lt_mul_right (by omega : t*g < r*g)
    refine ⟨i+1,by omega,mem_image.mpr ⟨t-1,mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_add_cancel tp,eq]
  have divs (u : ℕ) (lo : g < u) (hi : u ≤ g+1) :
      ∃ d, 2 ≤ d ∧ d ≤ 2 ∧ d ∣ u := ⟨2,le_rfl,le_rfl,by rwa [show u = g+1 by omega]⟩
  have form : 2*(g+1)+(r-1-1)*g = r*g+2 := by
    have := Nat.mul_le_mul_right g hr
    rw [Nat.sub_sub,Nat.sub_mul,Nat.two_mul]
    omega
  split
  · rename_i hit
    have up := local_bound (D := 2) (b := r-1) (g := g) (e := 1) (k := g+1)
      (by omega) le_rfl (by omega) rfl (by change 4 ≤ g+1; omega) divs
    rw [form,Nat.sub_add_cancel (by omega)] at up
    refine le_antisymm up (cover_lower (by omega) (n := r*g+1) ?_ small)
    intro a s hs he
    rw [Nat.add_sub_cancel] at he
    by_cases lt : s < r
    · have := Nat.mul_lt_mul_of_pos_right lt (show 0 < g by omega)
      by_cases early : a+s*g < r*g
      · exact short a s hs early
      have cop := Nat.coprime_of_lt_minFac hs.ne' (lt.trans_le rough)
      have nonzero : 0 < a := by omega
      obtain ⟨i,hi,t,ht⟩ := residue (by omega : 0 < g) (a-1) s cop
      rw [Nat.mul_comm g] at ht
      have := Nat.mul_lt_mul_of_pos_left hi hs
      have tp : 0 < t := by
        by_contra! zero
        rw [show t = 0 by omega,zero_mul] at ht
        omega
      have tr := Nat.lt_of_mul_lt_mul_right (by omega : t*g < r*g)
      refine ⟨i,by omega,mem_image.mpr ⟨t-1,mem_range.mpr (by omega),?_⟩⟩
      rw [Nat.sub_add_cancel tp]
      omega
    have sr : s = r := by
      by_contra! ne
      have := Nat.mul_lt_mul_of_pos_right (by omega : r < s) (by omega : 0 < g)
      omega
    subst s
    have dv : r ∣ g := hit.symm ▸ Nat.minFac_dvd g
    have ha : a = 0 := by omega
    refine ⟨g/r,by have := Nat.div_lt_self (by omega : 0 < g) (by omega : 1 < r); omega,
      mem_image.mpr ⟨0,mem_range.mpr (by omega),?_⟩⟩
    simp [ha,Nat.mul_div_cancel' dv]
  · rename_i miss
    refine le_antisymm ?_ (cover_lower (by omega) (n := r*g) ?_ small)
    · apply (least_length (by omega : 0 < g+1) r).2
      intro S cov
      by_contra! low
      let T := S.filter (· < r*g+1)
      have cover : Covers (g+1) (r*g+1) T := cov.restrict le_rfl
      obtain ⟨_,hT⟩ := rigid (D := 2) (b := r-1) (g := g) (e := 1) (k := g+1)
        (by omega) le_rfl (by omega) rfl (by change 4 < g+1; omega) divs
        (by omega : r*g+1+1 = _) cover (fun _ h => (mem_filter.mp h).2)
        ((card_filter_le _ _).trans (by omega))
      obtain ⟨i,_,hi⟩ := cover 0 r (by omega) (by simp)
      rw [hT] at hi
      obtain ⟨j,hj,h⟩ := mem_image.mp hi
      have hj' := mem_range.mp hj
      have dvd : r ∣ (j+1)*g := by
        rw [Nat.add_sub_cancel] at h
        rw [Nat.succ_mul,Nat.add_comm (j*g),h]
        simp
      have cop := Nat.coprime_of_lt_minFac (by omega : r ≠ 0) (by omega : r < g.minFac)
      have := Nat.le_of_dvd (Nat.succ_pos j) (cop.symm.dvd_of_dvd_mul_right dvd)
      omega
    · intro a s hs he
      exact short a s hs he

/-- One certificate for all colours below k. D can be smaller than sqrt k. -/
structure Run (p k D : ℕ) : Prop where
  prime : p.Prime
  odd : p % 2 = 1
  large : 5 ≤ k
  lt : p < k
  bound : 2 ≤ D
  factors : ∀ u, p < u → u ≤ k → u.minFac ≤ D
  size : charge D * (k-p) + (2*(k-p)-3) < k

def spacing (p k r : ℕ) :=
  Nat.findGreatest (fun u => u = p ∨ r ≤ u.minFac) k

def rowValue (p k r : ℕ) :=
  let g := spacing p k r
  if r < k.minFac then r*k
  else if r = k.minFac then r*(k-1)+1
  else if g+1 = k then r*g + (if r = g.minFac then 2 else 1)
  else if r = k-1 then (k-1)*p+2
  else 2*k+(r-2)*g

private lemma Run.small (h : Run p k D) : D ≤ k-2 := by
  have := Nat.le_mul_of_pos_right (charge D) (show 0 < k-p by have := h.lt; omega)
  have := h.size
  unfold charge at *
  omega

private lemma Run.divisors (h : Run p k D) (u : ℕ) (hu : p < u) (hk : u ≤ k) :
    ∃ d, 2 ≤ d ∧ d ≤ D ∧ d ∣ u :=
  ⟨_,(Nat.minFac_prime (by have := h.prime.two_le; omega : u ≠ 1)).two_le,
    h.factors u hu hk,Nat.minFac_dvd _⟩

private lemma interior {m : ℕ} (hk : 5 ≤ k) (hr : 3 ≤ r)
    (hd : 2 ≤ m) (hm : m ≤ r-1) (dist : g+2 ≤ k)
    (size : charge m * (k-g) ≤ k) (rough : r ≤ g.minFac)
    (divs : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ m ∧ d ∣ u) :
    w₂ k r = 2*k+(r-2)*g := by
  have step (s : ℕ) (hs : 0 < s) (fit : s*(k-1)+1 < 2*k+(r-1-1)*g) :
      s ≤ r-1 ∧ g.Coprime s := by
    have lt : s < r := by
      by_contra! big
      have h₁ := Nat.mul_le_mul_right (k-1) big
      have h₂ := Nat.mul_le_mul_left (r-2) dist
      have := Nat.le_mul_of_pos_left k (by omega : 0 < r)
      rw [Nat.mul_sub,mul_one] at h₁
      rw [Nat.mul_add,Nat.mul_two,Nat.sub_mul r 2 k,Nat.two_mul] at h₂
      rw [show r-1-1 = r-2 by omega] at fit
      omega
    exact ⟨by omega,Nat.coprime_of_lt_minFac hs.ne' (lt.trans_le rough)⟩
  have eq := local_exact (k := k) (b := r-1) (g := g) (e := k-g)
    (by omega) hd hm (by omega) (by omega) size divs step
  rwa [Nat.sub_add_cancel (by omega),Nat.sub_sub] at eq

theorem Run.evaluate (h : Run p k D) (hr : 2 ≤ r) (rk : r < k) :
    w₂ k r = rowValue p k r := by
  have hk := h.large
  have pk := h.lt
  have dk := h.small
  have fac := (Nat.minFac_prime (show k ≠ 1 by omega)).two_le
  unfold rowValue
  let g := spacing p k r
  change w₂ k r = if r < k.minFac then r*k else if r = k.minFac then r*(k-1)+1
    else if g+1 = k then r*g + (if r = g.minFac then 2 else 1)
    else if r = k-1 then (k-1)*p+2 else 2*k+(r-2)*g
  split
  · exact below_factor (by omega) hr (by omega)
  split
  · exact at_factor (by omega) (by omega)
  have spec : g = p ∨ r ≤ g.minFac :=
    Nat.findGreatest_spec (P := fun u => u = p ∨ r ≤ u.minFac) pk.le (Or.inl rfl)
  have pg : p ≤ g := Nat.le_findGreatest (P := fun u => u = p ∨ r ≤ u.minFac) pk.le (Or.inl rfl)
  have gk : g < k := by
    have le : g ≤ k := Nat.findGreatest_le _
    by_contra! big
    rw [show g = k by omega] at spec
    omega
  split
  · rename_i eq
    have rough : r ≤ g.minFac := by
      rcases spec with same | lt
      · rw [same,h.prime.minFac_eq]; omega
      exact lt
    have odd : ¬ 2 ∣ g := fun dv => by
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) dv
      omega
    rw [← eq]
    exact unit_drop (by omega) (by omega) rough (by omega)
  split
  · rename_i edge
    rw [edge]
    have dist : 2 ≤ k-p := by omega
    exact boundary h.bound dk (by omega : k = p+(k-p)) dist h.size h.prime h.odd h.divisors
  have cap : ∀ u, g < u → u ≤ k → ∃ d, 2 ≤ d ∧ d ≤ min D (r-1) ∧ d ∣ u := by
    intro u hu uk
    have lt : u.minFac < r := by
      by_contra! big
      have : u ≤ g := Nat.le_findGreatest (P := fun z => z = p ∨ r ≤ z.minFac) uk (Or.inr big)
      omega
    exact ⟨_,(Nat.minFac_prime (by have := h.prime.two_le; omega : u ≠ 1)).two_le,
      le_min (h.factors u (by omega) uk) (by omega),Nat.minFac_dvd _⟩
  have m : charge (min D (r-1)) ≤ charge D := by unfold charge; omega
  have size : charge (min D (r-1)) * (k-g) ≤ k :=
    (Nat.mul_le_mul m (show k-g ≤ k-p by omega)).trans (by have := h.size; omega)
  have bound : 2 ≤ min D (r-1) := by have := h.bound; omega
  rcases spec with same | rough
  · have prime : g.Prime := by rw [same]; exact h.prime
    have eq := prime_gap (k:=k) (g:=g) (b := r-1) (e := k-g) bound (min_le_right _ _) (by omega)
      (by omega) (by omega) size prime cap
    rwa [Nat.sub_add_cancel (by omega),Nat.sub_sub] at eq
  · exact interior hk (by omega) bound (min_le_right _ _) (by omega) size rough cap

end MixedVanDerWaerden
