module
public import MixedVanDerWaerden.Local

/-! A full row of the mixed-number table when k-2 is a prime at least 11.
The first two cases recover Parts I and II(ii) of Landman, Robertson and Culver. -/
@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset
variable {k n r p : ℕ}

private lemma multiples (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hn : n < r*k) (fit : n ≤ k.minFac*(k-1)) : n < w₂ k r := by
  let C := (range (r-1)).image (fun j => k*(j+1)-1)
  have cover : Covers k n C := by
    intro a s hs he
    have lt : s < k.minFac := Nat.lt_of_mul_lt_mul_right
      (by omega : s*(k-1) < k.minFac*(k-1))
    obtain ⟨i,hi,t,eq⟩ := residue (by omega : 0 < k) a s (Nat.coprime_of_lt_minFac hs.ne' lt)
    have lo : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega,Nat.mul_zero] at eq
      omega
    have up : t < r := by
      have := Nat.mul_le_mul_left s (show i ≤ k-1 by omega)
      rw [Nat.mul_comm r] at hn
      exact Nat.lt_of_mul_lt_mul_left (by omega : k*t < k*r)
    refine ⟨i,hi,mem_image.mpr ⟨t-1,mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_add_cancel lo]
    omega
  by_contra! h
  have forced := (least_length (by omega : 0 < k) r).1 _ (cover.restrict h)
  have size : #C ≤ r-1 := card_image_le.trans (card_range _).le
  have := forced.trans ((card_filter_le _ _).trans size)
  omega

theorem below_factor (hk : 3 ≤ k) (hr : 2 ≤ r) (lt : r < k.minFac) :
    w₂ k r = r*k := by
  refine le_antisymm ?_ ?_
  · apply (least_length (by omega : 0 < k) r).2
    intro C cov
    exact (cov.blocks (a := 0) (r := r) (by omega) (by simp)).trans (card_filter_le _ _)
  have := Nat.minFac_le (show 0 < k by omega)
  have h := Nat.mul_le_mul_right (k-1) (show r+1 ≤ k.minFac by omega)
  rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_one] at h
  have := Nat.le_mul_of_pos_left k (by omega : 0 < r)
  have := multiples (n := r*k-1) hk hr (by omega) (by omega)
  omega

theorem at_factor (hk : 3 ≤ k) (eq : r = k.minFac) : w₂ k r = r*(k-1)+1 := by
  have div : r ∣ k := eq.symm ▸ Nat.minFac_dvd k
  have hr : 2 ≤ r := eq.symm ▸ (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have hprod : r*(k-1)+r = r*k := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  refine le_antisymm ?_ (multiples hk hr (by omega) (by rw [eq]))
  apply (least_length (by omega : 0 < k) r).2
  intro C cov
  obtain ⟨i,hi,hit⟩ := cov 0 r (by omega) (by omega)
  rw [Nat.zero_add] at hit
  let x := r*i
  let a := x/k
  have rem : r ∣ x%k := (Nat.dvd_mod_iff div).mpr (dvd_mul_right r i)
  have gap : x%k+r ≤ k := by
    have dv := Nat.dvd_sub div rem
    have h := Nat.le_of_dvd (by have := Nat.mod_lt x (by omega : 0 < k); omega) dv
    omega
  have q : x%k+a*k = x := by rw [Nat.mul_comm a]; exact Nat.mod_add_div x k
  have lt : a < r := by
    have h : x < r*k := Nat.mul_lt_mul_of_pos_left hi (by omega)
    exact Nat.lt_of_mul_lt_mul_right (by omega : a*k < r*k)
  have hit_le : x ≤ r*(k-1) := Nat.mul_le_mul_left r (by omega : i ≤ k-1)
  have beforeX := cov.jump (by omega : 0 < k) (a := 0) (r := a) (by omega)
  rw [Nat.zero_add] at beforeX
  have := before_mono C (by omega : a*k ≤ x)
  have := before_hit (show x ∈ C from hit)
  have rest : x+1+(r-(a+1))*k ≤ r*(k-1)+1 := by
    have := Nat.mul_le_mul_right k (show a+1 ≤ r by omega)
    rw [Nat.succ_mul] at this
    rw [Nat.sub_mul,Nat.succ_mul]
    omega
  have afterX := cov.jump (by omega : 0 < k) rest
  have := before_le C (x+1+(r-(a+1))*k)
  omega

private lemma composite_data (hp : p.Prime) (hl : 11 ≤ p) (h : ¬ (p+2).Prime) :
    2 ≤ (p+2).minFac ∧ charge (p+2).minFac * 2 + 1 < p+2 ∧
    (∀ u, p < u → u ≤ p+2 → ∃ d, 2 ≤ d ∧ d ≤ (p+2).minFac ∧ d ∣ u) := by
  have lo := (Nat.minFac_prime (show p+2 ≠ 1 by omega)).two_le
  refine ⟨lo,?_,?_⟩
  · have hsq := Nat.minFac_sq_le_self (show 0 < p+2 by omega) h
    rw [pow_two] at hsq
    unfold charge
    by_cases hh : 4 ≤ (p+2).minFac
    · have := Nat.mul_le_mul_right (p+2).minFac hh
      omega
    omega
  intro u hu ht
  rcases (show u = p+1 ∨ u = p+2 by omega) with rfl|rfl
  · exact ⟨2,le_rfl,lo,by have := hp.eq_two_or_odd; omega⟩
  · exact ⟨_,lo,le_rfl,Nat.minFac_dvd _⟩

theorem prime_plus_two (hp : p.Prime) (hl : 11 ≤ p) (hr : 2 ≤ r) (hu : r ≤ p+1) :
    w₂ (p+2) r =
      if r < (p+2).minFac then r*(p+2)
      else if r = (p+2).minFac then r*(p+1)+1
      else if r ≤ p then r*p+4
      else (p+1)*p+2 := by
  split
  · exact below_factor (by omega) hr (by omega)
  split
  · exact at_factor (by omega) (by omega)
  have np : ¬ (p+2).Prime := fun h => by have := h.minFac_eq; omega
  obtain ⟨lo,size,div⟩ := composite_data hp hl np
  split
  · have h := prime_gap (k := p+2) (b := r-1) lo (by omega) (by omega) rfl
      (by decide : 2 ≤ 2) (by omega) hp div
    rw [Nat.sub_add_cancel (by omega),Nat.sub_sub,Nat.sub_mul,Nat.two_mul] at h
    have := Nat.mul_le_mul_right p hr
    omega
  rw [show r = p+1 by omega]
  exact boundary (k := p+2) (e := 2) lo (by unfold charge at size; omega)
    rfl le_rfl size hp (by have := hp.eq_two_or_odd; omega) div

theorem prime_pair_test (hp : p.Prime) (hl : 11 ≤ p) :
    w₂ (p+2) (p+1) = if (p+2).Prime then (p+1)*(p+2) else (p+1)*p+2 := by
  rw [prime_plus_two hp hl (by omega) le_rfl]
  by_cases h : (p+2).Prime
  · rw [ite_eq_left h,h.minFac_eq,ite_eq_left (by omega)]
  have := Nat.minFac_sq_le_self (by omega : 0 < p+2) h
  rw [pow_two] at this
  have := Nat.mul_le_mul_right (p+2).minFac (Nat.minFac_prime (show p+2 ≠ 1 by omega)).two_le
  rw [ite_eq_right h,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem fifteen :
    w₂ 15 2 = 30 ∧ w₂ 15 3 = 43 ∧
    (∀ i, 4 ≤ i → i ≤ 13 → w₂ 15 i = i*13+4) ∧ w₂ 15 14 = 184 := by
  have h := fun (i : ℕ) => prime_plus_two (p := 13) (r := i) (by decide) (by decide)
  have mf : (13+2 : ℕ).minFac = 3 := by
    have := (Nat.minFac_prime (show (13+2 : ℕ) ≠ 1 by decide)).two_le
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (by decide : 3 ∣ (13+2 : ℕ))
    have dv := Nat.minFac_dvd (13+2)
    have ne : (13+2 : ℕ).minFac ≠ 2 := by
      intro heq
      rw [heq] at dv
      exact (by decide : ¬ 2 ∣ (13+2 : ℕ)) dv
    omega
  simp only [mf] at h
  refine ⟨h 2 (by decide) (by decide),h 3 (by decide) (by decide),?_,
    h 14 (by decide) (by decide)⟩
  intro i lo hi
  have eq := h i (by omega) (by omega)
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hi] at eq
  exact eq

end MixedVanDerWaerden
