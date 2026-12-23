module
public import ChapterOne.Third.Recurrence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the five-direction cover, deleting only powers with
base at least five and grids beyond the cutoff. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

open Density Propagation
variable {N q x y u : ℕ}

def powers (d N : ℕ) : Finset ℕ :=
  (Icc 5 N).biUnion fun r => (Ioc 0 (N/r^d)).image (· * r^d)

lemma powers_card (d N : ℕ) : #(powers d N) ≤ ∑ r ∈ Icc 5 N, N/r^d := by
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro r _
  simpa using card_image_le (s := Ioc 0 (N/r^d)) (f := (· * r^d))

lemma in_powers (hd : 1 ≤ d) (hr : 5 ≤ r) (ha : 0 < a) (h : a*r^d ≤ N) :
    a*r^d ∈ powers d N := by
  have hrN : r ≤ N := (Nat.le_self_pow (by omega) _).trans
    ((Nat.le_mul_of_pos_left _ ha).trans h)
  exact mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hrN⟩,
    mem_image.mpr ⟨a,mem_Ioc.mpr ⟨ha,(Nat.le_div_iff_mul_le (by positivity)).mpr h⟩,rfl⟩⟩

def smallSeeds (d N : ℕ) : Finset ℕ :=
  (Ioc 0 (N/cutoff d)).biUnion fun u => (range (3*d) ×ˢ range (2*d)).image (encode u)

lemma small_card (d N : ℕ) :
    #(smallSeeds d N) ≤ N/cutoff d * (3*d*(2*d)) := by
  refine card_biUnion_le.trans (le_trans (sum_le_sum (g := fun _ => 3*d*(2*d)) ?_) ?_)
  · intro u _
    apply card_image_le.trans
    simp
  simp

def good (d N : ℕ) (C : ℕ → Finset (ℕ × ℕ)) : Set ℕ :=
  {w | w ≤ N ∧ w ∉ powers d N ∧ w ∉ smallSeeds d N ∧ w ∉ cross N C}

variable {C : ℕ → Finset (ℕ × ℕ)}

lemma good_count (hc : ∀ u, #(C u) ≤ G d (N/u)) :
    N ≤ countA (good d N C) N + (∑ u ∈ seeds 6 0 N, G d (N/u)) +
      #(smallSeeds d N) + #(powers d N) := by
  classical
  have cover : Ioc 0 N ⊆ (((Ioc 0 N).filter (· ∈ good d N C) ∪ cross N C)
      ∪ smallSeeds d N) ∪ powers d N := by
    intro w hw
    rw [mem_union,mem_union,mem_union]
    by_cases hp : w ∈ powers d N
    · exact .inr hp
    by_cases hs : w ∈ smallSeeds d N
    · exact .inl (.inr hs)
    by_cases hc' : w ∈ cross N C
    · exact .inl (.inl (.inr hc'))
    exact .inl (.inl (.inl (mem_filter.mpr ⟨hw,(mem_Ioc.mp hw).2,hp,hs,hc'⟩)))
  have bound : #(cross N C) ≤ ∑ u ∈ seeds 6 0 N, G d (N/u) :=
    card_biUnion_le.trans (sum_le_sum fun u _ => card_image_le.trans (hc u))
  have h := (card_le_card cover).trans (card_union_le _ _)
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact h.trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl bound)) le_rfl)) le_rfl)

lemma good_small (hd : 1 ≤ d) (hu : 0 < u)
    (hw : u*(2^x*3^y) ∈ good d N C) : x < 3*d ∧ y < 2*d ∧ N/u < cutoff d := by
  have hx : x < 3*d := by
    by_contra! he
    have e : u*(2^x*3^y) = u*(2^(x-3*d)*3^y)*8^d := by
      rw [show (8:ℕ)^d = 2^(3*d) by rw [pow_mul]; rfl]
      rw [show 2^x = 2^(x-3*d)*2^(3*d) by rw [← pow_add,Nat.sub_add_cancel he]]
      ac_rfl
    exact hw.2.1 (e.symm ▸ in_powers hd (by decide : 5 ≤ 8) (by positivity) (e ▸ hw.1))
  have hy : y < 2*d := by
    by_contra! he
    have e : u*(2^x*3^y) = u*(2^x*3^(y-2*d))*9^d := by
      rw [show (9:ℕ)^d = 3^(2*d) by rw [pow_mul]; rfl]
      rw [show 3^y = 3^(y-2*d)*3^(2*d) by rw [← pow_add,Nat.sub_add_cancel he]]
      ac_rfl
    exact hw.2.1 (e.symm ▸ in_powers hd (by decide : 5 ≤ 9) (by positivity) (e ▸ hw.1))
  refine ⟨hx,hy,?_⟩
  by_contra! he
  have h := (Nat.le_div_iff_mul_le hu).mp he
  rw [mul_comm] at h
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  exact hw.2.2.1 (mem_biUnion.mpr ⟨u,mem_Ioc.mpr ⟨hu,(Nat.le_div_iff_mul_le hc).mpr h⟩,
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_range.mpr hx,mem_range.mpr hy⟩,rfl⟩⟩)

lemma good_misses (hd : 2 ≤ d)
    (hc : ∀ u, N/u < cutoff d → Five d (N/u) (C u))
    (ha : 0 < a) (hq : 0 < q) (hr : q < r) :
    ∃ t ≤ d, a * (q^(d-t) * r^t) ∉ good d N C := by
  by_contra! h
  have top := h d (le_refl d)
  simp only [Nat.sub_self,pow_zero,one_mul] at top
  have pos : 0 < r := by omega
  have small : r < 5 := lt_of_not_ge fun he =>
    top.2.1 (in_powers (by omega) he ha top.1)
  obtain ⟨u,x,y,hu,h6,rfl⟩ := seed_decomp ha
  have hN : u ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans top.1)
  have hs : u ∈ seeds 6 0 N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu,hN⟩,h6⟩
  have absent {i j} (hm : (i,j) ∈ C u) : u*(2^i*3^j) ∉ good d N C :=
    fun hh => hh.2.2.2 (mem_biUnion.mpr ⟨u,hs,mem_image.mpr ⟨_,hm,rfl⟩⟩)
  have hd' : 1 ≤ d := by omega

  have horizontal {i j} (fit : 2^(d+i)*3^j ≤ N/u) (lt : N/u < cutoff d) :
      ∃ t ≤ d, u*(2^(i+t)*3^j) ∉ good d N C := by
    obtain ⟨t,td,hm⟩ := (hc _ lt).1.1 _ _ fit
    exact ⟨t,td,absent hm⟩
  rcases (show (r=2 ∧ q=1) ∨ r=4 ∨ r=3 by omega) with ⟨rfl,rfl⟩|rfl|rfl
  · have he : u*(2^(d+x)*3^y) ∈ good d N C := by
      rw [pow_add,show u*(2^d*2^x*3^y) = u*(2^x*3^y)*2^d by ac_rfl]
      exact top
    obtain ⟨t,td,hm⟩ := horizontal (i := x) (j := y)
      ((Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; exact he.1)) (good_small hd' hu he).2.2
    apply hm
    rw [pow_add,show u*(2^x*2^t*3^y) = u*(2^x*3^y)*2^t by ac_rfl]
    simpa using h t td
  · have he : u*(2^(2*d+x)*3^y) ∈ good d N C := by
      rw [pow_add,pow_mul,show u*((2^2)^d*2^x*3^y) = u*(2^x*3^y)*(2^2)^d by ac_rfl]
      exact top
    have ht := (good_small hd' hu he).2.2
    have fit : 2^(2*d+x)*3^y ≤ N/u :=
      (Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; exact he.1)
    have test := (hc _ ht).2.2 x y fit
    rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl
    · obtain ⟨t,td,hm⟩ := test.1
      apply absent hm
      rw [pow_add,pow_mul,show u*(2^x*(2^2)^t*3^y) = u*(2^x*3^y)*4^t by ring]
      simpa using h t td
    · obtain ⟨t,td,hm⟩ := horizontal (i := x+d) (j := y)
        (by rwa [show d+(x+d)=2*d+x by omega]) ht
      apply hm
      have e : 2^(x+d+t) = 2^x*(2^(d-t)*4^t) := by
        rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add,← pow_add]
        congr 1
        omega
      rw [e,show u*(2^x*(2^(d-t)*4^t)*3^y) = u*(2^x*3^y)*(2^(d-t)*4^t) by ac_rfl]
      exact h t td
    · obtain ⟨t,td,hm⟩ := test.2
      apply absent hm
      rw [pow_add,pow_mul,pow_add,show u*(2^x*(2^2)^(d-t)*(3^y*3^t)) =
        u*(2^x*3^y)*(3^t*4^(d-t)) by ring]
      simpa only [show d-(d-t) = t by omega] using h (d-t) (by omega)
  have he : u*(2^x*3^(d+y)) ∈ good d N C := by
    rw [pow_add,show u*(2^x*(3^d*3^y)) = u*(2^x*3^y)*3^d by ac_rfl]
    exact top
  have ht := (good_small hd' hu he).2.2
  have le : 2^x*3^(d+y) ≤ N/u := (Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; exact he.1)
  rcases (show q=1 ∨ q=2 by omega) with rfl|rfl
  · obtain ⟨t,td,hm⟩ := (hc _ ht).1.2 x y le
    apply absent hm
    rw [pow_add,show u*(2^x*(3^y*3^t)) = u*(2^x*3^y)*3^t by ac_rfl]
    simpa using h t td
  · obtain ⟨t,td,hm⟩ := (hc _ ht).2.1 x y le
    apply absent hm
    rw [pow_add,pow_add,show u*(2^x*2^(d-t)*(3^y*3^t)) =
      u*(2^x*3^y)*(2^(d-t)*3^t) by ac_rfl]
    exact h t td

theorem finite (hd : 1000000 ≤ d) (N : ℕ) :
    ∃ A : Set ℕ, GPFree A (d+1) ∧
      N ≤ countA A N + total 6 (G d) N + N/cutoff d * (3*d*(2*d)) +
        ∑ r ∈ Icc 5 N, N/r^d := by
  have hh (u : ℕ) : ∃ C, #C ≤ G d (N/u) ∧ (N/u < cutoff d → Five d (N/u) C) := by
    by_cases h : N/u < cutoff d
    · obtain ⟨C,hc,ht⟩ := attain hd h
      exact ⟨C,hc,fun _ => ht⟩
    exact ⟨∅,by simp,fun hx => (h hx).elim⟩
  choose C hc ht using hh
  exact ⟨good d N C,free_of_ratio (by omega) (fun _ _ _ => good_misses (by omega) ht),
    (good_count hc).trans (Nat.add_le_add (Nat.add_le_add le_rfl (small_card d N)) (powers_card d N))⟩

end MasterThesis.Simplex.Third
