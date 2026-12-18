module
public import ChapterOne.Simplex.Range
public import ChapterOne.Simplex.PackingTransfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Density
variable {d B N a q r x y u : ℕ}

/-- Multiples of powers responsible for ratios with numerator at least four. -/
def powers (d N : ℕ) : Finset ℕ :=
  (Icc 4 N).biUnion fun r => (Ioc 0 (N/r^d)).image (· * r^d)

lemma powers_card (d N : ℕ) : #(powers d N) ≤ ∑ r ∈ Icc 4 N, N/r^d := by
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro r _
  simpa using card_image_le (s := Ioc 0 (N/r^d)) (f := (· * r^d))

lemma in_powers (hd : 1 ≤ d) (hr : 4 ≤ r) (ha : 0 < a) (h : a*r^d ≤ N) :
    a*r^d ∈ powers d N := by
  have hrN : r ≤ N := (Nat.le_self_pow (by omega) _).trans
    ((Nat.le_mul_of_pos_left _ ha).trans h)
  exact mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hrN⟩,
    mem_image.mpr ⟨a,mem_Ioc.mpr ⟨ha,(Nat.le_div_iff_mul_le (by positivity)).mpr h⟩,rfl⟩⟩

def encode (u : ℕ) (p : ℕ × ℕ) := u*(2^p.1*3^p.2)

def smallSeeds (d N : ℕ) : Finset ℕ :=
  (Ioc 0 (N/cutoff d)).biUnion fun u => (range (2*d) ×ˢ range (2*d)).image (encode u)

lemma small_card (h : 2*d*(2*d) ≤ 2^(d/1000)) :
    #(smallSeeds d N) ≤ N/4^d := by
  have e : cutoff d = 4^d * 2^(d/1000) := by
    unfold cutoff
    rw [pow_add,pow_mul]
    rfl
  refine card_biUnion_le.trans (le_trans (sum_le_sum (g := fun _ => 2^(d/1000)) ?_) ?_)
  · intro u _
    apply card_image_le.trans
    simpa using h
  rw [sum_const,smul_eq_mul,Nat.card_Ioc,Nat.sub_zero,e,← Nat.div_div_eq_div_mul]
  exact Nat.div_mul_le_self _ _

def cross (N : ℕ) (C : ℕ → Finset (ℕ × ℕ)) :=
  (seeds 6 0 N).biUnion fun u => (C u).image (encode u)

def good (d N : ℕ) (C : ℕ → Finset (ℕ × ℕ)) : Set ℕ :=
  {w | w ≤ N ∧ w ∉ powers d N ∧ w ∉ smallSeeds d N ∧ w ∉ cross N C}

variable {C : ℕ → Finset (ℕ × ℕ)}

lemma good_count (hc : ∀ u, #(C u) ≤ F d B (N/u)) :
    N ≤ countA (good d N C) N + (∑ u ∈ seeds 6 0 N, F d B (N/u)) +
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
  have bound : #(cross N C) ≤ ∑ u ∈ seeds 6 0 N, F d B (N/u) :=
    card_biUnion_le.trans (sum_le_sum fun u _ => card_image_le.trans (hc u))
  have h := (card_le_card cover).trans (card_union_le _ _)
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact h.trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl bound)) le_rfl)) le_rfl)

lemma good_small (hd : 1 ≤ d) (hu : 0 < u)
    (hw : u*(2^x*3^y) ∈ good d N C) : x < 2*d ∧ y < 2*d ∧ N/u < cutoff d := by
  have hx : x < 2*d := by
    by_contra! he
    have e : u*(2^x*3^y) = u*(2^(x-2*d)*3^y)*4^d := by
      rw [show (4:ℕ)^d = 2^(2*d) by rw [pow_mul]; rfl]
      rw [show 2^x = 2^(x-2*d)*2^(2*d) by rw [← pow_add,Nat.sub_add_cancel he]]
      ac_rfl
    exact hw.2.1 (e.symm ▸ in_powers hd (le_refl 4) (by positivity) (e ▸ hw.1))
  have hy : y < 2*d := by
    by_contra! he
    have e : u*(2^x*3^y) = u*(2^x*3^(y-2*d))*9^d := by
      rw [show (9:ℕ)^d = 3^(2*d) by rw [pow_mul]; rfl]
      rw [show 3^y = 3^(y-2*d)*3^(2*d) by rw [← pow_add,Nat.sub_add_cancel he]]
      ac_rfl
    exact hw.2.1 (e.symm ▸ in_powers hd (by decide : 4 ≤ 9) (by positivity) (e ▸ hw.1))
  refine ⟨hx,hy,?_⟩
  by_contra! he
  have h := (Nat.le_div_iff_mul_le hu).mp he
  rw [mul_comm] at h
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  exact hw.2.2.1 (mem_biUnion.mpr ⟨u,mem_Ioc.mpr ⟨hu,(Nat.le_div_iff_mul_le hc).mpr h⟩,
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_range.mpr hx,mem_range.mpr hy⟩,rfl⟩⟩)

lemma good_misses (hd : 2 ≤ d)
    (hc : ∀ u, N/u < cutoff d → Truncated d (N/u) (C u))
    (ha : 0 < a) (hq : 0 < q) (hr : q < r) :
    ∃ t ≤ d, a * (q^(d-t) * r^t) ∉ good d N C := by
  by_contra! h
  have top := h d (le_refl d)
  simp only [Nat.sub_self,pow_zero,one_mul] at top
  have pos : 0 < r := by omega
  have small : r < 4 := lt_of_not_ge fun he =>
    top.2.1 (in_powers (by omega) he ha top.1)
  obtain ⟨u,x,y,hu,h6,rfl⟩ := seed_decomp ha
  have hN : u ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans top.1)
  have hs : u ∈ seeds 6 0 N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu,hN⟩,h6⟩
  have absent {i j} (hm : (i,j) ∈ C u) : u*(2^i*3^j) ∉ good d N C :=
    fun hh => hh.2.2.2 (mem_biUnion.mpr ⟨u,hs,mem_image.mpr ⟨_,hm,rfl⟩⟩)
  have hd' : 1 ≤ d := by omega
  rcases (show (r=2 ∧ q=1) ∨ r=3 by omega) with ⟨rfl,rfl⟩|rfl
  · have he : u*(2^(d+x)*3^y) ∈ good d N C := by
      rw [pow_add,show u*(2^d*2^x*3^y) = u*(2^x*3^y)*2^d by ac_rfl]
      exact top
    obtain ⟨hx,_,ht⟩ := good_small hd' hu he
    obtain ⟨t,td,hm⟩ := (hc _ ht).1 x y
      ((Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; exact he.1)) (by omega)
    apply absent hm
    rw [pow_add,show u*(2^x*2^t*3^y) = u*(2^x*3^y)*2^t by ac_rfl]
    simpa using h t td
  have he : u*(2^x*3^(d+y)) ∈ good d N C := by
    rw [pow_add,show u*(2^x*(3^d*3^y)) = u*(2^x*3^y)*3^d by ac_rfl]
    exact top
  have ht := (good_small hd' hu he).2.2
  have le : 2^x*3^(d+y) ≤ N/u := (Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; exact he.1)
  rcases (show q=1 ∨ q=2 by omega) with rfl|rfl
  · obtain ⟨t,td,hm⟩ := (hc _ ht).2.1 x y le
    apply absent hm
    rw [pow_add,show u*(2^x*(3^y*3^t)) = u*(2^x*3^y)*3^t by ac_rfl]
    simpa using h t td
  · obtain ⟨t,td,hm⟩ := (hc _ ht).2.2 x y le
    apply absent hm
    rw [pow_add,pow_add,show u*(2^x*2^(d-t)*(3^y*3^t)) =
      u*(2^x*3^y)*(2^(d-t)*3^t) by ac_rfl]
    exact h t td

end MasterThesis.Simplex
