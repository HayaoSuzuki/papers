module
public import MixedVanDerWaerden.Lines

/-! Common neighbours of three vertices of a binary cube. -/

@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset

variable {d : ℕ}
local notation "Word" => (Fin d → Bool)

def bitDistance (x y : Word) := #(univ.filter fun i => x i ≠ y i)

private def midWord (p q t : Word) (i : Fin d) :=
  if p i = q i then p i else t i

private lemma mid_dist (p q t : Word) :
    let u := midWord p q t
    bitDistance p u + bitDistance q u = bitDistance p q ∧
    bitDistance p u + bitDistance t u = bitDistance p t ∧
    bitDistance q u + bitDistance t u = bitDistance q t := by
  dsimp only
  simp only [bitDistance,card_filter,← sum_add_distrib]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩ <;>
    intro i _ <;> cases hp : p i <;> cases hq : q i <;> cases ht : t i <;>
    simp [midWord,hp,hq,ht]

private def commonN (p q : Word) := univ.filter fun u =>
  p ≠ q ∧ bitDistance p u = 1 ∧ bitDistance q u = 1

private lemma one_bit {p u : Word} (h : bitDistance p u = 1) :
    ∃ i, ∀ j, p j ≠ u j ↔ j = i := by
  obtain ⟨i,eq⟩ := card_eq_one.mp h
  exact ⟨i,fun j => by simpa using Finset.ext_iff.mp eq j⟩

private lemma two_bits {p q u : Word} (h : u ∈ commonN p q) :
    bitDistance p q = 2 := by
  obtain ⟨ne,hp,hq⟩ := (mem_filter.mp h).2
  obtain ⟨i,hi⟩ := one_bit hp
  obtain ⟨j,hj⟩ := one_bit hq
  have bit (t) : p t ≠ q t ↔ (t = i ∧ t ≠ j) ∨ (t = j ∧ t ≠ i) := by
    have a := hi t
    have b := hj t
    cases e : p t <;> cases f : q t <;> cases g : u t <;> simp [e,f,g] at a b ⊢ <;> grind
  have ij : i ≠ j := by
    intro e
    exact ne (funext fun l => not_ne_iff.mp (by simp [bit,e]))
  exact card_eq_two.mpr ⟨i,j,ij,by ext l; simp [bit]; grind⟩

private lemma pair_bound (p q : Word) : #(commonN p q) ≤ 2 := by
  by_cases eq : p = q
  · simp [commonN,eq]
  obtain ⟨l,hl⟩ := Function.ne_iff.mp eq
  have inj : Set.InjOn (fun u : Word => u l) ↑(commonN p q) := by
    intro u hu v hv e
    have fix (z : Word) (hz : z ∈ commonN p q) (i) (il : i ≠ l) :
        z i = if p l ≠ z l then p i else q i := by
      obtain ⟨_,hp,hq⟩ := (mem_filter.mp hz).2
      split
      next ne =>
        obtain ⟨j,hj⟩ := one_bit hp
        have := (hj l).mp ne
        exact (not_ne_iff.mp fun h => il (((hj i).mp h).trans this.symm)).symm
      next same =>
        obtain ⟨j,hj⟩ := one_bit hq
        have := (hj l).mp (show q l ≠ z l from fun h => hl ((not_ne_iff.mp same).trans h.symm))
        exact (not_ne_iff.mp fun h => il (((hj i).mp h).trans this.symm)).symm
    change u l = v l at e
    funext i
    by_cases il : i = l
    · rwa [il]
    · rw [fix u hu i il,fix v hv i il,e]
  exact (card_image_of_injOn inj).symm.le.trans (card_le_univ _)

/-- Vertices adjacent to two distinct members of H. -/
def sharedNeighbours (H : Finset (Fin d → Bool)) :=
  univ.filter fun u => ∃ p ∈ H, ∃ q ∈ H,
    p ≠ q ∧ bitDistance p u = 1 ∧ bitDistance q u = 1

private lemma shared_sub (p q t : Word) :
    sharedNeighbours {p,q,t} ⊆ commonN p q ∪ commonN p t ∪ commonN q t := by
  intro u hu
  simp only [sharedNeighbours,mem_filter,mem_univ,true_and,mem_insert,mem_singleton] at hu
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := hu
  simp only [mem_union,commonN,mem_filter,mem_univ,true_and]
  grind

theorem three_shared_bound (p q t : Word) : #(sharedNeighbours {p,q,t}) ≤ 4 := by
  have le := card_le_card (shared_sub p q t)
  have a := pair_bound p q
  have b := pair_bound p t
  have c := pair_bound q t
  have ab := card_union_add_card_inter (commonN p q) (commonN p t)
  have abc := card_union_add_card_inter (commonN p q ∪ commonN p t) (commonN q t)
  by_cases all : 0 < #(commonN p q) ∧ 0 < #(commonN p t) ∧ 0 < #(commonN q t)
  case neg => omega
  obtain ⟨u,hu⟩ := card_pos.mp all.1
  obtain ⟨v,hv⟩ := card_pos.mp all.2.1
  obtain ⟨w,hw⟩ := card_pos.mp all.2.2
  have xy := two_bits hu
  have xz := two_bits hv
  have yz := two_bits hw
  let m := midWord p q t
  obtain ⟨e,f,g⟩ := mid_dist p q t
  have pm : bitDistance p m = 1 := by unfold m; omega
  have qm : bitDistance q m = 1 := by unfold m; omega
  have tm : bitDistance t m = 1 := by unfold m; omega
  have x : m ∈ commonN p q := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1,pm,qm⟩
  have y : m ∈ commonN p t := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1,pm,tm⟩
  have z : m ∈ commonN q t := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1,qm,tm⟩
  have := card_pos.mpr ⟨m,mem_inter.mpr ⟨x,y⟩⟩
  have := card_pos.mpr ⟨m,mem_inter.mpr ⟨mem_union_left (commonN p t) x,z⟩⟩
  omega

theorem antipodal_shared_bound (hd : 5 ≤ d) (p t : Word) :
    #(sharedNeighbours {p,flipSigns p,t}) ≤ 2 := by
  have add (x) : bitDistance p x + bitDistance (flipSigns p) x = d := by
    rw [bitDistance,bitDistance,card_filter,card_filter,← sum_add_distrib]
    have one (i : Fin d) (_ : i ∈ univ) :
        (if p i ≠ x i then 1 else 0) + (if flipSigns p i ≠ x i then 1 else 0) = 1 := by
      cases e : p i <;> cases f : x i <;> simp [flipSigns,e]
    simpa using sum_congr rfl one
  have le := card_le_card (shared_sub p (flipSigns p) t)
  have empty : commonN p (flipSigns p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨_,a,b⟩ := (mem_filter.mp hu).2
    have := add u
    omega
  rw [empty,empty_union] at le
  have a := pair_bound p t
  have b := pair_bound (flipSigns p) t
  have := card_union_le (commonN p t) (commonN (flipSigns p) t)
  by_contra! large
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #(commonN p t) by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(commonN (flipSigns p) t) by omega)
  have := two_bits hu
  have := two_bits hv
  have := add t
  omega

end MixedVanDerWaerden
