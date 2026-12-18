module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset

/-- A vertex cover of the k-term arithmetic progressions in [0,n).
Points outside the interval are harmless, allowing restriction of covers. -/
def Covers (k n : ℕ) (C : Finset ℕ) : Prop :=
  ∀ a s : ℕ, 0 < s → a + s*(k-1) < n → ∃ i < k, a + s*i ∈ C

variable {k n r a b x : ℕ} {C : Finset ℕ}

lemma Covers.restrict (h : Covers k n C) {m : ℕ} (hm : m ≤ n) :
    Covers k m (C.filter (· < m)) := by
  intro a s hs he
  obtain ⟨i,hi,hc⟩ := h a s hs (he.trans_le hm)
  exact ⟨i,hi,mem_filter.mpr ⟨hc,lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left s (by omega : i ≤ k-1)) a) he⟩⟩

-- Disjoint blocks of length k, starting at a.
lemma Covers.blocks (h : Covers k n C) (hk : 0 < k) (hu : a + r*k ≤ n) :
    r ≤ #(C.filter (fun x => a ≤ x ∧ x < a + r*k)) := by
  have pick (j : Fin r) : ∃ x ∈ C, a + j.val*k ≤ x ∧ x < a + (j.val+1)*k := by
    have hj := Nat.mul_le_mul_right k j.isLt
    rw [Nat.succ_mul] at hj
    obtain ⟨i,hi,hc⟩ := h (a + j.val*k) 1 (by decide) (by rw [one_mul]; omega)
    refine ⟨_,hc,by omega,?_⟩
    rw [one_mul, Nat.succ_mul]
    omega
  choose f hf hl hh using pick
  have mono : StrictMono f := by
    intro i j hlt
    exact (hh i).trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right k hlt) a).trans (hl j))
  let g : Fin r → ↥(C.filter (fun x => a ≤ x ∧ x < a + r*k)) :=
    fun j => ⟨f j, mem_filter.mpr ⟨hf j, (Nat.le_add_right _ _).trans (hl j),
      (hh j).trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right k j.isLt) a)⟩⟩
  have hg : Function.Injective g := fun _ _ e => mono.injective (congrArg Subtype.val e)
  simpa using Fintype.card_le_of_injective g hg

def before (C : Finset ℕ) (a : ℕ) := #(C.filter (· < a))

lemma before_le (C : Finset ℕ) (a : ℕ) : before C a ≤ #C := card_filter_le _ _

lemma before_mono (C : Finset ℕ) (h : a ≤ b) : before C a ≤ before C b :=
  card_le_card (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le h⟩)

lemma before_hit (hx : x ∈ C) : before C x < before C (x+1) := by
  apply card_lt_card
  refine ⟨fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,by have := (mem_filter.mp hi).2; omega⟩,?_⟩
  exact fun sub => (lt_irrefl x) (mem_filter.mp (sub (mem_filter.mpr ⟨hx,by omega⟩))).2

lemma before_add (C : Finset ℕ) (hab : a ≤ b) :
    before C a + #(C.filter (fun z => a ≤ z ∧ z < b)) = before C b := by
  have h := card_filter_add_card_filter_not (s := C.filter (· < b)) (· < a)
  rw [filter_filter, filter_filter] at h
  simpa only [before, show (fun z => z < b ∧ z < a) = (· < a) from
      funext fun z => propext (by omega),
    show (fun z => z < b ∧ ¬z < a) = (fun z => a ≤ z ∧ z < b) from
      funext fun z => propext (by omega)] using h

lemma Covers.jump (h : Covers k n C) (hk : 0 < k) (hu : a + r*k ≤ n) :
    before C a + r ≤ before C (a+r*k) :=
  (Nat.add_le_add_left (h.blocks hk hu) _).trans_eq (before_add C (Nat.le_add_right _ _))

-- For a step coprime to k the k terms visit all residues modulo k.
lemma residue (hk : 0 < k) (a s : ℕ) (hs : k.Coprime s) :
    ∃ i < k, k ∣ a + s*i + 1 := by
  let f := fun i => (a + s*i + 1) % k
  have inj : Set.InjOn f ↑(range k) := by
    intro i hi j hj e
    have he : a + s*i + 1 ≡ a + s*j + 1 [MOD k] := e
    have hm := Nat.ModEq.add_left_cancel' a
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) he)
    exact (Nat.ModEq.cancel_left_of_coprime hs hm).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have onto := surjOn_of_injOn_of_card_le (t := range k) f
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hk)) inj le_rfl
  obtain ⟨i,hi,e⟩ := onto (mem_range.mpr hk)
  exact ⟨i,mem_range.mp hi,Nat.dvd_iff_mod_eq_zero.mpr e⟩

def Forces (k r n : ℕ) := ∀ C, Covers k n C → r ≤ #C

lemma exists_forcing (hk : 0 < k) (r : ℕ) : ∃ n, Forces k r n := by
  refine ⟨r*k, fun C h => ?_⟩
  exact (h.blocks (a := 0) (r := r) hk (by simp)).trans (card_filter_le _ _)

/-- The interval length forcing r cover points, with r-1 singleton colours. -/
def w₂ (k r : ℕ) : ℕ := by
  classical
  exact if hk : 0 < k then Nat.find (exists_forcing hk r) else 0

theorem least_length (hk : 0 < k) (r : ℕ) :
    IsLeast {n | Forces k r n} (w₂ k r) := by
  classical
  rw [w₂, dite_eq_left hk]
  exact ⟨Nat.find_spec (exists_forcing hk r), fun _ h => Nat.find_min' _ h⟩

/-- 'none' is the colour avoiding length k. Each other colour occurs at most once
inside [0,n). Values outside [0,n) are ignored. -/
def Valid (k b n : ℕ) (f : ℕ → Option (Fin b)) : Prop :=
  (∀ x < n, ∀ y < n, ∀ c, f x = some c → f y = some c → x = y) ∧
  (∀ a s : ℕ, 0 < s → a + s*(k-1) < n → ∃ i < k, ∃ c, f (a+s*i) = some c)

theorem colouring_iff : (∃ f, Valid k b n f) ↔ ∃ C, Covers k n C ∧ #C ≤ b := by
  classical
  constructor
  · rintro ⟨f, unique, hit⟩
    let C := (range n).filter (fun x => ∃ c, f x = some c)
    refine ⟨C, ?_, ?_⟩
    · intro a s hs he
      obtain ⟨i,hi,hc⟩ := hit a s hs he
      have := Nat.mul_le_mul_left s (show i ≤ k-1 by omega)
      exact ⟨i,hi,mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩⟩
    · have chooseCol (x : ↥C) : ∃ c, f x = some c := (mem_filter.mp x.property).2
      choose col hcol using chooseCol
      have hn (x : ↥C) : x.val < n := mem_range.mp (mem_filter.mp x.property).1
      have hinj : Function.Injective col := by
        intro x y h
        exact Subtype.ext (unique x (hn x) y (hn y) (col y) (by rw [hcol x,h]) (hcol y))
      simpa using Fintype.card_le_of_injective col hinj
  · rintro ⟨C,hc,hs⟩
    let e : ↥C ≃ Fin #C := Fintype.equivFinOfCardEq (by simp)
    let col : ↥C → Fin b := fun x => Fin.castLE hs (e x)
    have hinj : Function.Injective col := by
      intro x y h
      have hv := congrArg Fin.val h
      exact e.injective (Fin.ext hv)
    refine ⟨fun x => if hx : x ∈ C then some (col ⟨x,hx⟩) else none, ?_, ?_⟩
    · intro x _ y _ c hx hy
      dsimp only at hx hy
      split at hx <;> simp only [Option.some.injEq, reduceCtorEq] at hx
      · split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy
        · exact congrArg Subtype.val (hinj (hx.trans hy.symm))
    · intro a s hpos hend
      obtain ⟨i,hi,hm⟩ := hc a s hpos hend
      exact ⟨i,hi,col ⟨_,hm⟩,dite_eq_left hm⟩

theorem least_uncolourable (hk : 0 < k) (b : ℕ) :
    IsLeast {n | ¬ ∃ f, Valid k b n f} (w₂ k (b+1)) := by
  have he : {n | ¬ ∃ f, Valid k b n f} = {n | Forces k (b+1) n} := by
    ext n
    simp only [Set.mem_ofPred_eq, colouring_iff, Forces, not_exists, not_and, not_le, Nat.lt_iff_add_one_le]
  rw [he]
  exact least_length hk _

end MixedVanDerWaerden
