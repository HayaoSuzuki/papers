module
public import ChapterOne.Simplex.PackingThreshold
public import ChapterOne.Simplex.NumericExact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

@[expose] public section
namespace MasterThesis.Simplex
open Finset
variable {d B X m : ℕ}

/-- A packing of m vertex-disjoint progressions. -/
def Packs (d X m : ℕ) :=
  ∃ p : Fin m → ℕ → ℕ × ℕ, (∀ a, IsGridAP d X (p a)) ∧
    ∀ a b i j, i ≤ d → j ≤ d → p a i = p b j → a = b

theorem Packs.le (h : Packs d X m) : m ≤ gridTau d X := by
  obtain ⟨p,hp,dis⟩ := h
  obtain ⟨C,_,eq,hc⟩ := gridTau_spec d X
  choose t ht hm using fun a => hc (p a) (hp a)
  let f := fun a => (⟨p a (t a),hm a⟩ : ↥C)
  have inj : Function.Injective f :=
    fun a b e => dis a b _ _ (ht _) (ht _) (congrArg Subtype.val e)
  simpa [eq] using Fintype.card_le_of_injective f inj

theorem packs_F (hd : 2 ≤ d) (lo : 2^d*3^B ≤ 3^d)
    (hi : 3^d < 2^d*3^(B+1)) (X : ℕ) : Packs d X (F d B X) := by
  obtain ⟨n,b,hw⟩ := width_exists d X
  rw [count_eq hd lo hi hw]
  let p (a : Fin (b+n)) (t : ℕ) := if a.val < b then (n+t,a.val) else (a.val-b,t)
  refine ⟨p,?_,?_⟩
  · intro a
    by_cases ha : a.val < b
    · simp only [p,ite_eq_left ha]
      refine ⟨fun t ht => mem_grid.mpr ?_,1,0,by decide,by simp⟩
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega : n+t ≤ d+n))).trans ((hw.2 _).mp ha)
    · simp only [p,ite_eq_right ha]
      refine ⟨fun t ht => mem_grid.mpr ?_,0,1,by decide,by simp⟩
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)).trans
        ((hw.1 (a.val-b)).mp (by omega))
  · intro a c i j _ _ he
    apply Fin.ext
    unfold p at he
    split at he <;> split at he <;> simp only [Prod.mk.injEq] at he <;> omega

theorem minmax (hd : 35 ≤ d) (lo : 2^d*3^B ≤ 3^d)
    (hi : 3^d < 2^d*3^(B+1)) (hx : X < 4^d) :
    Packs d X (gridTau d X) ∧ gridTau d X = F d B X := by
  have h := (exact_35 hd lo hi hx).gridTau_eq hx
  exact ⟨h.symm ▸ packs_F (by omega) lo hi X,h⟩

private lemma grid54 : #(grid 54) = 16 ∧ (∑ v ∈ grid 54, v.1) = 29 := by
  have he : grid 54 = (range 6 ×ˢ range 4).filter fun z => 2^z.1*3^z.2 ≤ 54 := by
    ext z
    rw [mem_grid,mem_filter,mem_product,mem_range,mem_range]
    refine ⟨fun h => ⟨⟨?_,?_⟩,h⟩,And.right⟩
    · by_contra! hn
      have a := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
        ((Nat.le_mul_of_pos_right _ (by positivity)).trans h)
      exact absurd a (by decide : ¬(2:ℕ)^6 ≤ 54)
    · by_contra! hn
      have a := (Nat.pow_le_pow_right (by decide : 0 < 3) hn).trans
        ((Nat.le_mul_of_pos_left _ (by positivity)).trans h)
      exact absurd a (by decide : ¬(3:ℕ)^4 ≤ 54)
  rw [he]
  decide +kernel

private lemma even_row {p : ℕ → ℕ × ℕ} (h : IsGridAP 3 X p) :
    Even (∑ i : Fin 4, (p i.val).1) := by
  obtain ⟨_,v,w,_,hv⟩ := h
  have h1 := (hv 1 (by decide)).1
  have h2 := (hv 2 (by decide)).1
  have h3 := (hv 3 (by decide)).1
  simp only [Nat.cast_ofNat, Nat.cast_one,one_mul] at h1 h2 h3
  rw [Fin.sum_univ_four]
  change Even ((p 0).1 + (p 1).1 + (p 2).1 + (p 3).1)
  exact ⟨(p 0).1 + (p 3).1,by omega⟩

private lemma sub_grid {f : Fin 4 × Fin 4 → ℕ × ℕ}
    (h : ∀ z, f z ∈ grid X) : univ.image f ⊆ grid X := by
  intro x hx
  obtain ⟨z,_,he⟩ := mem_image.mp hx
  exact he ▸ h z

private theorem parity_obstruction
    (totals : #(grid X) = 16 ∧ (∑ v ∈ grid X, v.1) = 29) : ¬Packs 3 X 4 := by
  rintro ⟨p,hp,dis⟩
  let f (z : Fin 4 × Fin 4) := p z.1 z.2.val
  have hin : Set.InjOn f ↑(univ : Finset (Fin 4 × Fin 4)) := by
    rintro ⟨a,i⟩ _ ⟨b,j⟩ _ he
    change p a i.val = p b j.val at he
    obtain rfl := dis a b _ _ (by omega) (by omega) he
    obtain ⟨_,v,w,hv,hs⟩ := hp a
    have aux (l : ℤ) (hl : l ≠ 0) (e : (i.val : ℤ)*l = (j.val : ℤ)*l) : i = j :=
      Fin.ext (by exact_mod_cast mul_right_cancel₀ hl e)
    have ei := hs i.val (by omega)
    have ej := hs j.val (by omega)
    rw [he] at ei
    have e : i = j := hv.elim (fun h => aux v h (by omega)) (fun h => aux w h (by omega))
    rw [e]
  have sub : univ.image f ⊆ grid X := by
    exact sub_grid (X := X) (f := f) fun z => (hp z.1).1 z.2.val (by omega)
  have eq : univ.image f = grid X := eq_of_subset_of_card_le sub (by
    rw [card_image_iff.mpr hin,totals.1]; simp)
  have e : Even (∑ v ∈ grid X, v.1) := by
    rw [← eq,sum_image hin,Fintype.sum_prod_type]
    exact Finset.even_sum _ fun a _ => even_row (hp a)
  rw [totals.2,Nat.even_iff] at e
  contradiction

theorem no_four : ¬Packs 3 54 4 := parity_obstruction grid54

/-- Four cover points are essential although only three disjoint edges fit. -/
theorem strict_gap : Packs 3 54 3 ∧ ¬Packs 3 54 4 ∧ gridTau 3 54 = 4 := by
  obtain ⟨hf,hex⟩ := exception_54
  refine ⟨hf ▸ packs_F (d := 3) (B := 1) (by decide) (by decide) (by decide) 54,no_four,?_⟩
  have hh (r : ℕ) := (mixed_grid_tau 3 54 r).symm.trans (hex.mixed_iff (by decide) r)
  have := hh 3
  have := hh 4
  omega

end MasterThesis.Simplex
