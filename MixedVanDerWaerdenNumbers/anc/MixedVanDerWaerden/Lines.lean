module
public import MixedVanDerWaerden.Boxes
import Mathlib.FieldTheory.Finite.GaloisField

/-! Geometric lines in the cube.  In a minimum axis cover every line
with a constant coordinate must also be hit exactly once if it is covered.
For even side length this separates the main diagonals into reflection pairs. -/

@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset Function

variable {k d : ℕ}

def cubeLine (x : Fin d → Fin k) (S : Finset (Fin d)) (s : Fin d → Bool)
    (t : Fin k) (i : Fin d) : Fin k :=
  if i ∈ S then (if s i then t.rev else t) else x i

def CubeCover (C : Finset (Fin d → Fin k)) : Prop :=
  ∀ x S s, S.Nonempty → ∃ t, cubeLine x S s t ∈ C

variable {C : Finset (Fin d → Fin k)}

private def sweep (C : Finset (Fin d → Fin k)) (j : Fin d)
    (p : C × Fin k) := update p.1.val j p.2

lemma axis_line (x : Fin d → Fin k) (j : Fin d) (t : Fin k) :
    cubeLine x {j} (fun _ => false) t = update x j t := by
  funext i
  by_cases e : i = j <;> simp [cubeLine,e]

private lemma sweep_onto (h : CubeCover C) (j : Fin d) : Surjective (sweep C j) := by
  intro x
  obtain ⟨t,ht⟩ := h x {j} (fun _ => false) (singleton_nonempty _)
  rw [axis_line] at ht
  exact ⟨(⟨_,ht⟩, x j), (update_idem _ _ _).trans (update_eq_self j x)⟩

theorem cube_lower (h : CubeCover C) (hd : 0 < d) (hk : 0 < k) : k^(d-1) ≤ #C := by
  have le := Fintype.card_le_of_surjective _ (sweep_onto h ⟨0,hd⟩)
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at le
  apply Nat.le_of_mul_le_mul_right _ hk
  rwa [← pow_succ, Nat.sub_add_cancel hd]

private lemma sweep_size (size : #C = k^(d-1)) (hd : 0 < d) :
    Fintype.card (C × Fin k) = Fintype.card (Fin d → Fin k) := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, size, ← pow_succ, Nat.sub_add_cancel hd]

/-- At the axis bound, a line contained in a coordinate face has at most one hit. -/
theorem face_unique (h : CubeCover C) (size : #C = k^(d-1))
    (x : Fin d → Fin k) (S : Finset (Fin d)) (s : Fin d → Bool)
    (hs : S.Nonempty) (j : Fin d) (hj : j ∉ S)
    {a b : Fin k} (ha : cubeLine x S s a ∈ C) (hb : cubeLine x S s b ∈ C) : a = b := by
  have inj := ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨sweep_onto h j, sweep_size size (Nat.zero_lt_of_lt j.isLt)⟩).1
  have unique {u v t : Fin k} (hu : cubeLine (update x j u) S s t ∈ C)
      (hv : cubeLine (update x j v) S s t ∈ C) : u = v := by
    have e : sweep C j (⟨_,hu⟩,t) = sweep C j (⟨_,hv⟩,t) := by
      funext i
      by_cases hi : i = j <;> simp [sweep,cubeLine,hi]
    have eq := congrArg (fun p : C × Fin k => p.1.val j) (inj e)
    simpa [cubeLine,hj] using eq
  choose f hf using fun u => h (update x j u) S s hs
  have surj : Surjective f := Finite.surjective_of_injective (by
    intro u v e
    exact unique (hf u) (e.symm ▸ hf v))
  have one {t} (ht : cubeLine x S s t ∈ C) : f (x j) = t := by
    obtain ⟨u,rfl⟩ := surj t
    have e := unique (hf u) (show cubeLine (update x j (x j)) S s (f u) ∈ C by
      rwa [update_eq_self])
    exact congrArg f e.symm
  exact (one ha).symm.trans (one hb)

def diagonal (s : Fin d → Bool) (t : Fin k) (i : Fin d) :=
  if s i then t.rev else t

def flipSigns (s : Fin d → Bool) (i : Fin d) := !(s i)

/-- Two sign words in the same reflection pair give a line by keeping
their common coordinates fixed. -/
lemma join_signs {s w : Fin d → Bool} (ne : s ≠ w) (a : Fin k) :
    let S := univ.filter fun i => s i ≠ w i
    S.Nonempty ∧ cubeLine (diagonal s a) S s a = diagonal s a ∧
      cubeLine (diagonal s a) S s a.rev = diagonal w a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,?_,?_⟩
  · funext j
    simp [cubeLine,diagonal]
  · funext j
    cases h₁ : s j <;> cases h₂ : w j <;> simp [cubeLine,diagonal,h₁,h₂]

lemma diagonal_choice (h : CubeCover C) (hd : 0 < d) (hk : 0 < k) :
    ∃ f : (Fin d → Bool) → Fin k, (∀ s, diagonal s (f s) ∈ C) ∧
      ∀ s, f (flipSigns s) = (f s).rev := by
  let j : Fin d := ⟨0,hd⟩
  have hits (s : Fin d → Bool) : ∃ t, diagonal s t ∈ C := by
    obtain ⟨t,ht⟩ := h (fun _ => ⟨0,hk⟩) univ s ⟨j,mem_univ _⟩
    have e : cubeLine (fun _ => (⟨0,hk⟩ : Fin k)) univ s t = diagonal s t := by
      funext i
      simp [cubeLine,diagonal]
    exact ⟨t,e ▸ ht⟩
  choose g hg using hits
  refine ⟨fun s => if s j then (g (flipSigns s)).rev else g s, ?_, ?_⟩
  · intro s
    dsimp only
    split
    · have e (t : Fin k) : diagonal s t.rev = diagonal (flipSigns s) t := by
        funext i
        cases hi : s i <;> simp [diagonal,flipSigns,hi]
      rw [e]
      exact hg _
    · exact hg _
  · intro s
    have e : flipSigns (flipSigns s) = s := by funext i; simp [flipSigns]
    have e' : flipSigns s j = !(s j) := rfl
    cases hj : s j <;> simp [e,e',hj]

/-- A cover attaining the axis bound either contains a constant word at a
reflection-fixed letter or has room for all oriented diagonals. -/
theorem cube_obstruction (h : CubeCover C) (size : #C = k^(d-1))
    (hd : 0 < d) (hk : 0 < k)
    (avoid : ∀ t : Fin k, t.rev = t → (fun _ => t) ∉ C) : 2^d ≤ k := by
  obtain ⟨f,hf,flip⟩ := diagonal_choice h hd hk
  have free (s) : (f s).rev ≠ f s := by
    intro e
    have eq : diagonal s (f s) = fun _ => f s := by funext i; simp [diagonal,e]
    exact avoid _ e (eq ▸ hf s)
  have inj : Injective f := by
    intro s w eq
    by_contra ne
    have common : ∃ j, s j = w j := by
      by_contra! diff
      have e : w = flipSigns s := by
        funext i
        have := diff i
        cases h₁ : s i <;> cases h₂ : w i <;> simp_all [flipSigns]
      rw [e,flip] at eq
      exact free _ eq.symm
    obtain ⟨j,hj⟩ := common
    let S := univ.filter fun i => s i ≠ w i
    obtain ⟨hs,first,second⟩ := join_signs ne (f s)
    have hw : diagonal w (f s) ∈ C := by rw [eq]; exact hf w
    exact free s (face_unique h size _ S s hs j (by simp [S,hj])
      (second.symm ▸ hw) (first.symm ▸ hf s))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_injective f inj

lemma reflection_free (even : Even k) (t : Fin k) : t.rev ≠ t := by
  intro e
  obtain ⟨m,hm⟩ := even
  have := congrArg Fin.val e
  rw [Fin.val_rev] at this
  omega

theorem even_cube_bound (h : CubeCover C) (hd : 0 < d) (hk : 0 < k)
    (even : Even k) (small : k < 2^d) : k^(d-1) + 1 ≤ #C := by
  have ne : #C ≠ k^(d-1) := by
    intro size
    apply Nat.not_le.mpr small
    apply cube_obstruction h size hd hk
    intro t e
    exact (reflection_free even t e).elim
  have := cube_lower h hd hk
  omega

/-! Reflection pairs and the finite field construction. -/

private lemma pairs {A : Type} [Fintype A] (r : A → A) (inv : Involutive r)
    (free : ∀ x, r x ≠ x) :
    ∃ (n : ℕ) (e : Fin n × Bool ≃ A), ∀ i b, e (i,!b) = r (e (i,b)) := by
  let f := Fintype.equivFin A
  let P := {x : A // f x < f (r x)}
  let g := (Fintype.equivFin P).symm
  let u (z : Fin (Fintype.card P) × Bool) := if z.2 then r (g z.1).val else (g z.1).val
  have inj : Injective u := by
    rintro ⟨i,b⟩ ⟨j,c⟩
    have hi := (g i).property
    have hj := (g j).property
    cases b <;> cases c <;> simp only [u, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    · exact fun e => ⟨g.injective (Subtype.ext e), trivial⟩
    · intro e
      rw [e,inv] at hi
      exact (not_lt_of_ge hi.le hj).elim
    · intro e
      rw [← e,inv] at hj
      exact (not_lt_of_ge hj.le hi).elim
    · exact fun e => ⟨g.injective (Subtype.ext (inv.injective e)), trivial⟩
  have onto : Surjective u := by
    intro x
    rcases lt_or_gt_of_ne (f.injective.ne (free x)) with h|h
    · let y : P := ⟨r x,by rwa [inv]⟩
      refine ⟨(g.symm y,true),?_⟩
      simp [u,y,inv x]
    · let y : P := ⟨x,h⟩
      refine ⟨(g.symm y,false),?_⟩
      simp [u,y]
  refine ⟨_,Equiv.ofBijective u ⟨inj,onto⟩,?_⟩
  intro i b
  change u (i,!b) = r (u (i,b))
  cases b <;> simp [u,inv _]

private lemma field_labels {K : Type} [Field K] [Fintype K] [CharP K 2]
    (even : Even k) (card : Fintype.card K = k) :
    ∃ e : Fin k ≃ K, ∀ t, e t.rev = e t + 1 := by
  obtain ⟨n,f,hf⟩ := pairs Fin.rev Fin.rev_rev (reflection_free even)
  obtain ⟨m,g,hg⟩ := pairs (fun x : K => x + 1)
    (fun x => by simp [add_assoc,CharTwo.add_self_eq_zero]) (fun x => by simp)
  have a := Fintype.card_congr f
  have b := Fintype.card_congr g
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,card] at a b
  have : m = n := by omega
  subst m
  refine ⟨f.symm.trans g,?_⟩
  intro t
  obtain ⟨⟨i,b⟩,rfl⟩ := f.surjective t
  simp only [Equiv.trans_apply,← hf,Equiv.symm_apply_apply,hg]

private lemma field_weights {m : ℕ} (hm : 0 < m) (le : d ≤ m) :
    ∃ a : Fin d → GaloisField 2 m, ∀ S : Finset (Fin d), S.Nonempty →
      ∑ i ∈ S, a i ≠ 0 := by
  let K := GaloisField 2 m
  let B := Module.finBasis (ZMod 2) K
  have large : d ≤ Module.finrank (ZMod 2) K := by
    rwa [GaloisField.finrank 2 hm.ne']
  let u := Fin.castLE large
  have lin := B.linearIndependent.comp u (Fin.castLE_injective large)
  refine ⟨B ∘ u,?_⟩
  rintro S ⟨i,hi⟩ eq
  have z := linearIndependent_iff'.mp lin S (fun _ => 1) (by simpa using eq) i hi
  exact one_ne_zero z

/-- Every geometric line sees each symbol once. -/
def RainbowCube (F : (Fin d → Fin k) → Fin k) : Prop :=
  ∀ x S s, S.Nonempty → Bijective (fun t => F (cubeLine x S s t))

private lemma field_rainbow {K : Type} [Field K] (e : Fin k ≃ K)
    (he : ∀ t, e t.rev = e t + 1) (a : Fin d → K)
    (x : Fin d → Fin k) (S : Finset (Fin d)) (s : Fin d → Bool)
    (ha : ∑ i ∈ S, a i ≠ 0) :
    Bijective (fun t => e.symm (∑ i, a i * e (cubeLine x S s t i))) := by
  let b (i : Fin d) := if i ∈ S then (if s i then a i else 0) else a i * e (x i)
  have slope (t : Fin k) :
      ∑ i, a i * e (cubeLine x S s t i) = (∑ i ∈ S, a i) * e t + ∑ i, b i := by
    rw [sum_mul, ← show univ.filter (fun i => i ∈ S) = S by ext; simp,
      sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · cases hi' : s i <;> simp [b,cubeLine,hi,hi',he,mul_add]
    · simp [b,cubeLine,hi]
  apply Finite.injective_iff_bijective.mp
  intro t u h
  have eq := e.symm.injective h
  rw [slope,slope] at eq
  exact e.injective (mul_left_cancel₀ ha (add_right_cancel eq))

theorem rainbow_cube {m : ℕ} (hm : 0 < m) (le : d ≤ m) :
    ∃ F : (Fin d → Fin (2^m)) → Fin (2^m), RainbowCube F := by
  let := Fintype.ofFinite (GaloisField 2 m)
  have card : Fintype.card (GaloisField 2 m) = 2^m := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 m hm.ne']
  obtain ⟨e,he⟩ := field_labels (Even.pow_of_ne_zero even_two hm.ne') card
  obtain ⟨a,ha⟩ := field_weights hm le
  exact ⟨fun x => e.symm (∑ i, a i * e (x i)),
    fun x S s hs => field_rainbow e he a x S s (ha S hs)⟩

private lemma axis_fibre {F : (Fin d → Fin k) → Fin k} (hd : 0 < d) (z : Fin k)
    (rainbow : ∀ x j, Injective (fun t => F (cubeLine x {j} (fun _ => false) t))) :
    #(univ.filter (fun x => F x = z)) ≤ k^(d-1) := by
  let A := univ.filter fun x => F x = z
  let j : Fin d := ⟨0,hd⟩
  have inj : Injective (sweep A j) := by
    rintro ⟨⟨x,hx⟩,t⟩ ⟨⟨y,hy⟩,u⟩ eq
    change update x j t = update y j u at eq
    have e : t = u := by simpa using congrFun eq j
    have fix (v) : cubeLine (update x j t) {j} (fun _ => false) v = update x j v := by
      rw [axis_line,update_idem]
    have ej : x j = y j := by
      apply rainbow (update x j t) j
      dsimp only
      rw [fix,update_eq_self,eq,axis_line,update_idem,update_eq_self]
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have exy : x = y := by
      funext i
      by_cases hi : i = j
      · rwa [hi]
      · simpa [hi] using congrFun eq i
    exact Prod.ext (Subtype.ext exy) e
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin] at card
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt z.isLt)
  rwa [← pow_succ,Nat.sub_add_cancel hd]

theorem rainbow_fibre {F : (Fin d → Fin k) → Fin k} (rainbow : RainbowCube F)
    (hd : 0 < d) (z : Fin k) :
    CubeCover (univ.filter (fun x => F x = z)) ∧
      #(univ.filter (fun x => F x = z)) = k^(d-1) := by
  let A := univ.filter fun x => F x = z
  have hit : CubeCover A := by
    intro x S s hs
    obtain ⟨t,ht⟩ := (rainbow x S s hs).2 z
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  exact ⟨hit,le_antisymm (axis_fibre hd z (fun x j =>
    (rainbow x _ _ (singleton_nonempty j)).1)) (cube_lower hit hd (Nat.zero_lt_of_lt z.isLt))⟩

/-- In side length 2^m the axis bound is sharp for all directions exactly
up to dimension m. -/
theorem dyadic_cube {m : ℕ} (hm : 0 < m) (hd : 0 < d) :
    (∃ C : Finset (Fin d → Fin (2^m)), CubeCover C ∧ #C = (2^m)^(d-1)) ↔ d ≤ m := by
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨C,h,size⟩
    by_contra! lt
    have small := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt
    have := even_cube_bound h hd pos (Even.pow_of_ne_zero even_two hm.ne') small
    omega
  · intro le
    obtain ⟨F,hF⟩ := rainbow_cube hm le
    exact ⟨_,rainbow_fibre hF hd ⟨0,pos⟩⟩

/-- The ordinary colour is none. Each other colour may occur at most once. -/
def MixedCube (d k b : ℕ) : Prop :=
  ∃ f : (Fin d → Fin k) → Option (Fin b),
    (∀ x y c, f x = some c → f y = some c → x = y) ∧
    ∀ x S s, S.Nonempty → ∃ t c, f (cubeLine x S s t) = some c

theorem mixed_cube_iff {b : ℕ} :
    MixedCube d k b ↔ ∃ A : Finset (Fin d → Fin k), CubeCover A ∧ #A ≤ b := by
  classical
  constructor
  · rintro ⟨f,unique,hit⟩
    let A := univ.filter fun x => ∃ c, f x = some c
    have hA : CubeCover A := by
      intro x S s hs
      obtain ⟨t,ht⟩ := hit x S s hs
      exact ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
    have labels (x : A) : ∃ c, f x = some c := (mem_filter.mp x.property).2
    choose g hg using labels
    have inj : Injective g := by
      intro x y eq
      exact Subtype.ext (unique x y (g y) (by rw [hg x,eq]) (hg y))
    refine ⟨A,hA,?_⟩
    simpa using Fintype.card_le_of_injective g inj
  · rintro ⟨A,hA,size⟩
    let label : A ≃ Fin #A := Fintype.equivFinOfCardEq (by simp)
    let e : A → Fin b := fun x => Fin.castLE size (label x)
    have inj : Injective e := (Fin.castLE_injective size).comp label.injective
    refine ⟨fun x => if h : x ∈ A then some (e ⟨x,h⟩) else none,?_,?_⟩
    · intro x y c hx hy
      dsimp only at hx hy
      split at hx <;> simp only [Option.some.injEq,reduceCtorEq] at hx
      split at hy <;> simp only [Option.some.injEq,reduceCtorEq] at hy
      exact congrArg Subtype.val (inj (hx.trans hy.symm))
    · intro x S s hs
      obtain ⟨t,ht⟩ := hA x S s hs
      exact ⟨t,e ⟨_,ht⟩,dite_eq_left ht⟩

theorem mixed_dyadic {m : ℕ} (hm : 0 < m) (hd : 0 < d) :
    MixedCube d (2^m) ((2^m)^(d-1)) ↔ d ≤ m := by
  rw [mixed_cube_iff,← dyadic_cube hm hd]
  constructor
  · rintro ⟨A,hA,size⟩
    exact ⟨A,hA,le_antisymm size (cube_lower hA hd (Nat.pow_pos (by decide)))⟩
  · rintro ⟨A,hA,size⟩
    exact ⟨A,hA,size.le⟩

private lemma circuit {m : ℕ} (hm : 0 < m) :
    ∃ a : Fin (m+1) → GaloisField 2 m, ∀ S : Finset (Fin (m+1)),
      S.Nonempty → S ≠ univ → ∑ i ∈ S, a i ≠ 0 := by
  obtain ⟨b,hb⟩ := field_weights hm le_rfl
  let a : Fin (m+1) → GaloisField 2 m := Fin.cons (-(∑ i, b i)) b
  have tot : ∑ i, a i = 0 := by rw [Fin.sum_univ_succ]; simp [a]
  have tail (S : Finset (Fin (m+1))) (hs : S.Nonempty) (h : 0 ∉ S) :
      ∑ i ∈ S, a i ≠ 0 := by
    let T := univ.filter fun i : Fin m => i.succ ∈ S
    have eq : S = T.map (Fin.succEmb m) := by
      ext i
      cases i using Fin.cases <;> simp [h,T,Finset.mem_map]
    have ht : T.Nonempty := by
      rwa [eq,Finset.map_nonempty] at hs
    rw [eq,sum_map]
    simpa [a] using hb T ht
  refine ⟨a,?_⟩
  intro S hs proper eq
  by_cases h : 0 ∈ S
  · have ne : Sᶜ.Nonempty := by
      by_contra! empty
      exact proper (by simpa using congrArg (fun R : Finset (Fin (m+1)) => Rᶜ) empty)
    have zero := sum_compl_add_sum S a
    rw [eq,add_zero,tot] at zero
    exact tail Sᶜ ne (by simp [h]) zero
  · exact tail S hs h eq

private lemma fill_diagonals {m : ℕ} (t : Fin k)
    {A : Finset (Fin (m+1) → Fin k)} (start : (fun _ => t) ∈ A)
    (hit : ∀ x S s, S.Nonempty → S ≠ univ → ∃ u, cubeLine x S s u ∈ A) :
    ∃ C : Finset (Fin (m+1) → Fin k), CubeCover C ∧ #C ≤ #A + (2^m-1) := by
  let corner (w : Fin m → Bool) := diagonal (d := m+1) (Fin.cons false w) t
  let B := (univ.erase (fun _ : Fin m => false)).image corner
  have mem (w : Fin m → Bool) : corner w ∈ A ∪ B := by
    by_cases e : w = fun _ => false
    · have same : corner w = fun _ => t := by
        funext i
        cases i using Fin.cases <;> simp [corner,diagonal,e]
      rw [same]
      exact mem_union_left _ start
    · exact mem_union_right _ (mem_image.mpr ⟨w,mem_erase.mpr ⟨e,mem_univ _⟩,rfl⟩)
  refine ⟨A ∪ B,?_,(card_union_le _ _).trans (Nat.add_le_add_left ?_ _)⟩
  · intro x S s hs
    by_cases all : S = univ
    · subst S
      cases h : s 0
      · use t
        have eq : cubeLine x univ s t = corner (fun i => s i.succ) := by
          funext i
          cases i using Fin.cases <;> simp [cubeLine,corner,diagonal,h]
        rw [eq]
        exact mem _
      · use t.rev
        have eq : cubeLine x univ s t.rev = corner (fun i => !(s i.succ)) := by
          funext i
          cases i using Fin.cases with
          | zero => simp [cubeLine,corner,diagonal,h]
          | succ i => cases e : s i.succ <;> simp [cubeLine,corner,diagonal,e]
        rw [eq]
        exact mem _
    · obtain ⟨u,hu⟩ := hit x S s hs all
      exact ⟨u,mem_union_left _ hu⟩
  · apply card_image_le.trans
    rw [card_erase_of_mem (mem_univ _), card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool]

theorem first_jump_upper {m : ℕ} (hm : 0 < m) :
    ∃ C : Finset (Fin (m+1) → Fin (2^m)), CubeCover C ∧ #C ≤ (2^m)^m + (2^m-1) := by
  let K := GaloisField 2 m
  let := Fintype.ofFinite K
  have card : Fintype.card K = 2^m := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 m hm.ne']
  obtain ⟨e,he⟩ := field_labels (Even.pow_of_ne_zero even_two hm.ne') card
  obtain ⟨a,ha⟩ := circuit hm
  let F (x : Fin (m+1) → Fin (2^m)) := e.symm (∑ i, a i * e (x i))
  let t : Fin (2^m) := ⟨0,Nat.pow_pos (by decide)⟩
  let z := F (fun _ => t)
  let A := univ.filter (fun x => F x = z)
  have start : (fun _ => t) ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have size : #A ≤ (2^m)^m := by
    apply axis_fibre (F := F) (d := m+1) (by omega) z
    intro x j
    have proper : ({j} : Finset (Fin (m+1))) ≠ univ := by
      intro eq
      have := congrArg Finset.card eq
      rw [card_singleton,card_fin] at this
      omega
    exact (field_rainbow e he a x _ _ (ha _ (singleton_nonempty j) proper)).1
  have hit : ∀ x S s, S.Nonempty → S ≠ univ → ∃ u, cubeLine x S s u ∈ A := by
    intro x S s hs proper
    obtain ⟨u,hu⟩ := (field_rainbow e he a x S s (ha S hs proper)).2 z
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨C,hC,le⟩ := fill_diagonals t start hit
  exact ⟨C,hC,le.trans (Nat.add_le_add_right size _)⟩

/-- The generalized Moser number is the maximum size of a line-free set. -/
def moser (d k : ℕ) : ℕ := by
  classical
  exact (univ.filter fun A : Finset (Fin d → Fin k) => CubeCover Aᶜ).sup Finset.card

theorem moser_cover (d : ℕ) (hk : 0 < k) :
    ∃ C : Finset (Fin d → Fin k), CubeCover C ∧ moser d k + #C = k^d ∧
      ∀ B : Finset (Fin d → Fin k), CubeCover B → #C ≤ #B := by
  classical
  let M := univ.filter fun A : Finset (Fin d → Fin k) => CubeCover Aᶜ
  have ne : M.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro x S s _
    exact ⟨⟨0,hk⟩,by simp⟩
  obtain ⟨A,hA,eq⟩ := exists_mem_eq_sup M ne Finset.card
  change moser d k = #A at eq
  have tot (B : Finset (Fin d → Fin k)) : #B + #Bᶜ = k^d := by
    rw [card_add_card_compl,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  refine ⟨Aᶜ,(mem_filter.mp hA).2,eq.symm ▸ tot A,?_⟩
  intro B hB
  have mem : Bᶜ ∈ M := mem_filter.mpr ⟨mem_univ _,by simpa⟩
  have le : #Bᶜ ≤ moser d k := Finset.le_sup (f := Finset.card) mem
  have := tot A
  have := tot B
  omega

theorem moser_dyadic {m : ℕ} (hm : 0 < m) (hd : 0 < d) (le : d ≤ m) :
    moser d (2^m) + (2^m)^(d-1) = (2^m)^d := by
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  obtain ⟨C,hC,eq,minimal⟩ := moser_cover d pos
  obtain ⟨B,hB,size⟩ := (dyadic_cube hm hd).mpr le
  rw [← le_antisymm ((minimal B hB).trans_eq size) (cube_lower hC hd pos)]
  exact eq

/-- The first strictly positive increment after dimension one in
O'Bryant's geometric-line bound, with an upper bound on its size. -/
theorem moser_first_jump {m : ℕ} (hm : 0 < m) :
    (∀ j, 0 < j → j < m → moser (j+1) (2^m) = 2^m * moser j (2^m)) ∧
    (1 ≤ 2^m * moser m (2^m) - moser (m+1) (2^m) ∧
      2^m * moser m (2^m) - moser (m+1) (2^m) ≤ 2^m-1) := by
  have scale (j : ℕ) (hj : 0 < j) (le : j ≤ m) :
      2^m * moser j (2^m) + (2^m)^j = (2^m)^(j+1) := by
    have eq := congrArg (fun n => 2^m * n) (moser_dyadic hm hj le)
    rwa [Nat.mul_add,← pow_succ',← pow_succ',Nat.sub_add_cancel hj] at eq
  constructor
  · intro j hj lt
    have := scale j hj lt.le
    have s := moser_dyadic hm (Nat.succ_pos j) lt
    change moser (j+1) (2^m) + (2^m)^j = (2^m)^(j+1) at s
    omega
  · have pos : 0 < 2^m := Nat.pow_pos (by decide)
    obtain ⟨C,hC,eq,minimal⟩ := moser_cover (m+1) pos
    have lower := even_cube_bound hC (Nat.succ_pos m) pos
      (Even.pow_of_ne_zero even_two hm.ne')
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (Nat.lt_succ_self _))
    rw [Nat.add_sub_cancel] at lower
    obtain ⟨B,hB,upper⟩ := first_jump_upper hm
    have := minimal B hB
    have := scale m hm le_rfl
    omega

theorem moser_eight : moser 3 8 = 448 ∧ 3577 ≤ moser 4 8 ∧ moser 4 8 ≤ 3583 := by
  have a := moser_dyadic (show 0 < 3 by decide) (show 0 < 3 by decide) le_rfl
  have b := (moser_first_jump (show 0 < 3 by decide)).2
  rw [show 2^3 = 8 by decide] at a b
  have calc8 (x y : ℕ) (hx : x + 8^(3-1) = 8^3)
      (hy : 1 ≤ 8*x-y ∧ 8*x-y ≤ 8-1) : x = 448 ∧ 3577 ≤ y ∧ y ≤ 3583 := by omega
  rw [show 3+1=4 by decide] at b
  exact calc8 (moser 3 8) (moser 4 8) a b

end MixedVanDerWaerden
