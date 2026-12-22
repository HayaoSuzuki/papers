module
public import MixedVanDerWaerden.Defect
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Rigidity of a level set of a sum of arbitrary coordinate functions
with values in an abelian group of exponent two. -/

@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset Function

variable {k d : ℕ} {K : Type*} [AddCommGroup K]

def cubeSum (g : Fin d → Fin k → K) (x : Fin d → Fin k) := ∑ i, g i (x i)

variable {A C : Finset (Fin d → Fin k)} {g : Fin d → Fin k → K} {z : K}

private lemma sum_pair (two : ∀ v : K, v + v = 0) (x y : Fin d → Fin k) :
    cubeSum g x = cubeSum g y ↔ ∑ i, (g i (x i) + g i (y i)) = 0 := by
  rw [sum_add_distrib,← two (cubeSum g y)]
  exact add_right_cancel_iff.symm

private lemma pair_update (two : ∀ v : K, v + v = 0)
    {x y : Fin d → Fin k} (j : Fin d) (same : x j = y j)
    (eq : cubeSum g x = cubeSum g y) (u : Fin k) :
    cubeSum g (update x j u) = cubeSum g (update y j u) := by
  rw [sum_pair two] at eq ⊢
  refine Eq.trans (sum_congr rfl ?_) eq
  intro i _
  by_cases e : i = j
  · simp [e,same,two]
  · simp [e]

/-- Every non-main line has distinct values, even if only the single level
z was assumed to cover these lines at the axis bound. -/
theorem additive_face_injective (two : ∀ v : K, v + v = 0)
    (hk : 0 < k) (hd : 2 ≤ d) (cover : FaceCover A) (size : #A = k^(d-1))
    (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (x : Fin d → Fin k) (S : Finset (Fin d)) (s : Fin d → Bool)
    (hs : S.Nonempty) (j : Fin d) (hj : j ∉ S) :
    Injective (fun t => cubeSum g (cubeLine x S s t)) := by
  intro a b eq
  obtain ⟨i,hi⟩ := hs
  have other : i ∉ ({j} : Finset _) := by
    rw [mem_singleton]
    exact fun e => hj (e ▸ hi)
  obtain ⟨u,hu⟩ := cover (cubeLine x S s a) {j} (fun _ => false)
    (singleton_nonempty _) ⟨i,other⟩
  rw [axis_line] at hu
  have same : cubeLine x S s b j = cubeLine x S s a j := by simp [cubeLine,hj]
  have hv := (level _).mpr ((pair_update two j same (Eq.symm eq) u).trans ((level _).mp hu))
  have move (t : Fin k) : cubeLine (update x j u) S s t = update (cubeLine x S s t) j u := by
    funext l
    by_cases e : l = j <;> simp [cubeLine,e,hj]
  exact tight_face hk hd cover size (update x j u) S s ⟨i,hi⟩ j hj
    (by rwa [move]) (by rwa [move])

private def mixWord (s : Fin d → Bool) (a b : Fin k) (r : Fin d → Bool) (i : Fin d) :=
  if r i then diagonal s a i else diagonal s b i

/-- Below 2^d colours, a collision among the binary mixtures of two
points must involve every coordinate. -/
theorem additive_diagonal_constant [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (s : Fin d → Bool) (a b : Fin k) :
    cubeSum g (diagonal s a) = cubeSum g (diagonal s b) := by
  by_cases ab : a = b
  · rw [ab]
  have dup : ¬ Injective (fun r => cubeSum g (mixWord s a b r)) := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at le
    exact (Nat.not_le.mpr few) le
  unfold Injective at dup
  push Not at dup
  obtain ⟨v,w,eq,ne⟩ := dup
  let S := univ.filter fun i => v i ≠ w i
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let x := diagonal s a
  have onLine : cubeSum g (cubeLine x S s a) = cubeSum g (cubeLine x S s b) := by
    rw [sum_pair two] at eq ⊢
    refine Eq.trans (sum_congr rfl ?_) eq
    intro i _
    cases hv : v i <;> cases hw : w i <;>
      simp [cubeLine,S,mixWord,hv,hw,diagonal,two,add_comm]
  have all (i) : i ∈ S := by
    by_contra hi
    exact ab (additive_face_injective two hk hd cover size level x S s hs i hi onLine)
  have line (t) : cubeLine x S s t = diagonal s t := by
    funext i
    simp [cubeLine,diagonal,all]
  rwa [line,line] at onLine

private lemma separated_signs (two : ∀ v : K, v + v = 0)
    (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    {s w : Fin d → Bool} (j : Fin d) (same : s j = w j) (a : Fin k)
    (eq : cubeSum g (diagonal s a) = cubeSum g (diagonal w a)) : s = w := by
  by_contra ne
  let S := univ.filter fun i => s i ≠ w i
  obtain ⟨hs,first,second⟩ := join_signs ne a
  apply reflection_free even a
  apply additive_face_injective two hk hd cover size level (diagonal s a) S s hs j (by simp [S,same])
  dsimp only
  rw [first,second]
  exact eq.symm

/-- Any completion by adding points to the given level costs at least
one point for each main diagonal except possibly one. -/
theorem additive_completion [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (sub : A ⊆ C) : k^(d-1) + (2^(d-1)-1) ≤ #C := by
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨f,hf,_⟩ := diagonal_choice h (by omega) hk
  let pick (s) := diagonal s (f s)
  let code (s) : Option ↥(C \ A) :=
    if he : pick s ∈ A then none else some ⟨_,mem_sdiff.mpr ⟨hf s,he⟩⟩
  have inj : Injective (fun s => (s j,code s)) := by
    intro s w e
    obtain ⟨same,eq⟩ : s j = w j ∧ code s = code w := Prod.mk.inj e
    apply separated_signs two even hk hd cover size level j same (f s)
    have lift := additive_diagonal_constant two few hk hd cover size level w (f w) (f s)
    refine Eq.trans ?_ lift
    unfold code at eq
    split at eq <;> split at eq
    · rename_i hs hw
      exact ((level _).mp hs).trans ((level _).mp hw).symm
    · contradiction
    · contradiction
    · exact congrArg (fun x : ↥(C \ A) => cubeSum g x.val) (Option.some.inj eq)
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_option,Fintype.card_coe,card_sdiff_of_subset sub] at le
  have pow : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have := card_le_card sub
  omega

/-! ### Stability under deletion of points -/

private def OnMain (x : Fin d → Fin k) : Prop :=
  ∀ i j, x i = x j ∨ x i = (x j).rev

private lemma diagonal_main (s : Fin d → Bool) (a : Fin k) : OnMain (diagonal s a) := by
  intro i j
  cases hi : s i <;> cases hj : s j <;> simp [diagonal,hi,hj]

private lemma main_word (hd : 0 < d) {x : Fin d → Fin k} (h : OnMain x) :
    ∃ s a, x = diagonal s a := by
  let j : Fin d := ⟨0,hd⟩
  refine ⟨fun i => decide (x i = (x j).rev),x j,?_⟩
  funext i
  by_cases e : x i = (x j).rev
  · simp [diagonal,e]
  · simpa [diagonal,e] using (h i j).resolve_right e

private lemma main_glue {x y z : Fin d → Fin k} (hy : OnMain y) (hz : OnMain z)
    (l : Fin d) (eq : z l = y l) (mix : ∀ i, x i = y i ∨ x i = z i) : OnMain x := by
  have all (i) : x i = y l ∨ x i = (y l).rev := by
    rcases mix i with e | e
    · rw [e]; exact hy i l
    · rw [e,← eq]; exact hz i l
  intro i j
  rcases all i with hi | hi <;> rcases all j with hj | hj <;> simp [hi,hj]

private def strictParts (V : Finset (Fin d)) := (V.powerset.erase V).erase ∅

private lemma parts_card (V : Finset (Fin d)) :
    #(strictParts V) = 2^#V - 2 := by
  by_cases e : V = ∅
  · subst V; simp [strictParts]
  rw [strictParts,card_erase_of_mem (by simp [Ne.symm e]),card_erase_of_mem (by simp),
    card_powerset]
  omega

/-- Each nonempty proper subset of the aligned coordinates supplies
a line through a deleted point. These lines need distinct replacements. -/
private lemma through_deleted (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1))
    {x : Fin d → Fin k} (hx : x ∈ A \ C) (V : Finset (Fin d))
    (s : Fin d → Bool) (a : Fin k) (aligned : ∀ i ∈ V, x i = diagonal s a i) :
    ∃ f : Finset (Fin d) → Fin d → Fin k, Set.InjOn f ↑(strictParts V) ∧
      ∀ S ∈ strictParts V, f S ∈ C \ A ∧ (∀ i, f S i ≠ x i ↔ i ∈ S) ∧
        ∃ t, f S = cubeLine x S s t := by
  obtain ⟨xa,xc⟩ := mem_sdiff.mp hx
  have hit (S) (hs : S ∈ strictParts V) :
      ∃ y ∈ C \ A, (∀ i, y i ≠ x i ↔ i ∈ S) ∧ ∃ t, y = cubeLine x S s t := by
    obtain ⟨nonempty,hs⟩ := mem_erase.mp hs
    obtain ⟨ne,hs⟩ := mem_erase.mp hs
    have sub := mem_powerset.mp hs
    obtain ⟨j,_,hj⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    have moving := Finset.nonempty_iff_ne_empty.mpr nonempty
    have start : cubeLine x S s a = x := by
      funext i
      by_cases hi : i ∈ S
      · simp [cubeLine,hi,aligned i (sub hi),diagonal]
      · simp [cubeLine,hi]
    obtain ⟨t,ht⟩ := h x S s moving
    have diff : t ≠ a := fun e => xc (by rwa [e,start] at ht)
    refine ⟨_,mem_sdiff.mpr ⟨ht,fun ha => diff (tight_face hk hd cover size x S s moving
      j hj ha (start.symm ▸ xa))⟩,?_,t,rfl⟩
    intro i
    by_cases hi : i ∈ S
    · have rev : t.rev ≠ a.rev := by
        intro e
        exact diff (by simpa using congrArg Fin.rev e)
      cases e : s i <;> simp [cubeLine,hi,aligned i (sub hi),diagonal,e,diff,rev]
    · simp [cubeLine,hi]
  let _ : NeZero k := ⟨hk.ne'⟩
  choose! f hf he ht using hit
  refine ⟨f,?_,fun S hs => ⟨hf S hs,he S hs,ht S hs⟩⟩
  intro S hS T hT eq
  ext i
  rw [← he S hS,eq,he T hT]

private lemma axis_replacements (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1)) (j : Fin d) :
    ∃ g : (Fin d → Fin k) → Fin d → Fin k, Set.InjOn g ↑(A \ C) ∧
      ∀ x ∈ A \ C, g x ∈ C \ A ∧ ∀ i, i ≠ j → x i = g x i := by
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
    (show #({j} : Finset (Fin d)) < #(univ : Finset (Fin d)) by simp; omega)
  have unique (x y : Fin d → Fin k) (hx : x ∈ A) (hy : y ∈ A)
      (eq : ∀ i, i ≠ j → x i = y i) : x = y := by
    have same : cubeLine x {j} (fun _ => false) (y j) = y := by
      rw [axis_line]
      funext i
      by_cases ne : i = j
      · simp [ne]
      · simpa [ne] using eq i ne
    have x0 : cubeLine x {j} (fun _ => false) (x j) = x := by rw [axis_line,update_eq_self]
    have ej := tight_face hk hd cover size x {j} (fun _ => false) (singleton_nonempty j)
      l hl (x0.symm ▸ hx) (same.symm ▸ hy)
    exact x0.symm.trans (by rwa [ej])
  choose t ht using fun x => h x {j} (fun _ => false) (singleton_nonempty _)
  let g (x) := cubeLine x {j} (fun _ => false) (t x)
  have fix (x i) (hi : i ≠ j) : x i = g x i := by simp [g,cubeLine,hi]
  have inj : Set.InjOn g ↑(A \ C) := by
    intro x hx y hy e
    exact unique x y (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (fun i hi => by
      rw [fix x i hi,e,← fix y i hi])
  refine ⟨g,inj,fun x hx => ⟨mem_sdiff.mpr ⟨ht x,?_⟩,fix x⟩⟩
  intro bad
  have e := unique _ _ (mem_sdiff.mp hx).1 bad (fix x)
  exact (mem_sdiff.mp hx).2 (e.symm ▸ ht x)

/-- Prescribing membership on a nonempty set J rules out at least one
of the two forbidden supports, the empty set and the whole set. -/
private lemma prescribed_parts (V J P : Finset (Fin d)) (hj : J ⊆ V)
    (ne : J.Nonempty) (hp : P ⊆ J) :
    2^(#V-#J) ≤ #((strictParts V).filter fun S => S ∩ J = P) + 1 := by
  let F := (V \ J).powerset.image fun T => T ∪ P
  have inside (S) (hs : S ∈ F) : S ⊆ V ∧ S ∩ J = P := by
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    have sub := mem_powerset.mp ht
    refine ⟨union_subset (sub.trans sdiff_subset) (hp.trans hj),?_⟩
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun u => (mem_sdiff.mp (sub u)).2 h.2),
      fun h => ⟨Or.inr h,hp h⟩⟩
  have card : #F = 2^(#V-#J) := by
    have undo (T) (ht : T ∈ (V \ J).powerset) : (T ∪ P) \ J = T := by
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun u => h.2 (hp u)),
        fun h => ⟨Or.inl h,(mem_sdiff.mp (mem_powerset.mp ht h)).2⟩⟩
    have inj : Set.InjOn (fun T => T ∪ P) ↑(V \ J).powerset := by
      intro T ht U hu eq
      exact (undo T ht).symm.trans ((congrArg (· \ J) eq).trans (undo U hu))
    unfold F
    rw [card_image_of_injOn inj,card_powerset,card_sdiff_of_subset hj]
  let L := (strictParts V).filter fun S => S ∩ J = P
  have bad (S) (hs : S ∈ F \ L) : S = if P = ∅ then ∅ else V := by
    obtain ⟨hs,miss⟩ := mem_sdiff.mp hs
    obtain ⟨sub,eq⟩ := inside S hs
    by_cases e : S = ∅
    · simp [← eq,e]
    have full : S = V := by
      by_contra further
      exact miss (mem_filter.mpr ⟨mem_erase.mpr ⟨e,mem_erase.mpr
        ⟨further,mem_powerset.mpr sub⟩⟩,eq⟩)
    rw [full,inter_eq_right.mpr hj] at eq
    simp [← eq,ne.ne_empty,full]
  have few : #(F \ L) ≤ 1 := card_le_one.mpr fun S hs T ht => (bad S hs).trans (bad T ht).symm
  have total : #F ≤ #(F \ L) + #L := card_le_card_sdiff_add_card
  change _ ≤ #L + 1
  omega

/-- For each axis there is a coordinate hyperplane containing all
the replacements indexed by the proper supports on the other axes. -/
private lemma off_main_family (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1))
    (B : Finset (Fin d → Fin k)) (memB : ∀ y, y ∈ B ↔ y ∈ C \ A ∧ ¬OnMain y)
    (small : #B < #(A \ C)) (none : ∀ x ∈ A \ C, ¬OnMain x) (j : Fin d) :
    ∃ (x : Fin d → Fin k) (f : Finset (Fin d) → Fin d → Fin k),
      Set.InjOn f ↑(strictParts (univ.erase j)) ∧
      ∀ S ∈ strictParts (univ.erase j), f S ∈ B ∧ ∀ i, f S i ≠ x i ↔ i ∈ S := by
  obtain ⟨g,inj,fix⟩ := axis_replacements hk hd h cover size j
  have larger : #B < #((A \ C).image g) := by rwa [card_image_of_injOn inj]
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card larger
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have main : OnMain (g x) := by
    by_contra no
    exact out ((memB _).mpr ⟨(fix x hx).1,no⟩)
  obtain ⟨s,a,e⟩ := main_word (by omega) main
  obtain ⟨f,hf,info⟩ := through_deleted hk hd h cover size hx (univ.erase j) s a
    (fun i hi => ((fix x hx).2 i (mem_erase.mp hi).1).trans (congrFun e i))
  refine ⟨x,f,hf,fun S hs => ⟨(memB _).mpr ⟨(info S hs).1,?_⟩,(info S hs).2.1⟩⟩
  intro yes
  obtain ⟨ne,sub⟩ := mem_erase.mp (mem_erase.mp hs).2
  have sv := mem_powerset.mp sub
  obtain ⟨l,hl,nl⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sv,ne⟩)
  have same (i) (hi : i ∉ S) : f S i = x i := not_ne_iff.mp (mt ((info S hs).2.1 i).mp hi)
  apply none x hx
  apply main_glue main yes l ((same l nl).trans ((fix x hx).2 l (mem_erase.mp hl).1))
  intro i
  by_cases hi : i = j
  · subst i
    exact Or.inr (same j (fun hj => (mem_erase.mp (sv hj)).1 rfl)).symm
  · exact Or.inl ((fix x hx).2 i hi)

/-- Add the hyperplanes in any order and count only points outside the
previous ones. The geometric sum loses at most one support per step
after the first. -/
private lemma off_main_count (hd : 2 ≤ d) (B : Finset (Fin d → Fin k))
    (families : ∀ j : Fin d, ∃ (x : Fin d → Fin k) (f : Finset (Fin d) → Fin d → Fin k),
      Set.InjOn f ↑(strictParts (univ.erase j)) ∧
      ∀ S ∈ strictParts (univ.erase j), f S ∈ B ∧ ∀ i, f S i ≠ x i ↔ i ∈ S) :
    2^d ≤ #B + d + 2 := by
  choose x f inj info using families
  let H (J : Finset (Fin d)) := B.filter fun y => ∃ i ∈ J, y i = x i i
  have count (J : Finset (Fin d)) : 2^d ≤ #(H J) + 2^(d-#J) + #J + 1 := by
    induction J using Finset.induction_on with
    | empty => simp; omega
    | @insert j J hj ih =>
      let V := (univ : Finset (Fin d)).erase j
      have sub : J ⊆ V := fun i hi => mem_erase.mpr ⟨fun e => hj (e ▸ hi),mem_univ _⟩
      have cv : #V = d-1 := by simp [V]
      have le := card_le_card sub
      have plane (S) (hs : S ∈ strictParts V) : f j S ∈ H (insert j J) := by
        refine mem_filter.mpr ⟨(info j S hs).1,j,mem_insert_self _ _,?_⟩
        have sj := mem_powerset.mp (mem_erase.mp (mem_erase.mp hs).2).2
        exact not_ne_iff.mp (fun h => (mem_erase.mp (sj (((info j S hs).2 j).mp h))).1 rfl)
      rw [card_insert_of_notMem hj,show d-(#J+1) = #V-#J by omega]
      have pow : 2^(d-#J) = 2^(#V-#J)*2 := by
        rw [← pow_succ,show #V-#J+1 = d-#J by omega]
      rcases J.eq_empty_or_nonempty with e | ne
      · subst J
        have c := card_le_card_of_injOn (s := strictParts V) (t := H (insert j ∅)) (f j)
          (fun S hs => plane S hs) (inj j)
        rw [parts_card] at c
        simp only [card_empty,Nat.sub_zero] at pow ⊢
        omega
      let P := J.filter fun i => x j i = x i i
      let L := (strictParts V).filter fun S => S ∩ J = P
      have gain : 2^(#V-#J) ≤ #L + 1 := prescribed_parts V J P sub ne (filter_subset _ _)
      have maps : Set.MapsTo (f j) ↑L ↑(H (insert j J) \ H J) := by
        intro S hs
        obtain ⟨hs,eq⟩ := mem_filter.mp hs
        refine mem_sdiff.mpr ⟨plane S hs,?_⟩
        intro bad
        obtain ⟨i,hi,same⟩ := (mem_filter.mp bad).2
        have iff : i ∈ S ↔ x j i = x i i := by
          have mem := Finset.ext_iff.mp eq i
          simpa only [mem_inter,hi,and_true,P,mem_filter,true_and] using mem
        have diff := (info j S hs).2 i
        rw [same,iff] at diff
        by_cases e : x j i = x i i
        · exact diff.mpr e e.symm
        · exact e (diff.mp (Ne.symm e))
      have c := card_le_card_of_injOn (f j) maps ((inj j).mono
        (fun _ h => (mem_filter.mp h).1))
      have mono : H J ⊆ H (insert j J) := by
        intro y hy
        obtain ⟨hy,i,hi,eq⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hy,i,mem_insert_of_mem hi,eq⟩
      have m := card_le_card mono
      rw [card_sdiff_of_subset mono] at c
      omega
  have total := count univ
  rw [card_fin,Nat.sub_self,pow_zero] at total
  have le : #(H univ) ≤ #B := card_le_card (filter_subset _ _)
  omega

/-- At an axis-tight face cover, mixing two diagonal points on
a nonempty proper support cannot give a second point of the cover. -/
private lemma no_mixture (hk : 0 < k) (hd : 2 ≤ d) (cover : FaceCover A)
    (size : #A = k^(d-1)) {x z : Fin d → Fin k} (hx : x ∈ A) (hz : z ∈ A)
    {s : Fin d → Bool} {a b : Fin k} (main : x = diagonal s a)
    (mix : ∀ l, z l = x l ∨ z l = diagonal s b l)
    (same : ∃ l, z l = x l) (diff : ∃ l, z l ≠ x l) : False := by
  let T := univ.filter fun l => z l ≠ x l
  obtain ⟨i,hi⟩ := same
  obtain ⟨j,hj⟩ := diff
  have start : cubeLine x T s a = x := by
    funext l
    simp [cubeLine,main,diagonal]
  have stop : cubeLine x T s b = z := by
    funext l
    by_cases h : z l = x l
    · simp [cubeLine,T,h]
    · simpa [cubeLine,T,h,diagonal] using ((mix l).resolve_left h).symm
  have eq := tight_face hk hd cover size x T s ⟨j,by simp [T,hj]⟩ i (by simp [T,hi])
    (start.symm ▸ hx) (stop.symm ▸ hz)
  exact hj (congrFun (stop.symm.trans (by rwa [← eq])) j)

private def wideParts (i : Fin d) :=
  (strictParts univ \ univ.image (fun l : Fin d => ({l} : Finset (Fin d)))).erase
    (univ.erase i)

private lemma wide_count (i : Fin d) : 2^d ≤ #(wideParts i) + d + 3 := by
  let F := univ.image (fun l : Fin d => ({l} : Finset (Fin d)))
  have small : #F ≤ d := card_image_le.trans (card_fin d).le
  have le := le_card_sdiff F (strictParts univ)
  rw [parts_card,card_fin] at le
  unfold wideParts
  change _ ≤ #((strictParts univ \ F).erase (univ.erase i)) + d + 3
  by_cases h : univ.erase i ∈ strictParts univ \ F
  · have := card_erase_add_one h
    omega
  · rw [erase_eq_of_notMem h]
    omega

private lemma wide_info {i : Fin d} {S : Finset (Fin d)} (hs : S ∈ wideParts i) :
    S ∈ strictParts univ ∧ 2 ≤ #S ∧ ∃ l, l ≠ i ∧ l ∉ S := by
  obtain ⟨ne,hs⟩ := mem_erase.mp hs
  obtain ⟨hs,miss⟩ := mem_sdiff.mp hs
  have ns := mem_erase.mp hs
  refine ⟨hs,?_,?_⟩
  · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ns.1)
    by_contra! lt
    obtain ⟨l,eq⟩ := card_eq_one.mp (show #S = 1 by omega)
    exact miss (mem_image.mpr ⟨l,mem_univ _,eq.symm⟩)
  · by_contra! all
    by_cases hi : i ∈ S
    · apply (mem_erase.mp ns.2).1
      exact eq_univ_of_forall (fun l => by by_cases h : l = i; exact h.symm ▸ hi; exact all l h)
    · apply ne
      ext l
      by_cases e : l = i
      · simp [e,hi]
      · simp [e,all l e]

private lemma wide_diff {i : Fin d} {S : Finset (Fin d)} (hs : S ∈ wideParts i) :
    ∃ l ∈ S, l ≠ i := by
  obtain ⟨l,hl,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i} : Finset _) < #S by rw [card_singleton]; exact (wide_info hs).2.1)
  exact ⟨l,hl,by simpa using out⟩

/-- Two different wide supports have a moving coordinate outside the
two axes whenever their replacements agree away from those axes. -/
private lemma wide_common {i j : Fin d} {S T : Finset (Fin d)}
    (hs : S ∈ wideParts i) (ht : T ∈ wideParts j) (ne : S ≠ T)
    (eq : ∀ l, l ≠ i → l ≠ j → (l ∈ S ↔ l ∈ T)) :
    ∃ l ∈ S, l ≠ i ∧ l ≠ j := by
  by_contra! small
  have left : S ⊆ {i,j} := by
    intro l hl
    by_cases h : l = i
    · simp [h]
    · simp [small l hl h]
  have right : T ⊆ {i,j} := by
    intro l hl
    by_cases h : l = i
    · simp [h]
    by_cases u : l = j
    · simp [u]
    exact (u (small l ((eq l h u).mpr hl) h)).elim
  have le : #({i,j} : Finset _) ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact ne ((eq_of_subset_of_card_le left (le.trans (wide_info hs).2.1)).trans
    (eq_of_subset_of_card_le right (le.trans (wide_info ht).2.1)).symm)

private lemma wide_separation (hk : 0 < k) (hd : 2 ≤ d) (cover : FaceCover A)
    (size : #A = k^(d-1)) {x z : Fin d → Fin k} (hx : x ∈ A) (hz : z ∈ A)
    {s : Fin d → Bool} {a : Fin k} (main : x = diagonal s a)
    {f : Finset (Fin d) → Fin d → Fin k}
    (info : ∀ S ∈ strictParts univ, f S ∈ C \ A ∧ (∀ i, f S i ≠ x i ↔ i ∈ S) ∧
        ∃ t, f S = cubeLine x S s t)
    {i j : Fin d} (ij : i ≠ j) {S T : Finset (Fin d)}
    (hs : S ∈ wideParts i) (ht : T ∈ wideParts j)
    (hsz : ∀ l, l ≠ i → z l = f S l) (htz : ∀ l, l ≠ j → z l = f T l) : False := by
  obtain ⟨hy,ms,b,ys⟩ := info S (wide_info hs).1
  obtain ⟨_,mt,c,yt⟩ := info T (wide_info ht).1
  have ne : S ≠ T := by
    intro e
    subst T
    have ez : z = f S := by
      funext l
      by_cases h : l = i
      · exact htz l (h ▸ ij)
      · exact hsz l h
    exact (mem_sdiff.mp hy).2 (ez ▸ hz)
  have eq (l) (li : l ≠ i) (lj : l ≠ j) : l ∈ S ↔ l ∈ T := by
    rw [← ms l,← mt l,← hsz l li,← htz l lj]
  obtain ⟨l,hl,li,lj⟩ := wide_common hs ht ne eq
  have bc := (hsz l li).symm.trans (htz l lj)
  rw [ys,yt] at bc
  have eb : b = c := by
    cases u : s l <;> simp [cubeLine,u,hl,(eq l li lj).mp hl] at bc
    · exact bc
    · simpa using congrArg Fin.rev bc
  subst c
  have mix (r) : z r = x r ∨ z r = diagonal s b r := by
    by_cases h : r = i
    · rw [htz r (h ▸ ij),yt]
      by_cases e : r ∈ T <;> simp [cubeLine,diagonal,e]
    · rw [hsz r h,ys]
      by_cases e : r ∈ S <;> simp [cubeLine,diagonal,e]
  obtain ⟨p,pi,out⟩ := (wide_info hs).2.2
  have same : z p = x p := (hsz p pi).trans (not_ne_iff.mp fun e => out ((ms p).mp e))
  exact no_mixture hk hd cover size hx hz main mix ⟨p,same⟩
    ⟨l,by rw [hsz l li]; exact (ms l).mpr hl⟩

private lemma balance_card (A C : Finset (Fin d → Fin k)) :
    #(C \ A) + #A = #(A \ C) + #C := by
  have total : #(A ∪ C) = #(A \ C) + #C := by
    rw [← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
  have balance : #(A ∪ C) = #(C \ A) + #A := by
    rw [union_comm,← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
  exact balance.symm.trans total

/-- Removing even one diagonal point forces many other removals.
Only tightness on the faces is required of the reference set. -/
theorem main_deletion_bound (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1)) {s : Fin d → Bool} {a : Fin k}
    (hx : diagonal s a ∈ A \ C) :
    d * (2^d - (d + 3 + (#C - #A))) + 1 ≤ #(A \ C) := by
  let x := diagonal s a
  obtain ⟨f,inj,info⟩ := through_deleted hk hd h cover size hx univ s a (fun _ _ => rfl)
  choose g gi fix using axis_replacements hk hd h cover size
  let W (i : Fin d) := (wideParts i).image f
  let D (i : Fin d) := (A \ C).filter fun z => g i z ∈ W i
  have matchAt (i) (z) (hz : z ∈ D i) :
      z ∈ A \ C ∧ ∃ S ∈ wideParts i, ∀ l, l ≠ i → z l = f S l := by
    obtain ⟨hz,hit⟩ := mem_filter.mp hz
    obtain ⟨S,hs,eq⟩ := mem_image.mp hit
    exact ⟨hz,S,hs,fun l hl => (fix i z hz).2 l hl |>.trans (congrFun eq.symm l)⟩
  have disj : (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint D := by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨hz,S,hs,es⟩ := matchAt i z hi
    obtain ⟨_,T,ht,et⟩ := matchAt j z hj
    exact wide_separation hk hd cover size (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1
      rfl info ij hs ht es et
  have sub : univ.biUnion D ⊆ (A \ C).erase x := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    obtain ⟨hz,S,hs,es⟩ := matchAt i z hi
    obtain ⟨l,hl,li⟩ := wide_diff hs
    refine mem_erase.mpr ⟨fun e => ?_,hz⟩
    exact ((info S (wide_info hs).1).2.1 l).mpr hl ((es l li).symm.trans (congrFun e l))
  have lower (i : Fin d) (_ : i ∈ univ) : 2^d - (d + 3 + (#C - #A)) ≤ #(D i) := by
    have wi : #(W i) = #(wideParts i) := card_image_of_injOn
      (inj.mono (fun _ h => (wide_info h).1))
    let G := (A \ C).image (g i)
    have gc : #G = #(A \ C) := card_image_of_injOn (gi i)
    have union : G ∪ W i ⊆ C \ A := by
      apply union_subset
      · exact image_subset_iff.mpr fun z hz => (fix i z hz).1
      · exact image_subset_iff.mpr fun S hs => (info S (wide_info hs).1).1
    have inter : G ∩ W i ⊆ (D i).image (g i) := by
      intro y hy
      obtain ⟨hg,hw⟩ := mem_inter.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hw⟩,rfl⟩
    have card : #(G ∩ W i) ≤ #(D i) := (card_le_card inter).trans card_image_le
    have := card_union_add_card_inter G (W i)
    have := card_le_card union
    have := balance_card A C
    have := wide_count i
    omega
  have le := card_le_card sub
  rw [card_biUnion disj] at le
  have total := (sum_le_sum lower).trans le
  rw [sum_const,card_fin,smul_eq_mul] at total
  have add : #((A \ C).erase x) + 1 = #(A \ C) := card_erase_add_one hx
  omega

private lemma many_directions (hd : 4 ≤ d) : 2*d ≤ 2^(d-1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.succ_sub_one,show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    omega

/-- Adding the off-diagonal replacements one coordinate hyperplane
at a time gives nearly three times the number of main diagonals. -/
theorem additive_distance_refined [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (even : Even k) (hk : 0 < k) (hd : 3 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (better : #C < k^(d-1) + (2^(d-1)-1)) :
    3*2^(d-1) ≤ #(C \ A) + d + 3 := by
  classical
  let B := (C \ A).filter fun y => ¬OnMain y
  have memB (y) : y ∈ B ↔ y ∈ C \ A ∧ ¬OnMain y := mem_filter
  have contain : A ⊆ (A ∪ C) \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_union_left _ hx,fun u => (mem_sdiff.mp ((memB x).mp u).1).2 hx⟩
  have combined : CubeCover ((A ∪ C) \ B) := by
    intro x S s hs
    by_cases all : S = univ
    · subst S
      obtain ⟨t,ht⟩ := h x univ s hs
      have eq : cubeLine x univ s t = diagonal s t := by funext i; simp [cubeLine,diagonal]
      refine ⟨_,mem_sdiff.mpr ⟨mem_union_right _ ht,fun bad =>
        ((memB _).mp bad).2 ?_⟩⟩
      rw [eq]
      exact diagonal_main _ _
    · have proper : ∃ j, j ∉ S := by
        by_contra! full
        exact all (by ext; simp [full])
      obtain ⟨t,ht⟩ := cover x S s hs proper
      exact ⟨t,contain ht⟩
  have large := additive_completion two few even hk (by omega) cover size level combined contain
  have sub : B ⊆ A ∪ C := fun y hy => mem_union_right _ (mem_sdiff.mp ((memB y).mp hy).1).1
  rw [card_sdiff_of_subset sub] at large
  have total : #(A ∪ C) = #(A \ C) + #C := by
    rw [← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
  have balance : #(A ∪ C) = #(C \ A) + #A := by
    rw [union_comm,← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
  have small : #B < #(A \ C) := by omega
  have pow : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  by_cases none : ∀ x ∈ A \ C, ¬OnMain x
  · have := off_main_count (by omega) B
      (off_main_family hk (by omega) h cover size B memB small none)
    omega
  push Not at none
  obtain ⟨x,hx,main⟩ := none
  obtain ⟨s,a,rfl⟩ := main_word (by omega) main
  by_cases high : 4 ≤ d
  · have count := main_deletion_bound hk (by omega) h cover size hx
    have factor := Nat.mul_le_mul_right (2^d - (d + 3 + (#C - #A))) high
    have := many_directions high
    have := cube_lower h (by omega) hk
    omega
  obtain ⟨f,inj,info⟩ := through_deleted hk (by omega) h cover size hx univ s a (fun _ _ => rfl)
  have le := card_le_card_of_injOn (s := strictParts univ) (t := C \ A)
    f (fun S hs => (info S hs).1) inj
  rw [parts_card,card_fin] at le
  have eq : d = 3 := by omega
  subst d
  omega

theorem additive_distance [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (even : Even k) (hk : 0 < k) (hd : 3 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (better : #C < k^(d-1) + (2^(d-1)-1)) :
    2^d-2 ≤ #(C \ A) ∧ 2^(d-1) ≤ #(A \ C) := by
  have le := additive_distance_refined two few even hk hd cover size level h better
  have pow : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have := balance_card A C
  by_cases high : 4 ≤ d
  · have := many_directions high
    omega
  have eq : d = 3 := by omega
  subst d
  omega

theorem eight_distance_refined [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 16) {A C : Finset (Fin 4 → Fin 8)} {g : Fin 4 → Fin 8 → K}
    (cover : FaceCover A) (size : #A = 512) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (better : #C ≤ 518) :
    17 ≤ #(C \ A) ∧ 529 - #C ≤ #(A \ C) := by
  have grow := additive_distance_refined two few (by decide) (by decide) (by decide)
    cover size level h (Nat.lt_succ_of_le better)
  have := balance_card A C
  omega

theorem eight_main_deletion {A C : Finset (Fin 4 → Fin 8)}
    (cover : FaceCover A) (size : #A = 512) (h : CubeCover C)
    {s : Fin 4 → Bool} {a : Fin 8} (hx : diagonal s a ∈ A \ C) :
    2085 - 4 * #C ≤ #(A \ C) := by
  have bound := main_deletion_bound (by decide) (by decide) h cover size hx
  have := cube_lower h (by decide) (by decide)
  omega

theorem eight_distance [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 16) {A C : Finset (Fin 4 → Fin 8)} {g : Fin 4 → Fin 8 → K}
    (cover : FaceCover A) (size : #A = 512) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (better : #C ≤ 518) :
    14 ≤ #(C \ A) ∧ 526 - #C ≤ #(A \ C) := by
  obtain ⟨grow,drop⟩ := eight_distance_refined two few cover size level h better
  omega

end MixedVanDerWaerden
