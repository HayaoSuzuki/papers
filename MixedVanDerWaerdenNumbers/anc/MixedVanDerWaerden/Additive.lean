module
public import MixedVanDerWaerden.FaceEight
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

open scoped Classical

private lemma additive_main_count [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) :
    2^(d-1) - 1 + #((C \ A).filter fun y => ¬OnMain y) ≤ #(C \ A) := by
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
  have eq : #(A ∪ C) = #(C \ A) + #A := by
    rw [union_comm,← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
  have le := card_le_card sub
  change _ + #B ≤ _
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
  have mainCount := additive_main_count two few even hk (by omega) cover size level h
  change 2^(d-1) - 1 + #B ≤ #(C \ A) at mainCount
  have balance := balance_card A C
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

/-! ### Counting all deletions which supply new diagonal hits -/

private def pairLabel (a : Fin k) := min a a.rev

private lemma label_rev (a : Fin k) : pairLabel a.rev = pairLabel a := by
  simp [pairLabel,min_comm]

private lemma label_eq (a b : Fin k) :
    pairLabel a = pairLabel b ↔ a = b ∨ a = b.rev := by
  constructor
  · unfold pairLabel
    rcases min_choice a a.rev with h | h <;> rcases min_choice b b.rev with u | u <;>
      rw [h,u] <;> intro eq
    · exact Or.inl eq
    · exact Or.inr eq
    · exact Or.inr (by simpa using congrArg Fin.rev eq)
    · exact Or.inl (by simpa using congrArg Fin.rev eq)
  · rintro (rfl|rfl)
    · rfl
    · exact label_rev _

private def sources (A C : Finset (Fin d → Fin k)) (j : Fin d) :=
  (A \ C).filter fun x => (∀ i l, i ≠ j → l ≠ j → pairLabel (x i) = pairLabel (x l)) ∧
    (∀ i, i ≠ j → pairLabel (x i) ≠ pairLabel (x j))

private lemma source_of_match {j : Fin d} {x y : Fin d → Fin k} (hx : x ∈ A \ C)
    (out : ¬OnMain x) (main : OnMain y) (off : ∀ i, i ≠ j → x i = y i) :
    x ∈ sources A C j := by
  have same (i l) (hi : i ≠ j) (hl : l ≠ j) : pairLabel (x i) = pairLabel (x l) := by
    rw [off i hi,off l hl]
    exact (label_eq _ _).mpr (main i l)
  refine mem_filter.mpr ⟨hx,same,?_⟩
  intro i hi eq
  apply out
  have all (l) : pairLabel (x l) = pairLabel (x j) := by
    by_cases hl : l = j
    · rw [hl]
    · exact (same l i hl hi).trans eq
  exact fun l r => (label_eq _ _).mp ((all l).trans (all r).symm)

/-- A fixed exceptional coordinate and one unchanged ordinary coordinate
identify the entire source, by uniqueness on a face line. -/
private lemma source_unique (hk : 0 < k) (hd : 2 ≤ d) (cover : FaceCover A)
    (size : #A = k^(d-1)) {i j : Fin d} (ij : i ≠ j) {x w : Fin d → Fin k}
    (hx : x ∈ sources A C j) (hw : w ∈ sources A C j)
    (ei : x i = w i) (ej : x j = w j) : x = w := by
  obtain ⟨hx,px,_⟩ := mem_filter.mp hx
  obtain ⟨hw,pw,_⟩ := mem_filter.mp hw
  let S := univ.filter fun l => x l ≠ w l
  let s := fun l => decide (x l = (x i).rev)
  have ne : ∀ l ∈ S, l ≠ j := fun l hl h => (mem_filter.mp hl).2 (by rwa [h])
  have pos (l) (hl : l ∈ S) : x l = diagonal s (x i) l := by
    rcases (label_eq _ _).mp (px l i (ne l hl) ij) with e|e
    · by_cases u : x l = (x i).rev <;> simp [diagonal,s,u]; assumption
    · simp [diagonal,s,e]
  have neg (l) (hl : l ∈ S) : w l = diagonal s (x i).rev l := by
    have p : pairLabel (w l) = pairLabel (x i) := by rw [ei]; exact pw l i (ne l hl) ij
    have diff := (mem_filter.mp hl).2
    have a := pos l hl
    rcases (label_eq _ _).mp p with e|e <;> cases b : s l <;>
      simp [diagonal,b] at a ⊢ <;> first | assumption | exact (diff (a.trans e.symm)).elim
  by_contra bad
  have moving : S.Nonempty := by
    obtain ⟨l,hl⟩ := Function.ne_iff.mp bad
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  have first : cubeLine x S s (x i) = x := by
    funext l
    by_cases hl : l ∈ S
    · simpa [cubeLine,hl,diagonal] using (pos l hl).symm
    · simp [cubeLine,hl]
  have second : cubeLine x S s (x i).rev = w := by
    funext l
    by_cases hl : l ∈ S
    · simpa [cubeLine,hl,diagonal] using (neg l hl).symm
    · have e : x l = w l := by simpa [S] using hl
      simp [cubeLine,hl,e]
  have eq := tight_face hk hd cover size x S s moving j (by simp [S,ej])
    (first.symm ▸ (mem_sdiff.mp hx).1) (second.symm ▸ (mem_sdiff.mp hw).1)
  exact bad (first.symm.trans (by rwa [eq]))

private def mismatches (A C : Finset (Fin d → Fin k)) (i : Fin d) (J : Finset (Fin d)) :=
  (C \ A).filter fun y => ∃ l ∈ J, pairLabel (y l) ≠ pairLabel (y i)

/-- At the first exceptional coordinate j we may change any nonempty
subset of the later coordinates, for every source at once. -/
private lemma mismatch_step (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1)) {i j : Fin d} (ij : i ≠ j)
    (J : Finset (Fin d)) (hi : i ∉ J) (hj : j ∉ J) :
    #(sources A C j) * (2^(d-1-(#J+1))-1) ≤
      #(mismatches A C i (insert j J) \ mismatches A C i J) := by
  classical
  let V := (univ : Finset (Fin d)).erase j
  let T := V \ insert i J
  let L := T.powerset.erase ∅
  have sub : insert i J ⊆ V := by
    intro l hl
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact hj ((mem_insert.mp hl).resolve_left ij.symm)
  have card : #T = d-1-(#J+1) := by
    rw [show T = V \ insert i J from rfl,card_sdiff_of_subset sub,card_insert_of_notMem hi]
    simp [V]
  have cl : #L = 2^(d-1-(#J+1))-1 := by
    rw [show L = T.powerset.erase ∅ from rfl,card_erase_of_mem (by simp),card_powerset,card]
  have data (x) (hx : x ∈ sources A C j) :
      ∃ f : Finset (Fin d) → Fin d → Fin k, ∀ S ∈ L,
      f S ∈ C \ A ∧ (∀ l, f S l ≠ x l ↔ l ∈ S) ∧
        (∀ l ∈ insert i J, f S l = x l) ∧ f S j = x j := by
    obtain ⟨hx,hx',_⟩ := mem_filter.mp hx
    let s := fun l => decide (x l = (x i).rev)
    have aligned (l) (hl : l ∈ V) : x l = diagonal s (x i) l := by
      have e := (label_eq _ _).mp (hx' l i (mem_erase.mp hl).1 ij)
      by_cases u : x l = (x i).rev
      · simp [diagonal,s,u]
      · simpa [diagonal,s,u] using e.resolve_right u
    obtain ⟨f,_,spec⟩ := through_deleted hk hd h cover size hx V s (x i) aligned
    refine ⟨f,fun S hs => ?_⟩
    obtain ⟨ne,hs⟩ := mem_erase.mp hs
    have st := mem_powerset.mp hs
    have mem : S ∈ strictParts V := by
      refine mem_erase.mpr ⟨ne,mem_erase.mpr ⟨?_,mem_powerset.mpr (st.trans sdiff_subset)⟩⟩
      rintro rfl
      exact (mem_sdiff.mp (st (sub (mem_insert_self i J)))).2 (mem_insert_self i J)
    obtain ⟨a,b,_⟩ := spec S mem
    refine ⟨a,b,fun l hl => not_ne_iff.mp (fun e => ?_),not_ne_iff.mp (fun e => ?_)⟩
    · exact (mem_sdiff.mp (st ((b l).mp e))).2 hl
    · exact (mem_erase.mp (mem_sdiff.mp (st ((b j).mp e))).1).1 rfl
  let _ : NeZero k := ⟨hk.ne'⟩
  choose! f spec using data
  let F (p : (Fin d → Fin k) × Finset (Fin d)) := f p.1 p.2
  rw [← cl,← card_product]
  apply card_le_card_of_injOn F
  · rintro ⟨x,S⟩ hp
    obtain ⟨hx,hs⟩ := mem_product.mp hp
    obtain ⟨a,_,fixed,last⟩ := spec x hx S hs
    obtain ⟨_,same,diff⟩ := mem_filter.mp hx
    change f x S ∈ _
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,j,mem_insert_self _ _,?_⟩,?_⟩
    · rw [last,fixed i (mem_insert_self i J)]
      exact (diff i ij).symm
    · intro bad
      obtain ⟨l,hl,ne⟩ := (mem_filter.mp bad).2
      rw [fixed l (mem_insert_of_mem hl),fixed i (mem_insert_self i J)] at ne
      exact ne (same l i (fun e => hj (e ▸ hl)) ij)
  · rintro ⟨x,S⟩ hp ⟨w,R⟩ hu eq
    obtain ⟨hx,hs⟩ := mem_product.mp hp
    obtain ⟨hw,hr⟩ := mem_product.mp hu
    obtain ⟨_,dx,fx,jx⟩ := spec x hx S hs
    obtain ⟨_,dw,fw,jw⟩ := spec w hw R hr
    change f x S = f w R at eq
    have e : x = w := source_unique hk hd cover size ij hx hw
      (by rw [← fx i (mem_insert_self i J),eq,fw i (mem_insert_self i J)])
      (by rw [← jx,eq,jw])
    subst w
    have : S = R := by ext l; rw [← dx,eq,dw]
    rw [this]

private lemma mismatch_bound (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1)) (q : ℕ)
    (many : ∀ j, q ≤ #(sources A C j)) :
    q * (2^(d-1) - d) ≤ #((C \ A).filter fun y => ¬OnMain y) := by
  classical
  let i : Fin d := ⟨0,by omega⟩
  let H := mismatches A C i
  have count (J : Finset (Fin d)) (hi : i ∉ J) :
      q * 2^(d-1) ≤ #(H J) + q * (2^(d-1-#J) + #J) := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert j J hj ih =>
      have ij : i ≠ j := fun e => hi (e ▸ mem_insert_self _ _)
      have ni : i ∉ J := fun u => hi (mem_insert_of_mem u)
      have inc := (Nat.mul_le_mul_right _ (many j)).trans (mismatch_step hk hd h cover size ij J ni hj)
      have sub : H J ⊆ H (insert j J) := by
        intro y hy
        obtain ⟨a,l,hl,ne⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨a,l,mem_insert_of_mem hl,ne⟩
      change _ ≤ #(H (insert j J) \ H J) at inc
      rw [card_sdiff_of_subset sub] at inc
      have le := card_le_card sub
      have lt : #J+1 ≤ d-1 := by
        have c := card_le_card (show insert j J ⊆ univ.erase i from fun l hl =>
          mem_erase.mpr ⟨fun e => hi (e ▸ hl),mem_univ _⟩)
        simpa [hj] using c
      have pow : 2^(d-1-#J) = 2^(d-1-(#J+1)) * 2 := by
        rw [← pow_succ,show d-1-(#J+1)+1 = d-1-#J by omega]
      have prev := ih ni
      rw [pow,Nat.mul_add,← Nat.mul_assoc] at prev
      rw [Nat.mul_sub,Nat.mul_one] at inc
      rw [card_insert_of_notMem hj,Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega
  have sub : H (univ.erase i) ⊆ (C \ A).filter fun y => ¬OnMain y := by
    intro y hy
    obtain ⟨a,l,_,ne⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨a,fun main => ne ((label_eq _ _).mpr (main l i))⟩
  have le := card_le_card sub
  have bound := count (univ.erase i) (by simp)
  have card : #(univ.erase i) = d-1 := by simp
  rw [card,Nat.sub_self,pow_zero,show 1+(d-1) = d by omega] at bound
  rw [Nat.mul_sub]
  omega

private lemma sources_account (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1)) (j : Fin d) :
    #(A \ C) ≤ #(sources A C j) + #((C \ A).filter fun y => ¬OnMain y) +
      #((A \ C).filter OnMain) := by
  obtain ⟨f,inj,fix⟩ := axis_replacements hk hd h cover size j
  let W := (A \ C).filter fun x => ¬OnMain x
  have sub : (W \ sources A C j).image f ⊆ (C \ A).filter fun y => ¬OnMain y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,out⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(fix x hx).1,fun m => out (source_of_match hx hm m (fix x hx).2)⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (inj.mono (fun _ hm => (mem_filter.mp (mem_sdiff.mp hm).1).1))] at le
  change #(W \ sources A C j) ≤ _ at le
  have split : #((A \ C).filter OnMain) + #W = #(A \ C) :=
    card_filter_add_card_filter_not _
  have wide : #W ≤ #(W \ sources A C j) + #(sources A C j) := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    rw [sdiff_union_self_eq_union]
    exact subset_union_left
  omega

private lemma sources_retained (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1))
    (none : ∀ s a, diagonal s a ∈ A → diagonal s a ∈ C)
    (j : Fin d) :
    #(A \ C) ≤ #(sources A C j) + #((C \ A).filter fun y => ¬OnMain y) := by
  have le := sources_account hk hd h cover size j
  have empty : (A \ C).filter OnMain = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx hm
    obtain ⟨s,a,rfl⟩ := main_word (by omega) hm
    exact (mem_sdiff.mp hx).2 (none _ _ (mem_sdiff.mp hx).1)
  simpa [empty] using le

/-- If diagonal hits are removed, one more diagonal can lose its
contribution on axis j, obtained by reversing that coordinate. -/
private lemma sources_any [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (j : Fin d) :
    2^(d-1) - 2 - (#C - #A) ≤ #(sources A C j) := by
  obtain ⟨f,inj,fix⟩ := axis_replacements hk hd h cover size j
  obtain ⟨t,hit,_⟩ := diagonal_choice h (by omega) hk
  let pick (s) := diagonal s (t s)
  let V := ((C \ A) \ (A \ C).image f) ∪ (sources A C j).image f
  let turn (s : Fin d → Bool) (l : Fin d) := if l = j then !(s l) else s l
  have other (s) (out : pick s ∉ V) (na : pick s ∉ A) :
      diagonal (turn s) (t s) ∈ A := by
    have mem : pick s ∈ (A \ C).image f := by
      by_contra bad
      exact out (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hit s,na⟩,bad⟩))
    obtain ⟨x,hx,eq⟩ := mem_image.mp mem
    have off (l) (hl : l ≠ j) : x l = pick s l := ((fix x hx).2 l hl).trans (congrFun eq l)
    have main : OnMain x := by
      by_contra bad
      exact out (mem_union_right _ (mem_image.mpr ⟨x,source_of_match hx bad
        (diagonal_main s (t s)) off,eq⟩))
    have diff : x j ≠ pick s j := by
      intro bad
      have e : x = pick s := by
        funext l
        by_cases hl : l = j
        · rwa [hl]
        · exact off l hl
      exact na (e ▸ (mem_sdiff.mp hx).1)
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show #({j} : Finset (Fin d)) < #(univ : Finset (Fin d)) by simp; omega)
    have flip : x j = (pick s j).rev := by
      apply ((label_eq _ _).mp ?_).resolve_left diff
      calc
        pairLabel (x j) = pairLabel (x i) := (label_eq _ _).mpr (main j i)
        _ = pairLabel (pick s i) := by rw [off i (by simpa using hi)]
        _ = pairLabel (pick s j) := (label_eq _ _).mpr (diagonal_main s (t s) i j)
    have e : diagonal (turn s) (t s) = x := by
      funext l
      by_cases hl : l = j
      · subst l
        rw [flip]
        cases u : s j <;> simp [turn,pick,diagonal,u]
      · rw [off l hl]
        simp [turn,pick,diagonal,hl]
    rw [e]
    exact (mem_sdiff.mp hx).1
  have unique {s w : Fin d → Bool} (same : s j = w j) {a b : Fin k}
      (hs : diagonal s a ∈ A) (hw : diagonal w b ∈ A) : s = w := by
    apply separated_signs two even hk hd cover size level j same a
    rw [(level _).mp hs,additive_diagonal_constant two few hk hd cover size level w a b,
      (level _).mp hw]
  let code (s) : Option (Option ↥V) :=
    if hv : pick s ∈ V then some (some ⟨_,hv⟩) else if pick s ∈ A then none else some none
  have mono : Injective (fun s => (s j,code s)) := by
    intro s w e
    obtain ⟨same,eq⟩ : s j = w j ∧ code s = code w := Prod.mk.inj e
    unfold code at eq
    split at eq <;> split at eq
    · have he : pick s = pick w := congrArg Subtype.val (Option.some.inj (Option.some.inj eq))
      apply separated_signs two even hk hd cover size level j same (t s)
      rw [additive_diagonal_constant two few hk hd cover size level w (t s) (t w)]
      exact congrArg (cubeSum g) he
    · split at eq <;> simp at eq
    · split at eq
      · contradiction
      · split at eq
        · exact unique same (by assumption : pick s ∈ A) (by assumption : pick w ∈ A)
        · contradiction
    · split at eq
      · simp at eq
      · split at eq
        · contradiction
        · rename_i ns as nw aw
          have e := unique (s := turn s) (w := turn w) (by simp [turn,same])
            (other s ns as) (other w nw aw)
          funext l
          have ee := congrFun e l
          by_cases u : l = j
          · rwa [u]
          · simpa [turn,u] using ee
  have bound := Fintype.card_le_of_injective _ mono
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_option,Fintype.card_coe] at bound
  have sub : (A \ C).image f ⊆ C \ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (fix x hx).1
  have le : #V ≤ #((C \ A) \ (A \ C).image f) + #(sources A C j) :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [card_sdiff_of_subset sub,card_image_of_injOn inj] at le
  have pow : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have := balance_card A C
  omega

/-- A saving of q points over the additive completion forces at least
(q−1)(M−d) additions off the main diagonals, where M = 2^(d−1). -/
theorem additive_distance_product [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) :
    2^(d-1) - 1 + (2^(d-1) - 2 - (#C - #A)) * (2^(d-1) - d) ≤ #(C \ A) := by
  have le := mismatch_bound hk hd h cover size _ (sources_any two few even hk hd cover size level h)
  exact (Nat.add_le_add_left le _).trans (additive_main_count two few even hk hd cover size level h)

/-- If every original main-diagonal hit is retained, all q savings count. -/
theorem additive_distance_retained [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (keep : ∀ s a, diagonal s a ∈ A → diagonal s a ∈ C) :
    2^(d-1) - 1 + (2^(d-1) - 1 - (#C - #A)) * (2^(d-1) - d) ≤ #(C \ A) := by
  have hits := additive_main_count two few even hk hd cover size level h
  refine le_trans (Nat.add_le_add_left (mismatch_bound hk hd h cover size _ ?_) _) hits
  intro j
  have := sources_retained hk hd h cover size keep j
  have := balance_card A C
  omega

/-- Uniform distance in the four-dimensional cube of side eight. -/
theorem eight_distance_product [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 16) {A C : Finset (Fin 4 → Fin 8)} {g : Fin 4 → Fin 8 → K}
    (cover : FaceCover A) (size : #A = 512) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (better : #C ≤ 518) :
    17 ≤ #(C \ A) ∧ max (529 - #C) (5 * (519 - #C)) ≤ #(A \ C) := by
  obtain ⟨a,b⟩ := eight_distance_refined two few cover size level h better
  refine ⟨a,max_le b ?_⟩
  by_cases keep : ∀ s t, diagonal s t ∈ A → diagonal s t ∈ C
  · have bound := additive_distance_retained two few (by decide) (by decide) (by decide)
      cover size level h keep
    have := balance_card A C
    have := cube_lower h (by decide) (by decide)
    omega
  push Not at keep
  obtain ⟨s,t,ha,hc⟩ := keep
  have bound := eight_main_deletion cover size h (mem_sdiff.mpr ⟨ha,hc⟩)
  have := cube_lower h (by decide) (by decide)
  omega

private lemma three_times_dim (hd : 5 ≤ d) : 3*d ≤ 2^(d-1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.succ_sub_one,show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    omega

/-- At most half a side length in surplus forces at least k²/4 deletions
at the first jump, uniformly over the reference level. -/
theorem dyadic_distance_quadratic [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (hd : 5 ≤ d) (side : k = 2^(d-1))
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (small : 2 * (#C - #A) ≤ k) :
    k^2 ≤ 4 * #(A \ C) := by
  have ev : Even k := side.symm ▸ (even_two.pow_of_ne_zero (by omega : d-1 ≠ 0))
  have dim := three_times_dim hd
  have big : 16 ≤ k := by
    rw [side]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ d-1)
  have bound := additive_distance_product two few ev (by omega) (by omega) cover size level h
  rw [← side] at bound
  have a : 3*k ≤ 8*(k-2-(#C - #A)) := by omega
  have b : 2*k ≤ 3*(k-d) := by omega
  have mul := Nat.mul_le_mul a b
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 8] at mul
  have := balance_card A C
  rw [sq]
  omega

/-- The numerical product bound at side sixteen. -/
theorem sixteen_distance_product [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 32) {A C : Finset (Fin 5 → Fin 16)} {g : Fin 5 → Fin 16 → K}
    (cover : FaceCover A) (size : #A = 65536) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (small : #C ≤ 65544) :
    81 ≤ #(C \ A) ∧ 73 ≤ #(A \ C) := by
  have bound := additive_distance_product two few (by decide) (by decide) (by decide)
    cover size level h
  have := balance_card A C
  omega

/-! ### Distance from an arbitrary minimum cover of the faces -/

/-- Each main diagonal missed by A costs a point. Even without additivity,
at most k/2 of the diagonals can meet A. -/
private lemma face_main_count (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (h : CubeCover C) :
    2^(d-1) - k/2 + #((C \ A).filter fun y => ¬OnMain y) ≤ #(C \ A) := by
  let W := (C \ A).filter OnMain
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨f,hf,flip⟩ := diagonal_choice h (by omega) hk
  let pick (s) := diagonal s (f s)
  let code (s) : Fin k ⊕ (Bool × ↥W) :=
    if ha : pick s ∈ A then Sum.inl (f s) else
      Sum.inr (s j,⟨_,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hf s,ha⟩,diagonal_main _ _⟩⟩)
  have inj : Injective code := by
    intro s w eq
    unfold code at eq
    split at eq <;> split at eq
    · rename_i hs hw
      have e := Sum.inl.inj eq
      by_contra ne
      have common : ∃ i, s i = w i := by
        by_contra! diff
        have u : w = flipSigns s := by
          funext i
          have := diff i
          cases a : s i <;> cases b : w i <;> simp_all [flipSigns]
        rw [u,flip] at e
        exact reflection_free even _ e.symm
      obtain ⟨i,hi⟩ := common
      obtain ⟨nonempty,start,stop⟩ := join_signs ne (f s)
      have mem : diagonal w (f s) ∈ A := by rw [e]; exact hw
      exact reflection_free even _ (tight_face hk hd cover size _ _ _ nonempty i
        (by simp [hi]) (stop.symm ▸ mem) (start.symm ▸ hs))
    · contradiction
    · contradiction
    · obtain ⟨same,eq⟩ := Prod.mk.inj (Sum.inr.inj eq)
      have p : diagonal s (f s) = diagonal w (f w) := congrArg Subtype.val eq
      have e : f s = f w := by
        have u := congrFun p j
        cases a : w j <;> simpa [diagonal,same,a] using u
      rw [← e] at p
      funext i
      have v := congrFun p i
      cases a : s i <;> cases b : w i <;>
        simp [diagonal,a,b,reflection_free even,(reflection_free even (f s)).symm] at v ⊢
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_coe] at bound
  have pow : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have split : #W + #((C \ A).filter fun y => ¬OnMain y) = #(C \ A) :=
    card_filter_add_card_filter_not _
  omega

/-- Deletions on main diagonals have disjoint families of replacements
if the same coordinate is kept fixed throughout. -/
private lemma deleted_families (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1)) :
    #((A \ C).filter OnMain) * (2^(d-1) - 1) ≤ #(C \ A) := by
  let i : Fin d := ⟨0,by omega⟩
  let W := (A \ C).filter OnMain
  let L := (univ.erase i).powerset.erase ∅
  have cl : #L = 2^(d-1)-1 := by
    unfold L
    rw [card_erase_of_mem (by simp),card_powerset]
    simp
  have data (x) (hx : x ∈ W) :
      ∃ f : Finset (Fin d) → Fin d → Fin k, ∀ S ∈ L,
        f S ∈ C \ A ∧ f S i = x i ∧ ∀ l, f S l ≠ x l ↔ l ∈ S := by
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    obtain ⟨s,a,rfl⟩ := main_word (by omega) hm
    obtain ⟨f,_,info⟩ := through_deleted hk hd h cover size hx univ s a (fun _ _ => rfl)
    refine ⟨f,fun S hs => ?_⟩
    obtain ⟨ne,hs⟩ := mem_erase.mp hs
    have fix : i ∉ S := fun hi => (mem_erase.mp (mem_powerset.mp hs hi)).1 rfl
    have mem : S ∈ strictParts univ := by
      have left : S ≠ univ := by rintro rfl; exact fix (mem_univ _)
      simp [strictParts,left,ne]
    obtain ⟨a,b,_⟩ := info S mem
    exact ⟨a,not_ne_iff.mp (fun e => fix ((b i).mp e)),b⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  choose! f spec using data
  rw [← cl,← card_product]
  apply card_le_card_of_injOn (fun p => f p.1 p.2)
  · rintro ⟨x,S⟩ hp
    exact (spec x (mem_product.mp hp).1 S (mem_product.mp hp).2).1
  · rintro ⟨x,S⟩ hp ⟨w,T⟩ hu eq
    obtain ⟨hx,hs⟩ := mem_product.mp hp
    obtain ⟨hw,ht⟩ := mem_product.mp hu
    change x ∈ W at hx
    change w ∈ W at hw
    obtain ⟨_,fx,dx⟩ := spec x hx S hs
    obtain ⟨_,fw,dw⟩ := spec w hw T ht
    change f x S = f w T at eq
    have same : w i = x i := by rw [← fx,eq,fw]
    have e : x = w := by
      by_contra bad
      obtain ⟨s,a,ex⟩ := main_word (by omega) (mem_filter.mp hx).2
      refine no_mixture hk hd cover size (mem_sdiff.mp (mem_filter.mp hx).1).1
        (mem_sdiff.mp (mem_filter.mp hw).1).1 (b := a.rev) ex ?_ ⟨i,same⟩
        (Function.ne_iff.mp (Ne.symm bad))
      intro l
      have e := (label_eq _ _).mp (show pairLabel (w l) = pairLabel (x l) by
        rw [(label_eq _ _).mpr ((mem_filter.mp hw).2 l i),same]
        exact (label_eq _ _).mpr ((mem_filter.mp hx).2 i l))
      refine e.imp_right fun u => ?_
      rw [u,ex]
      cases b : s l <;> simp [diagonal,b]
    subst w
    have : S = T := by ext l; rw [← dx,eq,dw]
    rw [this]


/-- Even for nonadditive minimum covers of the faces, a saving below
M − k/2 forces many deletions, where M = 2^(d−1). -/
theorem face_distance_product (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (h : CubeCover C) :
    let P := 2^(d-1) - k/2
    let E := #C - #A
    P + (P - E) * (2^(d-1) - d) ≤ 2 * #(C \ A) := by
  let P := 2^(d-1) - k/2
  let E := #C - #A
  let T := #((A \ C).filter OnMain)
  let L := 2^(d-1) - d
  have main := face_main_count even hk hd cover size h
  have bal := balance_card A C
  have lost : T * L ≤ #(C \ A) :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by omega : 1 ≤ d) _)).trans
      (deleted_families hk hd h cover size)
  have src (j) : P - E - T ≤ #(sources A C j) := by
    have := sources_account hk hd h cover size j
    unfold P E T
    omega
  have le := mismatch_bound hk hd h cover size _ src
  have both : P + (P-E-T)*L ≤ #(C \ A) := (Nat.add_le_add_left le P).trans main
  have sum := Nat.mul_le_mul_right L (show P-E ≤ P-E-T + T by omega)
  rw [Nat.add_mul] at sum
  change P + (P-E)*L ≤ _
  omega

/-- At the first jump a surplus of at most k/4 requires at least k²/16
deletions from every minimum face cover. -/
theorem dyadic_face_distance (hd : 4 ≤ d) (side : k = 2^(d-1))
    (cover : FaceCover A) (size : #A = k^(d-1)) (h : CubeCover C)
    (small : 4 * (#C - #A) ≤ k) :
    k^2 ≤ 16 * #(A \ C) := by
  have ev : Even k := side.symm ▸ (even_two.pow_of_ne_zero (by omega : d-1 ≠ 0))
  have dim := many_directions hd
  have hk : 0 < k := by omega
  have le := face_distance_product ev hk (by omega) cover size h
  dsimp only at le
  rw [← side] at le
  have a : k ≤ 4*(k - k/2 - (#C - #A)) := by omega
  have b : k ≤ 2*(k-d) := by omega
  have mul := Nat.mul_le_mul a b
  rw [Nat.mul_mul_mul_comm 4] at mul
  have := balance_card A C
  rw [sq]
  omega


/-- The alternative to deleting a main-diagonal hit can be stronger
than the uniform estimate when the surplus is close to M − k/2. -/
theorem face_distance_cases (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (h : CubeCover C)
    (small : #C - #A < 2^(d-1) - k/2) :
    let q := 2^(d-1) - k/2 - (#C - #A)
    max (q + (2^d - d - 2)) (q + q*(2^(d-1)-d)) ≤ #(A \ C) ∨
      1 + d*(2^d - (d + 3 + (#C - #A))) ≤ #(A \ C) := by
  by_cases none : ∀ x ∈ A \ C, ¬OnMain x
  · left
    let B := (C \ A).filter fun y => ¬OnMain y
    have main := face_main_count even hk hd cover size h
    change _ + #B ≤ _ at main
    have bal := balance_card A C
    have less : #B < #(A \ C) := by omega
    have count := off_main_count hd B (off_main_family hk hd h cover size B
      (fun _ => mem_filter) less none)
    have keep (s a) (hx : diagonal s a ∈ A) : diagonal s a ∈ C := by
      by_contra bad
      exact none _ (mem_sdiff.mpr ⟨hx,bad⟩) (diagonal_main s a)
    have src (j) : 2^(d-1) - k/2 - (#C - #A) ≤ #(sources A C j) := by
      have le := sources_retained hk hd h cover size keep j
      change _ ≤ _ + #B at le
      omega
    have le := mismatch_bound hk hd h cover size _ src
    change _ ≤ #B at le
    omega
  · right
    push Not at none
    obtain ⟨x,hx,main⟩ := none
    obtain ⟨s,a,rfl⟩ := main_word (by omega) main
    rw [Nat.add_comm]
    exact main_deletion_bound hk hd h cover size hx

/-! ### All minimum face covers at side eight -/

private lemma eight_main_count {A C : Finset (Fin 4 → Fin 8)}
    (cover : FaceCover A) (size : #A = 512) (h : CubeCover C) :
    7 + #((C \ A).filter fun y => ¬OnMain y) ≤ #(C \ A) := by
  let W := (C \ A).filter OnMain
  obtain ⟨s,_,unique⟩ := Eight.unique_diagonal cover size
  obtain ⟨f,hf,_⟩ := diagonal_choice h (by decide) (by decide)
  let pick (w) := diagonal w (f w)
  let code (w) : Option ↥W :=
    if ha : pick w ∈ A then none else some ⟨_,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hf w,ha⟩,diagonal_main _ _⟩⟩
  have inj : Injective (fun w => (w 0,code w)) := by
    intro w v e
    obtain ⟨same,eq⟩ : w 0 = v 0 ∧ code w = code v := Prod.mk.inj e
    unfold code at eq
    split at eq <;> split at eq
    · rename_i hw hv
      have aw := unique w (f w) hw
      have av := unique v (f v) hv
      rcases aw with rfl|rfl <;> rcases av with rfl|rfl <;> simp [flipSigns] at same ⊢
    · contradiction
    · contradiction
    · have p : diagonal w (f w) = diagonal v (f v) := congrArg Subtype.val (Option.some.inj eq)
      have e : f w = f v := by
        have u := congrFun p 0
        cases b : v 0 <;> simpa [diagonal,same,b] using u
      rw [← e] at p
      funext i
      have u := congrFun p i
      have free := reflection_free (by decide : Even 8) (f w)
      cases a : w i <;> cases b : v i <;> simp [diagonal,a,b,free,free.symm] at u ⊢
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_option,Fintype.card_coe] at bound
  have split : #W + #((C \ A).filter fun y => ¬OnMain y) = #(C \ A) :=
    card_filter_add_card_filter_not _
  omega

/-- Every minimum cover of the faces needs exactly seven additional
points for a completion by inclusion. -/
theorem eight_face_completion {A : Finset (Fin 4 → Fin 8)}
    (cover : FaceCover A) (size : #A = 512) :
    IsLeast {n : ℕ | ∃ C, CubeCover C ∧ A ⊆ C ∧ #C = n} 519 := by
  have lower (C) (h : CubeCover C) (sub : A ⊆ C) : 519 ≤ #C := by
    have bound := eight_main_count cover size h
    rw [card_sdiff_of_subset sub] at bound
    omega
  refine ⟨?_,?_⟩
  · obtain ⟨s,full,_⟩ := Eight.unique_diagonal cover size
    let V := univ.filter fun w : Fin 4 → Bool => w 0 = s 0
    let U := (V.erase s).image fun w => diagonal w (0 : Fin 8)
    have card : #V = 8 := by
      unfold V
      cases b : s 0 <;> decide +kernel
    have small : #(A ∪ U) ≤ 519 := by
      have le : #U ≤ #(V.erase s) := card_image_le
      rw [card_erase_of_mem (show s ∈ V by simp [V]),card] at le
      have := card_union_le A U
      omega
    have hit (w) (same : w 0 = s 0) : diagonal w (0 : Fin 8) ∈ A ∪ U := by
      by_cases e : w = s
      · exact mem_union_left _ (e.symm ▸ full 0)
      · exact mem_union_right _ (mem_image.mpr
          ⟨w,mem_erase.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,same⟩⟩,rfl⟩)
    have h : CubeCover (A ∪ U) := by
      intro x S w hs
      by_cases all : S = univ
      · subst S
        have eq (a) : cubeLine x univ w a = diagonal w a := by funext i; simp [cubeLine,diagonal]
        by_cases same : w 0 = s 0
        · exact ⟨0,(eq 0).symm ▸ hit w same⟩
        have opp : flipSigns w 0 = s 0 := by
          cases a : w 0 <;> cases b : s 0 <;> simp_all [flipSigns]
        have turn : diagonal w (Fin.rev (0 : Fin 8)) = diagonal (flipSigns w) 0 := by
          funext i
          cases u : w i <;> simp [diagonal,flipSigns,u]
        exact ⟨_,((eq _).trans turn).symm ▸ hit _ opp⟩
      · have proper : ∃ i, i ∉ S := by
          by_contra! fail
          exact all (by ext; simp [fail])
        obtain ⟨t,ht⟩ := cover x S w hs proper
        exact ⟨t,mem_union_left _ ht⟩
    exact ⟨_,h,subset_union_left,le_antisymm small (lower _ h subset_union_left)⟩
  · rintro _ ⟨C,h,sub,rfl⟩
    exact lower C h sub

/-- No additivity hypothesis is needed at side eight. -/
theorem eight_face_distance_product {A C : Finset (Fin 4 → Fin 8)}
    (cover : FaceCover A) (size : #A = 512) (h : CubeCover C) (better : #C ≤ 518) :
    17 ≤ #(C \ A) ∧ max (529 - #C) (5 * (519 - #C)) ≤ #(A \ C) := by
  let B := (C \ A).filter fun y => ¬OnMain y
  have main := eight_main_count cover size h
  change 7 + #B ≤ _ at main
  have bal := balance_card A C
  have base := cube_lower h (by decide) (by decide)
  by_cases none : ∀ x ∈ A \ C, ¬OnMain x
  · have less : #B < #(A \ C) := by omega
    have count := off_main_count (by decide) B (off_main_family (by decide) (by decide)
      h cover size B (fun _ => mem_filter) less none)
    have keep (s a) (hx : diagonal s a ∈ A) : diagonal s a ∈ C := by
      by_contra bad
      exact none _ (mem_sdiff.mpr ⟨hx,bad⟩) (diagonal_main s a)
    have src (j) : 519 - #C ≤ #(sources A C j) := by
      have le := sources_retained (by decide) (by decide) h cover size keep j
      change _ ≤ _ + #B at le
      omega
    have le := mismatch_bound (by decide) (by decide) h cover size _ src
    change _ ≤ #B at le
    omega
  push Not at none
  obtain ⟨x,hx,hm⟩ := none
  obtain ⟨s,a,rfl⟩ := main_word (by decide) hm
  have bound := eight_main_deletion cover size h hx
  omega

theorem eight_face_distance {A C : Finset (Fin 4 → Fin 8)}
    (cover : FaceCover A) (size : #A = 512) (h : CubeCover C) (small : #C ≤ 515) :
    11 ≤ #(A \ C) := by
  have := eight_face_distance_product cover size h (by omega)
  omega

theorem sixteen_face_distance {A C : Finset (Fin 5 → Fin 16)}
    (cover : FaceCover A) (size : #A = 65536) (h : CubeCover C) (small : #C ≤ 65540) :
    48 ≤ #(A \ C) := by
  have := face_distance_cases (by decide) (by decide) (by decide) cover size h (by omega)
  dsimp only at this
  omega

end MixedVanDerWaerden
