module
public import MixedVanDerWaerden.Defect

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
    ∃ Y ⊆ C \ A, #Y = 2^#V - 2 ∧ ∀ y ∈ Y,
      (∀ i, i ∉ V → y i = x i) ∧ (∃ i ∈ V, y i = x i) := by
  obtain ⟨xa,xc⟩ := mem_sdiff.mp hx
  have hit (S) (hs : S ∈ strictParts V) :
      ∃ y ∈ C \ A, (univ.filter fun i => y i ≠ x i) = S := by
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
      j hj ha (start.symm ▸ xa))⟩,?_⟩
    ext i
    by_cases hi : i ∈ S
    · have rev : t.rev ≠ a.rev := by
        intro e
        exact diff (by simpa using congrArg Fin.rev e)
      cases e : s i <;> simp [cubeLine,hi,aligned i (sub hi),diagonal,e,diff,rev]
    · simp [cubeLine,hi]
  let _ : NeZero k := ⟨hk.ne'⟩
  choose! g hg he using hit
  have inj : Set.InjOn g ↑(strictParts V) := by
    intro S hS T hT eq
    rw [← he S hS,eq,he T hT]
  refine ⟨(strictParts V).image g,image_subset_iff.mpr hg,?_,?_⟩
  · rw [card_image_of_injOn inj,parts_card]
  · intro y hy
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hy
    obtain ⟨ne,sub⟩ := mem_erase.mp (mem_erase.mp hs).2
    have sv := mem_powerset.mp sub
    have same (i) (hi : i ∉ S) : g S i = x i := by
      by_contra e
      exact hi ((he S hs) ▸ (mem_filter.mpr ⟨mem_univ i,e⟩))
    obtain ⟨i,hi,ni⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sv,ne⟩)
    exact ⟨fun l hl => same l (fun hl' => hl (sv hl')),i,hi,same i ni⟩


private lemma axis_gap (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1)) (B : Finset (Fin d → Fin k))
    (small : #B < #(A \ C)) (j : Fin d) :
    ∃ x ∈ A \ C, ∃ y ∈ C \ A, y ∉ B ∧ ∀ i, i ≠ j → x i = y i := by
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
  have larger : #B < #((A \ C).image g) := by rwa [card_image_of_injOn inj]
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card larger
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  refine ⟨x,hx,_,mem_sdiff.mpr ⟨ht x,?_⟩,out,fix x⟩
  intro bad
  have e := unique _ _ (mem_sdiff.mp hx).1 bad (fix x)
  exact (mem_sdiff.mp hx).2 (e.symm ▸ ht x)

private lemma off_main_replacements (hk : 0 < k) (hd : 2 ≤ d) (h : CubeCover C)
    (cover : FaceCover A) (size : #A = k^(d-1))
    (B : Finset (Fin d → Fin k)) (memB : ∀ y, y ∈ B ↔ y ∈ C \ A ∧ ¬OnMain y)
    (small : #B < #(A \ C)) (few : #(C \ A) < 2^d-2) (j : Fin d) :
    ∃ Y ⊆ B, #Y = 2^(d-1)-2 ∧ ∃ t, ∀ u ∈ Y, u j = t := by
  obtain ⟨x,hx,y,hy,out,fix⟩ := axis_gap hk hd h cover size B small j
  have main : OnMain y := by
    by_contra no
    exact out ((memB y).mpr ⟨hy,no⟩)
  have non : ¬ OnMain x := by
    intro yes
    obtain ⟨s,a,e⟩ := main_word (by omega) yes
    obtain ⟨Y,sub,card,_⟩ := through_deleted hk hd h cover size hx univ s a
      (fun i _ => congrFun e i)
    rw [card_fin] at card
    exact (Nat.not_le.mpr few) (card.symm.le.trans (card_le_card sub))
  obtain ⟨s,a,e⟩ := main_word (by omega) main
  obtain ⟨Y,sub,card,info⟩ := through_deleted hk hd h cover size hx (univ.erase j) s a
    (fun i hi => (fix i (mem_erase.mp hi).1).trans (congrFun e i))
  rw [card_erase_of_mem (mem_univ _),card_fin] at card
  have same (u) (hu : u ∈ Y) : u j = x j := (info u hu).1 j (by simp)
  refine ⟨Y,?_,card,x j,same⟩
  intro u hu
  obtain ⟨l,hl,eq⟩ := (info u hu).2
  refine (memB _).mpr ⟨sub hu,fun yes =>
    non (main_glue main yes l (eq.trans (fix _ (mem_erase.mp hl).1)) ?_)⟩
  intro i
  by_cases hi : i = j
  · right; rw [hi,same u hu]
  · exact Or.inl (fix _ hi)


/-- A strict improvement requires two new points per originally missed
diagonal in total. The new cover need not be additive. -/
theorem additive_distance [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 2^d) (even : Even k) (hk : 0 < k) (hd : 3 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (better : #C < k^(d-1) + (2^(d-1)-1)) :
    2^d-2 ≤ #(C \ A) ∧ 2^(d-1) ≤ #(A \ C) := by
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
  suffices grow : 2^d-2 ≤ #(C \ A) from ⟨grow,by omega⟩
  by_contra! bound
  have many : 4 ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ d-1 by omega)
  have fixed (j : Fin d) : 2^(d-1)-2 ≤ #B ∧ ∃ t, ∀ y ∈ B, y j = t := by
    obtain ⟨Y,sy,card,eq⟩ := off_main_replacements hk (by omega) h cover size B memB
      small bound j
    have e := eq_of_subset_of_card_le sy (by omega)
    exact ⟨card.symm.le.trans (card_le_card sy),e ▸ eq⟩
  have tiny : #B ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    funext j
    obtain ⟨t,ht⟩ := (fixed j).2
    exact (ht x hx).trans (ht y hy).symm)
  have := (fixed ⟨0,by omega⟩).1
  omega

theorem eight_distance [Fintype K] (two : ∀ v : K, v + v = 0)
    (few : Fintype.card K < 16) {A C : Finset (Fin 4 → Fin 8)} {g : Fin 4 → Fin 8 → K}
    (cover : FaceCover A) (size : #A = 512) (level : ∀ x, x ∈ A ↔ cubeSum g x = z)
    (h : CubeCover C) (better : #C ≤ 518) :
    14 ≤ #(C \ A) ∧ 526 - #C ≤ #(A \ C) := by
  have grow := (additive_distance two few (by decide) (by decide) (by decide)
    cover size level h (Nat.lt_succ_of_le better)).1
  change 14 ≤ #(C \ A) at grow
  have total : #(A ∪ C) = #(A \ C) + #C := by
    rw [← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
  have balance : #(A ∪ C) = #(C \ A) + #A := by
    rw [union_comm,← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
  omega

end MixedVanDerWaerden
