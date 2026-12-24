module
public import MixedVanDerWaerden.Projections
public import MixedVanDerWaerden.Neighbours
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Surplus above the axis bound. Removing one hit from each parallel
line leaves equally many points in each direction. Their projections
agree wherever both directions are forgotten. -/

@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset Function

variable {k d : ℕ} {C : Finset (Fin d → Fin k)}

def CoreAt (A : Finset (Fin d → Fin k)) (j : Fin d) : Prop :=
  (∀ x, ∃ u, update x j u ∈ A) ∧
  ∀ x u v, update x j u ∈ A → update x j v ∈ A → u = v

private lemma axis_core (hk : 0 < k) (j : Fin d)
    (hit : ∀ x : Fin d → Fin k, ∃ u, update x j u ∈ C) :
    ∃ A ⊆ C, CoreAt A j := by
  choose f hf using hit
  let p (x : Fin d → Fin k) := update x j (⟨0,hk⟩ : Fin k)
  let A := C.filter fun x => x j = f (p x)
  have one (x) (u) (hu : update x j u ∈ A) : u = f (p x) := by
    simpa [p] using (mem_filter.mp hu).2
  refine ⟨A,filter_subset _ _,?_,fun x u v hu hv => (one x u hu).trans (one x v hv).symm⟩
  intro x
  refine ⟨f (p x),mem_filter.mpr ⟨?_,by simp [p]⟩⟩
  simpa only [p,update_idem] using hf (p x)

lemma choose_core (h : CubeCover C) (hk : 0 < k) (j : Fin d) :
    ∃ A ⊆ C, CoreAt A j := by
  apply axis_core hk
  intro x
  obtain ⟨t,ht⟩ := h x {j} (fun _ => false) (singleton_nonempty _)
  exact ⟨t,axis_line x j t ▸ ht⟩

private lemma core_count {A : Finset (Fin d → Fin k)} {j : Fin d}
    (ha : CoreAt A j) (P : (Fin d → Fin k) → Prop) [DecidablePred P]
    (inv : ∀ x u, P (update x j u) ↔ P x) :
    #(A.filter P) * k = #(univ.filter P) := by
  let X := A.filter P
  let Y := univ.filter P
  let g (z : X × Fin k) : Y :=
    ⟨update z.1.val j z.2,mem_filter.mpr ⟨mem_univ _,(inv _ _).mpr
      (mem_filter.mp z.1.property).2⟩⟩
  have onto : Surjective g := by
    rintro ⟨x,hx⟩
    obtain ⟨u,hu⟩ := ha.1 x
    have hh : update x j u ∈ X := mem_filter.mpr ⟨hu,(inv _ _).mpr (mem_filter.mp hx).2⟩
    exact ⟨(⟨_,hh⟩,x j),Subtype.ext ((update_idem _ _ _).trans (update_eq_self _ _))⟩
  have inj : Injective g := by
    rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,v⟩ e
    have eq : update x j u = update y j v := congrArg Subtype.val e
    have ej : x j = y j := by
      apply ha.2 (update x j u)
      · rw [update_idem,update_eq_self]
        exact (mem_filter.mp hx).1
      · rw [eq,update_idem,update_eq_self]
        exact (mem_filter.mp hy).1
    refine Prod.ext (Subtype.ext ?_) (by simpa using congrFun eq j)
    change x = y
    calc
      x = update (update x j u) j (x j) := by simp
      _ = y := by rw [eq,ej,update_idem,update_eq_self]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,X,Y] using
    Fintype.card_congr (Equiv.ofBijective g ⟨inj,onto⟩)

lemma core_size {A : Finset (Fin d → Fin k)} {j : Fin d}
    (ha : CoreAt A j) (hk : 0 < k) : #A = k^(d-1) := by
  have h := core_count ha (fun _ => True) (by simp)
  simp only [filter_true,card_univ,Fintype.card_fun,Fintype.card_fin] at h
  apply Nat.eq_of_mul_eq_mul_right hk
  rwa [← pow_succ,Nat.sub_add_cancel (Nat.zero_lt_of_lt j.isLt)]

private lemma common_projection {A B : Finset (Fin d → Fin k)} {i j : Fin d}
    (hk : 0 < k) (a : A ⊆ C) (b : B ⊆ C) (ha : CoreAt A i) (hb : CoreAt B j)
    (P : (Fin d → Fin k) → Prop) [DecidablePred P]
    (hi : ∀ x u, P (update x i u) ↔ P x) (hj : ∀ x u, P (update x j u) ↔ P x) :
    #((C \ A).filter P) = #((C \ B).filter P) := by
  have eq := Nat.eq_of_mul_eq_mul_right hk ((core_count ha P hi).trans (core_count hb P hj).symm)
  have diff (T : Finset (Fin d → Fin k)) :
      (C \ T).filter P = C.filter P \ T.filter P := by
    ext
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [diff,diff,card_sdiff_of_subset (filter_subset_filter P a),
    card_sdiff_of_subset (filter_subset_filter P b),eq]

/-- Cover all geometric lines having at least one constant coordinate. -/
def FaceCover (C : Finset (Fin d → Fin k)) : Prop :=
  ∀ x S s, S.Nonempty → (∃ j, j ∉ S) → ∃ t, cubeLine x S s t ∈ C

lemma cube_faces (h : CubeCover C) : FaceCover C := fun x S s hs _ => h x S s hs

/-- A line with two hits forces surplus on an axis through some point
of that line, for every coordinate fixed on the line. -/
lemma surplus_witness {A : Finset (Fin d → Fin k)}
    (h : FaceCover C) (j : Fin d) (ha : CoreAt A j)
    (x : Fin d → Fin k) (S : Finset (Fin d)) (s : Fin d → Bool)
    (hs : S.Nonempty) (hj : j ∉ S)
    {a b : Fin k} (ne : a ≠ b) (ca : cubeLine x S s a ∈ C) (cb : cubeLine x S s b ∈ C) :
    ∃ y ∈ C \ A, ∃ t, ∀ i, i ≠ j → y i = cubeLine x S s t i := by
  by_contra fail
  have inside (u t) (hm : cubeLine (update x j u) S s t ∈ C) :
      update (cubeLine x S s t) j u ∈ A := by
    have e : cubeLine (update x j u) S s t = update (cubeLine x S s t) j u := by
      funext i
      by_cases hi : i = j <;> simp [cubeLine,hi,hj]
    rw [e] at hm
    by_contra out
    exact fail ⟨_,mem_sdiff.mpr ⟨hm,out⟩,t,fun i hi => by simp [hi]⟩
  choose f hf using fun u => h (update x j u) S s hs ⟨j,hj⟩
  have surj : Surjective f := Finite.surjective_of_injective (by
    intro u v eq
    exact ha.2 _ _ _ (inside u _ (hf u)) (inside v _ (eq.symm ▸ hf v)))
  have one (t) (ht : cubeLine x S s t ∈ C) : t = f (x j) := by
    obtain ⟨u,rfl⟩ := surj t
    have e := ha.2 _ _ _ (inside u _ (hf u)) (inside (x j) _ (by rwa [update_eq_self]))
    exact congrArg f e
  exact ne ((one _ ca).trans (one _ cb).symm)

theorem tight_face (hk : 0 < k) (hd : 2 ≤ d) (h : FaceCover C) (size : #C = k^(d-1))
    (x : Fin d → Fin k) (S : Finset (Fin d)) (s : Fin d → Bool)
    (hs : S.Nonempty) (j : Fin d) (hj : j ∉ S) {a b}
    (ca : cubeLine x S s a ∈ C) (cb : cubeLine x S s b ∈ C) : a = b := by
  have proper : ∃ i : Fin d, i ∉ ({j} : Finset _) := by
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show #({j} : Finset _) < #(univ : Finset (Fin d)) by simp; omega)
    exact ⟨i,hi⟩
  have hit (y) : ∃ t, update y j t ∈ C := by
    obtain ⟨t,ht⟩ := h y {j} (fun _ => false) (singleton_nonempty _) proper
    exact ⟨t,axis_line y j t ▸ ht⟩
  obtain ⟨A,sub,core⟩ := axis_core hk j hit
  have eq := eq_of_subset_of_card_le sub ((size.trans (core_size core hk).symm).le)
  by_contra ne
  obtain ⟨y,hy,_⟩ := surplus_witness h j core x S s hs hj ne ca cb
  simp [eq] at hy

private def half (t : Fin k) : Bool := decide (t < t.rev)

private lemma half_rev (even : Even k) (t : Fin k) : half t.rev = !(half t) := by
  have ne := reflection_free even t
  unfold half
  rw [Fin.rev_rev]
  rcases lt_or_gt_of_ne ne with lt | gt
  · simp [lt,lt.asymm]
  · simp [gt,gt.asymm]

private def readSigns (c : Bool) (y : Fin d → Fin k) (i : Fin d) :=
  if c then !(half (y i)) else half (y i)

private lemma read_line (even : Even k) (s w : Fin d → Bool) (a t : Fin k) :
    let S := univ.filter fun i => s i ≠ w i
    let y := cubeLine (diagonal s a) S s t
    readSigns (half a) y = s ∨ readSigns (half a) y = w := by
  dsimp only
  by_cases same : half a = half t
  · left
    funext i
    cases ha : half a <;> cases hs : s i <;> cases hw : w i <;>
      simp [readSigns,cubeLine,diagonal,half_rev even,ha,← same,hs,hw]
  · right
    have opp : half t = !(half a) := by cases e : half a <;> cases f : half t <;> simp_all
    funext i
    cases ha : half a <;> cases hs : s i <;> cases hw : w i <;>
      simp [readSigns,cubeLine,diagonal,half_rev even,ha,opp,hs,hw]

private def Off (j : Fin d) (s w : Fin d → Bool) : Prop :=
  ∀ i, i ≠ j → s i = w i

private lemma off_witness (even : Even k) (h : CubeCover C)
    {A : Finset (Fin d → Fin k)} {s w : Fin d → Bool} {a : Fin k}
    (hs : diagonal s a ∈ C) (hw : diagonal w a ∈ C) (ne : s ≠ w)
    (j : Fin d) (ha : CoreAt A j) (eq : s j = w j) :
    ∃ y ∈ C \ A, Off j (readSigns (half a) y) s ∨ Off j (readSigns (half a) y) w := by
  let S := univ.filter fun i => s i ≠ w i
  obtain ⟨moving,first,second⟩ := join_signs ne a
  obtain ⟨y,hy,t,ht⟩ := surplus_witness (cube_faces h) j ha _ S s moving (by simp [S,eq])
    (reflection_free even a) (second.symm ▸ hw) (first.symm ▸ hs)
  have ex : Off j (readSigns (half a) y)
      (readSigns (half a) (cubeLine (diagonal s a) S s t)) := by
    intro i hi
    simp only [readSigns,ht i hi]
  refine ⟨y,hy,?_⟩
  rcases read_line even s w a t with e | e
  · left; rwa [e] at ex
  · right; rwa [e] at ex

lemma common_bit (even : Even k) {f : (Fin d → Bool) → Fin k}
    (hf : ∀ s, f (flipSigns s) = (f s).rev) {s w} (eq : f s = f w) :
    ∃ j, s j = w j := by
  by_contra! diff
  have e : w = flipSigns s := by
    funext i
    have := diff i
    cases h₁ : s i <;> cases h₂ : w i <;> simp_all [flipSigns]
  rw [e,hf] at eq
  exact reflection_free even _ eq.symm

lemma count_signs (B : Finset (Fin d → Bool)) (f : (Fin d → Bool) → Fin k)
    (collide : ∀ s w, f s = f w → s ≠ w → s ∈ B ∨ w ∈ B) : 2^d ≤ k + #B := by
  have inj : Set.InjOn f ↑(Bᶜ : Finset (Fin d → Bool)) := by
    intro s hs w hw eq
    by_contra ne
    exact (collide _ _ eq ne).elim (mem_compl.mp hs) (mem_compl.mp hw)
  have le := (card_image_of_injOn inj).symm.le.trans (card_le_univ _)
  rw [Fintype.card_fin,card_compl,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at le
  omega

/-! ### A single surplus point -/

private lemma common_point (hk : 0 < k) (hd : 2 ≤ d)
    (A : Fin d → Finset (Fin d → Fin k)) (sub : ∀ j, A j ⊆ C)
    (core : ∀ j, CoreAt (A j) j) (q : Fin d → Fin d → Fin k)
    (single : ∀ j, C \ A j = {q j}) :
    ∃ p : Fin d → Fin k, ∀ j i, i ≠ j → q j i = p i := by
  have other (i : Fin d) : ∃ j : Fin d, i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,hd⟩,by intro e; have hv : i.val = 1 := congrArg Fin.val e; omega⟩
    · exact ⟨⟨0,by omega⟩,by intro e; exact hi (congrArg Fin.val e)⟩
  choose l hl using other
  refine ⟨fun i => q (l i) i,?_⟩
  intro j i ne
  have eq := common_projection hk (sub j) (sub (l i)) (core j) (core (l i))
    (fun x => x i = q (l i) i) (by simp [ne]) (by simp [hl i])
  by_contra neq
  simp [single,filter_singleton,neq] at eq

private lemma forced_sign {s w v : Fin d → Bool} (same : ∃ j, s j = w j)
    (fit : ∀ j, s j = w j → Off j v s ∨ Off j v w) :
    v = s ∨ v = w ∨ v = flipSigns s ∨ v = flipSigns w := by
  obtain ⟨j,eq⟩ := same
  by_cases matchAt : v j = s j
  · rcases fit j eq with h | h
    · exact Or.inl (funext fun i => if e : i = j then by rwa [e] else h i e)
    · right; left
      exact funext fun i => if e : i = j then by rw [e,matchAt,eq] else h i e
  have comp (i) : v i = !(s i) ∨ v i = !(w i) := by
    by_cases e : s i = w i
    · have ie : i = j := by
        by_contra ne
        rcases fit i e with h | h
        · exact matchAt (h _ (Ne.symm ne))
        · exact matchAt ((h _ (Ne.symm ne)).trans eq.symm)
      subst i
      cases hv : v j <;> cases hs : s j <;> simp_all
    · cases hv : v i <;> cases hs : s i <;> cases hw : w i <;> simp_all
  right; right
  rcases fit j eq with h | h
  · right
    funext i
    have := comp i
    by_cases e : i = j
    · simpa [e,eq,flipSigns] using this
    · exact this.resolve_left (by rw [h i e]; cases s i <;> decide)
  · left
    funext i
    have := comp i
    by_cases e : i = j
    · simpa [e,eq,flipSigns] using this
    · exact this.resolve_right (by rw [h i e]; cases w i <;> decide)

private lemma read_flip (p : Fin d → Fin k) (c : Bool) :
    flipSigns (readSigns c p) = readSigns (!c) p := by
  funext i
  cases c <;> simp [flipSigns,readSigns]

theorem single_surplus (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (h : CubeCover C) (size : #C = k^(d-1)+1) : 2^d ≤ k+2 := by
  choose A sub core using choose_core h hk
  have one (j : Fin d) : #(C \ A j) = 1 := by
    rw [card_sdiff_of_subset (sub j),core_size (core j) hk,size,Nat.add_sub_cancel_left]
  choose q single using fun j => card_eq_one.mp (one j)
  obtain ⟨p,hp⟩ := common_point hk hd A sub core q single
  obtain ⟨f,hf,flip⟩ := diagonal_choice h (by omega) hk
  let B : Finset (Fin d → Bool) := univ.image (fun c => readSigns c p)
  have mark (c) : readSigns c p ∈ B := mem_image.mpr ⟨c,mem_univ _,rfl⟩
  have bound : #B ≤ 2 := card_image_le.trans (by simp)
  refine (count_signs B f ?_).trans (Nat.add_le_add_left bound k)
  intro s w eq ne
  have fit (j : Fin d) (same : s j = w j) :
      Off j (readSigns (half (f s)) p) s ∨ Off j (readSigns (half (f s)) p) w := by
    obtain ⟨y,hy,hits⟩ := off_witness even h (hf s) (eq.symm ▸ hf w) ne j (core j) same
    rw [single,mem_singleton] at hy
    subst y
    have transfer (v) (hv : Off j (readSigns (half (f s)) (q j)) v) :
        Off j (readSigns (half (f s)) p) v := by
      intro i hi
      simpa only [readSigns,hp j i hi] using hv i hi
    exact hits.imp (transfer s) (transfer w)
  rcases forced_sign (common_bit even flip eq) fit with e | e | e | e
  · exact Or.inl (e ▸ mark _)
  · exact Or.inr (e ▸ mark _)
  · have e' := congrArg flipSigns e
    rw [read_flip, show flipSigns (flipSigns s) = s by funext i; simp [flipSigns]] at e'
    exact Or.inl (e' ▸ mark _)
  · have e' := congrArg flipSigns e
    rw [read_flip, show flipSigns (flipSigns w) = w by funext i; simp [flipSigns]] at e'
    exact Or.inr (e' ▸ mark _)

theorem even_cube_two (even : Even k) (hk : 0 < k) (hd : 2 ≤ d)
    (h : CubeCover C) (small : k+2 < 2^d) : k^(d-1)+2 ≤ #C := by
  have bound := even_cube_bound h (by omega) hk even (by omega)
  have ne : #C ≠ k^(d-1)+1 := fun eq => (Nat.not_le.mpr small) (single_surplus even hk hd h eq)
  omega

/-! ### Matching pairs across projections -/

private lemma spare_index (hd : 4 ≤ d) (a b c : Fin d) :
    ∃ j : Fin d, a ≠ j ∧ b ≠ j ∧ c ≠ j := by
  have size : #({a,b,c} : Finset (Fin d)) ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two) 1)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (size.trans_lt (show 3 < #(univ : Finset (Fin d)) by rw [card_fin]; omega))
  exact ⟨j,by simpa [eq_comm] using hj⟩

private def Consistent (D : Fin d → Finset (Fin d → Fin k)) : Prop :=
  ∀ i j x, x ∈ D i → ∃ y ∈ D j, ∀ r, r ≠ i → r ≠ j → y r = x r

private lemma surplus_consistent (hk : 0 < k)
    (A : Fin d → Finset (Fin d → Fin k)) (sub : ∀ j, A j ⊆ C)
    (core : ∀ j, CoreAt (A j) j) : Consistent (fun j => C \ A j) := by
  classical
  intro i j x hx
  let P (y : Fin d → Fin k) := ∀ r, r ≠ i → r ≠ j → y r = x r
  have eq := common_projection hk (sub i) (sub j) (core i) (core j) P
    (by intro y u; simp [P,update_apply]; grind)
    (by intro y u; simp [P,update_apply]; grind)
  have pos : 0 < #((C \ A i).filter P) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp [P]⟩⟩
  obtain ⟨y,hy⟩ := card_pos.mp (eq ▸ pos : 0 < #((C \ A j).filter P))
  exact ⟨y,mem_filter.mp hy⟩

private lemma splitter (hd : 4 ≤ d) (D : Fin d → Finset (Fin d → Fin k))
    (con : Consistent D) (size : ∀ i, #(D i) = 2) :
    ∃ r : Fin d, ∀ j, r ≠ j → ∀ x ∈ D j, ∀ y ∈ D j, x r = y r →
      ∀ l, l ≠ j → x l = y l := by
  by_cases varied : ∃ r i, r ≠ i ∧ ∃ x ∈ D i, ∃ y ∈ D i, x r ≠ y r
  · obtain ⟨r,i,ne,x,hx,y,hy,neq⟩ := varied
    refine ⟨r,?_⟩
    intro j rj
    obtain ⟨u,hu,eu⟩ := con i j x hx
    obtain ⟨v,hv,ev⟩ := con i j y hy
    have diff : u r ≠ v r := by rwa [eu r ne rj,ev r ne rj]
    have uv : u ≠ v := fun eq => diff (congrFun eq r)
    have e : ({u,v} : Finset _) = D j := eq_of_subset_of_card_le
      (by intro z hz; rcases mem_insert.mp hz with rfl | hz; exact hu; simpa [mem_singleton.mp hz] using hv) (by simp [size,uv])
    rw [← e]
    simp only [mem_insert,mem_singleton]
    grind
  · push Not at varied
    exact ⟨⟨0,by omega⟩,fun j _ x hx y hy _ l ne => varied l j ne x hx y hy⟩

/-- Two compatible surplus points in each projection lift to two words.
A distinguishing coordinate determines their order in all other projections. -/
private lemma lift_two (hd : 4 ≤ d) (D : Fin d → Finset (Fin d → Fin k))
    (con : Consistent D) (size : ∀ i, #(D i) = 2) :
    ∃ p q : Fin d → Fin k, ∀ j, ∀ x ∈ D j, (∀ i, i ≠ j → x i = p i) ∨
      (∀ i, i ≠ j → x i = q i) := by
  obtain ⟨r,splitAt⟩ := splitter hd D con size
  obtain ⟨l,rl,_⟩ := spare_index hd r r r
  have extend (x) (hx : x ∈ D l) :
      ∃ p : Fin d → Fin k, ∀ j, r ≠ j → ∀ y ∈ D j, y r = x r →
        ∀ i, i ≠ j → y i = p i := by
    have pick (i : Fin d) : ∃ t, ∀ j, r ≠ j → ∀ y ∈ D j, y r = x r → i ≠ j → y i = t := by
      obtain ⟨m,rm,im,_⟩ := spare_index hd r i i
      obtain ⟨z,hz,ez⟩ := con l m x hx
      refine ⟨z i,?_⟩
      intro j rj y hy ey ij
      obtain ⟨w,hw,ew⟩ := con j m y hy
      exact (ew i ij im).symm.trans (splitAt m rm w hw z hz
        (by rw [ew r rj rm,ez r rl rm,ey]) i im)
    choose p hp using pick
    exact ⟨p,fun j rj y hy ey i => hp i j rj y hy ey⟩
  obtain ⟨a,b,_,ab⟩ := card_eq_two.mp (size l)
  obtain ⟨p,hp⟩ := extend a (by simp [ab])
  obtain ⟨q,hq⟩ := extend b (by simp [ab])
  have rest (j) (rj : r ≠ j) (x) (hx : x ∈ D j) :
      (∀ i, i ≠ j → x i = p i) ∨ (∀ i, i ≠ j → x i = q i) := by
    obtain ⟨y,hy,ey⟩ := con j l x hx
    rw [ab,mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Or.inl (hp j rj x hx (ey r rj rl).symm)
    · exact Or.inr (hq j rj x hx (ey r rj rl).symm)
  refine ⟨p,q,?_⟩
  intro j x hx
  by_contra! miss
  obtain ⟨⟨i,ij,pi⟩,⟨t,tj,qt⟩⟩ := miss
  obtain ⟨m,rm,im,tm⟩ := spare_index hd r i t
  obtain ⟨y,hy,ey⟩ := con j m x hx
  rcases rest _ rm _ hy with h | h
  · exact pi ((ey i ij im).symm.trans (h i im))
  · exact qt ((ey t tj tm).symm.trans (h t tm))

/-! ### Two surplus points and collisions of sign words -/

private def switchBit (j : Fin d) (s : Fin d → Bool) (i : Fin d) :=
  if i = j then !(s i) else s i

private lemma flip_flip (s : Fin d → Bool) : flipSigns (flipSigns s) = s := by
  funext i
  simp [flipSigns]

private lemma switch_flip (j : Fin d) (s : Fin d → Bool) :
    switchBit j (flipSigns s) = flipSigns (switchBit j s) := by
  funext i
  by_cases hi : i = j <;> simp [switchBit,flipSigns,hi]

private lemma off_switch {j : Fin d} {s p : Fin d → Bool} (h : Off j p s) (ne : s ≠ p) :
    s = switchBit j p := by
  have diff : s j ≠ p j := by
    intro e
    exact ne (funext fun i => if hi : i = j then by rwa [hi] else (h i hi).symm)
  funext i
  by_cases hi : i = j
  · subst i
    cases h₁ : s j <;> cases h₂ : p j <;> simp_all [switchBit]
  · simp [switchBit,hi,h i hi]

private def Linked (j : Fin d) (p s w : Fin d → Bool) :=
  s = switchBit j p ∨ w = switchBit j p

private lemma link_unique {s w p : Fin d → Bool} {i j : Fin d}
    (hi : s i = w i) (_hj : s j = w j) (li : Linked i p s w) (lj : Linked j p s w) :
    i = j := by
  by_contra ne
  have one : s i = !(p i) := by
    rcases li with h | h
    · rw [h]; simp [switchBit]
    · rw [hi,h]; simp [switchBit]
  have two : s i = p i := by
    rcases lj with h | h
    · rw [h]; simp [switchBit,ne]
    · rw [hi,h]; simp [switchBit,ne]
  rw [two] at one
  cases e : p i <;> simp [e] at one

private lemma two_links {s w p q : Fin d → Bool} (same : ∃ i, s i = w i)
    (unmarked : ∀ v, v = p ∨ v = q → v ≠ s ∧ v ≠ w ∧ v ≠ flipSigns s ∧ v ≠ flipSigns w)
    (fit : ∀ i, s i = w i → (Off i p s ∨ Off i p w) ∨ (Off i q s ∨ Off i q w)) :
    ∃ i j, i ≠ j ∧ Linked i p s w ∧ Linked j q s w ∧
      ∀ t, s t = w t ↔ t = i ∨ t = j := by
  have hp := unmarked p (Or.inl rfl)
  have hq := unmarked q (Or.inr rfl)
  have pick (i) (hi : s i = w i) : Linked i p s w ∨ Linked i q s w := by
    rcases fit i hi with (h | h) | (h | h)
    · exact Or.inl (Or.inl (off_switch h (Ne.symm hp.1)))
    · exact Or.inl (Or.inr (off_switch h (Ne.symm hp.2.1)))
    · exact Or.inr (Or.inl (off_switch h (Ne.symm hq.1)))
    · exact Or.inr (Or.inr (off_switch h (Ne.symm hq.2.1)))
  obtain ⟨i,hi,li⟩ : ∃ i, s i = w i ∧ Linked i p s w := by
    by_contra! none
    have forced := forced_sign (v := q) same (fun j hj =>
      (fit j hj).resolve_left fun h => none j hj
        (h.imp (fun v => off_switch v (Ne.symm hp.1))
          (fun v => off_switch v (Ne.symm hp.2.1))))
    tauto
  obtain ⟨j,hj,ne⟩ : ∃ j, s j = w j ∧ i ≠ j := by
    by_contra! unique
    have forced := forced_sign (v := p) same (fun j hj => by
      have e := unique _ hj
      subst j
      exact (fit i hi).elim id fun _ => by
        rcases li with l | l
        · left; intro a ha; simp [l,switchBit,ha]
        · right; intro a ha; simp [l,switchBit,ha])
    tauto
  have lj := (pick j hj).resolve_left (fun h => ne (link_unique hi hj li h))
  refine ⟨i,j,ne,li,lj,fun t => ⟨fun ht => ?_,?_⟩⟩
  · exact (pick t ht).imp (fun l => link_unique ht hi l li) (fun l => link_unique ht hj l lj)
  · rintro (rfl | rfl) <;> assumption

private lemma link_same {s w p q : Fin d → Bool} {i j : Fin d}
    (hd : 4 ≤ d) (ne : i ≠ j) (hs : s = switchBit i p) (ht : s = switchBit j q)
    (eq : ∀ t, s t = w t ↔ t = i ∨ t = j) :
    p ≠ q ∧ q ≠ flipSigns p ∧
    ∀ r, p r ≠ q r → s = switchBit r p ∨ w = flipSigns (switchBit r p) := by
  have same (r : Fin d) (hi : r ≠ i) (hj : r ≠ j) : p r = q r := by
    simpa [switchBit,hi,hj] using congrFun (hs.symm.trans ht) r
  obtain ⟨l,il,jl,_⟩ := spare_index hd i j i
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    have bad := congrFun (hs.symm.trans ht) i
    simp [switchBit,ne] at bad
  · intro f
    have bad := same l (Ne.symm il) (Ne.symm jl)
    rw [f] at bad
    simp [flipSigns] at bad
  · intro r hr
    by_cases hi : r = i
    · exact Or.inl (hi ▸ hs)
    have hj : r = j := by_contra fun h => hr (same r hi h)
    subst r
    right
    funext t
    have e := eq t
    rw [hs] at e
    by_cases ti : t = i <;> by_cases tj : t = j <;>
      cases h₁ : p t <;> cases h₂ : w t <;>
      simp [flipSigns,switchBit,ti,tj,h₁,h₂] at e ⊢
    all_goals grind

private lemma link_opposite {s w p q : Fin d → Bool} {i j : Fin d}
    (ne : i ≠ j) (hs : s = switchBit i p) (hw : w = switchBit j q)
    (eq : ∀ t, s t = w t ↔ t = i ∨ t = j) : q = flipSigns p := by
  subst s w
  funext t
  have e := eq t
  by_cases ti : t = i <;> by_cases tj : t = j <;>
    cases h₁ : p t <;> cases h₂ : q t <;>
    simp [flipSigns,switchBit,ti,tj,h₁,h₂] at e ⊢
  all_goals grind

private lemma two_marks (hd : 4 ≤ d) (p q : Bool → Fin d → Bool)
    (hp : ∀ c, flipSigns (p c) = p (!c)) (hq : ∀ c, flipSigns (q c) = q (!c)) :
    ∃ B : Finset (Fin d → Bool), #B ≤ d+2 ∧
      ∀ c s w, (∃ j, s j = w j) →
        (∀ j, s j = w j → (Off j (p c) s ∨ Off j (p c) w) ∨
          (Off j (q c) s ∨ Off j (q c) w)) → s ∈ B ∨ w ∈ B := by
  have exists_r : ∃ r, ∀ c, p c ≠ q c → p c r ≠ q c r := by
    by_cases ne : p false = q false
    · refine ⟨⟨0,by omega⟩,?_⟩
      have e : p true = q true := by rw [← show flipSigns (p false) = p true from hp _,ne,hq]; rfl
      intro c diff
      cases c <;> contradiction
    · obtain ⟨r,hr⟩ := Function.ne_iff.mp ne
      refine ⟨r,?_⟩
      rintro (_|_) _
      · exact hr
      · have e := hp false
        have e' := hq false
        simp only [Bool.not_false] at e e'
        rw [← e,← e']
        simpa [flipSigns] using hr
  obtain ⟨r,hr⟩ := exists_r
  let P := univ.image p
  let Q := univ.image q
  let N := univ.image (fun i => switchBit i (p false))
  let T := univ.image (fun c => switchBit r (p c))
  let B := if q false = p true then P ∪ N else (P ∪ Q) ∪ T
  have small : #B ≤ d+2 := by
    have sp : #P ≤ 2 := card_image_le.trans (by simp)
    have sq : #Q ≤ 2 := card_image_le.trans (by simp)
    have st : #T ≤ 2 := card_image_le.trans (by simp)
    have sn : #N ≤ d := card_image_le.trans (by simp)
    dsimp only [B]
    split
    · exact (card_union_le _ _).trans (by omega)
    · have := card_union_le P Q
      exact (card_union_le _ _).trans (by omega)
  have test (c) : q c = flipSigns (p c) ↔ q false = p true := by
    rw [hp]
    cases c with
    | false => rfl
    | true =>
      rw [Bool.not_true,← show flipSigns (q false) = q true from hq _,
        ← show flipSigns (p true) = p false from hp _]
      exact (show Involutive (@flipSigns d) from flip_flip).injective.eq_iff
  have mp (c) : p c ∈ B := by
    have mem : p c ∈ P := mem_image_of_mem _ (mem_univ c)
    unfold B
    split <;> simp [mem]
  have mq (c) : q c ∈ B := by
    by_cases e : q false = p true
    · rw [(test c).mpr e,hp]
      exact mp _
    have mem : q c ∈ Q := mem_image_of_mem _ (mem_univ c)
    simp [B,e,mem]
  refine ⟨B,small,?_⟩
  intro c s w same fit
  by_contra! bad
  have notMarked (v) (hv : v = p c ∨ v = q c) :
      v ≠ s ∧ v ≠ w ∧ v ≠ flipSigns s ∧ v ≠ flipSigns w := by
    have m : v ∈ B ∧ flipSigns v ∈ B := by
      rcases hv with rfl | rfl
      · rw [hp]; exact ⟨mp _,mp _⟩
      · rw [hq]; exact ⟨mq _,mq _⟩
    exact ⟨fun e => bad.1 (e ▸ m.1),fun e => bad.2 (e ▸ m.1),
      fun e => bad.1 (by simpa [e,flip_flip] using m.2),
      fun e => bad.2 (by simpa [e,flip_flip] using m.2)⟩
  obtain ⟨i,j,ne,li,lj,eq⟩ := two_links same notMarked fit
  have rev (t) : w t = s t ↔ t = i ∨ t = j := (eq_comm).trans (eq t)
  have aligned {a b} (na : a ∉ B) (nb : b ∉ B)
      (ha : a = switchBit i (p c)) (hb : a = switchBit j (q c))
      (agree : ∀ t, a t = b t ↔ t = i ∨ t = j) : False := by
    obtain ⟨diff,no,force⟩ := link_same hd ne ha hb agree
    have neg := mt (test c).mpr no
    have mem (v) : switchBit r (p v) ∈ B := by
      rw [show B = (P ∪ Q) ∪ T by simp [B,neg]]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ v))
    rcases force r (hr c diff) with e | e
    · exact na (e.symm ▸ mem c)
    · exact nb (by rw [e,← switch_flip,hp]; exact mem _)
  have opposite {a b} (na : a ∉ B) (nb : b ∉ B)
      (ha : a = switchBit i (p c)) (hb : b = switchBit j (q c))
      (agree : ∀ t, a t = b t ↔ t = i ∨ t = j) : False := by
    have opp := link_opposite ne ha hb agree
    have mem (l) : switchBit l (p false) ∈ B := by
      rw [show B = P ∪ N by simp only [B,ite_eq_left ((test c).mp opp)]]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ l))
    rw [opp,hp] at hb
    cases c
    · exact na (ha.symm ▸ mem i)
    · exact nb (hb.symm ▸ mem j)
  rcases li with a | a <;> rcases lj with b | b
  · exact aligned bad.1 bad.2 a b eq
  · exact opposite bad.1 bad.2 a b eq
  · exact opposite bad.2 bad.1 a b rev
  · exact aligned bad.2 bad.1 a b rev

theorem double_surplus (even : Even k) (hk : 0 < k) (hd : 4 ≤ d)
    (h : CubeCover C) (size : #C = k^(d-1)+2) : 2^d ≤ k+(d+2) := by
  choose A sub core using choose_core h hk
  have two (j : Fin d) : #(C \ A j) = 2 := by
    rw [card_sdiff_of_subset (sub j),core_size (core j) hk,size,Nat.add_sub_cancel_left]
  obtain ⟨p,q,lift⟩ := lift_two hd _ (surplus_consistent hk A sub core) two
  obtain ⟨f,hf,flip⟩ := diagonal_choice h (by omega) hk
  obtain ⟨B,bound,force⟩ := two_marks hd (fun c => readSigns c p)
    (fun c => readSigns c q) (read_flip p) (read_flip q)
  refine (count_signs B f ?_).trans (Nat.add_le_add_left bound k)
  intro s w eq ne
  apply force (half (f s)) s w (common_bit even flip eq)
  intro j same
  obtain ⟨y,hy,hits⟩ := off_witness even h (hf s) (eq.symm ▸ hf w) ne j (core j) same
  have transfer (z : Fin d → Fin k) (hz : ∀ i, i ≠ j → y i = z i) :
      Off j (readSigns (half (f s)) z) s ∨ Off j (readSigns (half (f s)) z) w := by
    have trans (v) (hv : Off j (readSigns (half (f s)) y) v) :
        Off j (readSigns (half (f s)) z) v := by
      intro i hi
      simpa only [readSigns,hz i hi] using hv i hi
    exact hits.imp (trans s) (trans w)
  exact (lift j y hy).imp (transfer p) (transfer q)

theorem even_cube_three (even : Even k) (hk : 0 < k) (hd : 4 ≤ d)
    (h : CubeCover C) (small : k+(d+2) < 2^d) : k^(d-1)+3 ≤ #C := by
  have bound := even_cube_two even hk (by omega) h (by omega)
  have ne : #C ≠ k^(d-1)+2 := fun eq => (Nat.not_le.mpr small) (double_surplus even hk hd h eq)
  omega

/-! ### A bound for arbitrary surplus -/

private def endpoints (j : Fin d) (y : Fin d → Fin k) : Finset (Fin d → Bool) :=
  univ.image (fun b : Bool × Bool => update (readSigns b.1 y) j b.2)

private lemma endpoints_mem {j : Fin d} {y : Fin d → Fin k} {s : Fin d → Bool}
    {c : Bool} (h : Off j (readSigns c y) s) : s ∈ endpoints j y := by
  refine mem_image.mpr ⟨(c,s j),mem_univ _,?_⟩
  funext i
  by_cases hi : i = j
  · simp [hi]
  · simpa [hi] using h i hi

/-- A surplus point marks at most four oriented main diagonals per axis. -/
theorem cube_surplus_bound (even : Even k) (hk : 0 < k) (hd : 0 < d)
    (h : CubeCover C) : 2^d ≤ k + 4*d*(#C - k^(d-1)) := by
  choose A sub core using choose_core h hk
  let U (j) := (C \ A j).biUnion (endpoints j)
  have per (j) : #(U j) ≤ (#C - k^(d-1))*4 := by
    have le : #(U j) ≤ ∑ _y ∈ C \ A j, 4 :=
      card_biUnion_le.trans (sum_le_sum fun y _ => card_image_le.trans (by simp))
    simpa [card_sdiff_of_subset (sub j),core_size (core j) hk] using le
  let B := univ.biUnion U
  have bound : #B ≤ 4*d*(#C - k^(d-1)) := by
    have le := (card_biUnion_le (s := univ) (t := U)).trans (sum_le_sum (fun j _ => per j))
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← Nat.mul_assoc,Nat.mul_comm _ 4,
      ← Nat.mul_assoc] at le
    exact le
  obtain ⟨f,hf,flip⟩ := diagonal_choice h hd hk
  refine (count_signs B f ?_).trans (Nat.add_le_add_left bound k)
  intro s w eq ne
  obtain ⟨j,same⟩ := common_bit even flip eq
  obtain ⟨y,hy,hits⟩ := off_witness even h (hf s) (eq.symm ▸ hf w) ne j (core j) same
  have mark (t) (ht : Off j (readSigns (half (f s)) y) t) : t ∈ B :=
    mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨y,hy,endpoints_mem ht⟩⟩
  exact hits.imp (mark s) (mark w)

theorem cube_eight_lower {C : Finset (Fin 4 → Fin 8)} (h : CubeCover C) : 515 ≤ #C :=
  even_cube_three (by decide) (by decide) (by decide) h (by decide)

/-! ### Counting main diagonals in all parallel layers -/

section Layers

variable {L : Finset (Fin (d+1) → Fin k)}

private def prepend (t : Fin k) (x : Fin d → Fin k) : Fin (d+1) → Fin k := Fin.cons t x

private def tailWord (y : Fin (d+1) → Fin k) (i : Fin d) := y i.succ

private lemma lift_line (t : Fin k) (x : Fin d → Fin k) (S : Finset (Fin d))
    (s : Fin d → Bool) (u : Fin k) :
    cubeLine (prepend t x) (S.map (Fin.succEmb d)) (Fin.cons false s) u =
      prepend t (cubeLine x S s u) := by
  funext i
  cases i using Fin.cases <;> simp [cubeLine,prepend,mem_map]

private lemma cube_layer (h : CubeCover L) (t : Fin k) :
    CubeCover (univ.filter fun x : Fin d → Fin k => prepend t x ∈ L) := by
  intro x S s hs
  obtain ⟨u,hu⟩ := h (prepend t x) (S.map (Fin.succEmb d))
    (Fin.cons false s) (map_nonempty.mpr hs)
  rw [lift_line] at hu
  exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩

private def orbitKey (a : Fin k) := min a a.rev

private lemma key_flip (a : Fin k) : orbitKey a.rev = orbitKey a := by
  simp [orbitKey,min_comm]

private def keys (y : Fin (d+1) → Fin k) :=
  univ.image (fun i : Fin d => orbitKey (tailWord y i))

private def corner (y : Fin (d+1) → Fin k) (r : Fin k) (i : Fin d) :=
  if half (tailWord y i) then r else r.rev

private lemma recover_corner (even : Even k) (a : Fin k) (s : Fin d → Bool)
    (y : Fin (d+1) → Fin k) (he : readSigns (half a) (tailWord y) = s) :
    corner y (orbitKey a) = diagonal s a := by
  subst s
  funext i
  rcases lt_or_gt_of_ne (reflection_free even a) with ha | ha
  · have no : ¬ a < a.rev := ha.asymm
    simp only [corner,diagonal,readSigns,orbitKey,min_eq_right ha.le,Fin.rev_rev]
    by_cases e : tailWord y i < (tailWord y i).rev <;> simp [half,no,e]
  · simp only [corner,diagonal,readSigns,orbitKey,min_eq_left ha.le]
    by_cases e : tailWord y i < (tailWord y i).rev <;> simp [half,ha,e]

private lemma core_label {A : Finset (Fin (d+1) → Fin k)}
    (hk : 0 < k) (ha : CoreAt A 0) :
    ∃ f : (Fin d → Fin k) → Fin k, ∀ x t, prepend t x ∈ A → f x = t := by
  let a : Fin k := ⟨0,hk⟩
  have update_eq (x : Fin d → Fin k) (t) : update (prepend a x) 0 t = prepend t x := by
    funext i
    cases i using Fin.cases <;> simp [prepend]
  choose f hf using fun x => ha.1 (prepend a x)
  exact ⟨f,fun x t ht => ha.2 _ _ _ (hf x) (by rwa [update_eq])⟩

/-- For a surplus point y, only two reflection pairs can occur on
a witnessing line. If just one occurs we also allow y's own layer. -/
private def layerTags (f : (Fin d → Fin k) → Fin k) (y : Fin (d+1) → Fin k) :=
  let R := keys y
  let labels := R.image (fun r => f (corner y r))
  if #R ≤ 1 then insert (y 0) labels else if #R ≤ 2 then labels else ∅

private def layerMarks (f : (Fin d → Fin k) → Fin k) (y : Fin (d+1) → Fin k) :=
  (univ.image fun c => readSigns c (tailWord y)) ×ˢ layerTags f y

private lemma marks_le (f : (Fin d → Fin k) → Fin k) (y : Fin (d+1) → Fin k) :
    #(layerMarks f y) ≤ 4 := by
  have bound : #(layerTags f y) ≤ 2 := by
    dsimp only [layerTags]
    split
    next h => exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans h) 1)
    next =>
      split
      next h => exact card_image_le.trans h
      next => simp
  rw [layerMarks,card_product]
  exact Nat.mul_le_mul (card_image_le.trans (by simp : #(univ : Finset Bool) ≤ 2)) bound

private lemma extra_marked (even : Even k) (f : (Fin d → Fin k) → Fin k)
    (t a : Fin k) (s : Fin d → Bool) :
    (s,t) ∈ layerMarks f (prepend t (diagonal s a)) := by
  let y := prepend t (diagonal s a)
  have small : keys y ⊆ {orbitKey a} := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    cases e : s i <;> simp [tailWord,y,prepend,diagonal,e,key_flip]
  have card : #(keys y) ≤ 1 := (card_le_card small).trans (by simp)
  have eq : readSigns (half a) (tailWord y) = s := by
    funext i
    cases e : s i <;> cases ha : half a <;>
      simp [readSigns,y,tailWord,prepend,diagonal,e,half_rev even,ha]
  apply mem_product.mpr
  exact ⟨mem_image.mpr ⟨half a,mem_univ _,eq⟩,
    by change t ∈ layerTags f y; dsimp only [layerTags]; rw [ite_eq_left card]; exact mem_insert_self _ _⟩

private lemma layer_collision (even : Even k) (h : CubeCover L)
    {A : Finset (Fin (d+1) → Fin k)} (ha : CoreAt A 0)
    {f : (Fin d → Fin k) → Fin k} (hf : ∀ x t, prepend t x ∈ A → f x = t)
    {s w : Fin d → Bool} {a t : Fin k}
    (hs : prepend t (diagonal s a) ∈ L) (hw : prepend t (diagonal w a) ∈ L)
    (ne : s ≠ w) (same : ∃ j, s j = w j) :
    ∃ y ∈ L \ A, (s,t) ∈ layerMarks f y ∨ (w,t) ∈ layerMarks f y := by
  by_cases both : prepend t (diagonal s a) ∈ A ∧ prepend t (diagonal w a) ∈ A
  case neg =>
    push Not at both
    by_cases es : prepend t (diagonal s a) ∈ A
    · exact ⟨_,mem_sdiff.mpr ⟨hw,both es⟩,Or.inr (extra_marked even _ _ _ _)⟩
    · exact ⟨_,mem_sdiff.mpr ⟨hs,es⟩,Or.inl (extra_marked even _ _ _ _)⟩
  let S := univ.filter fun i => s i ≠ w i
  obtain ⟨moving,first,second⟩ := join_signs ne a
  obtain ⟨y,hy,u,hu⟩ := surplus_witness (cube_faces h) 0 ha (prepend t (diagonal s a))
    (S.map (Fin.succEmb d)) (Fin.cons false s) (map_nonempty.mpr moving)
    (by simp [mem_map]) (reflection_free even a)
    (by rwa [lift_line,second]) (by rwa [lift_line,first])
  have tail : tailWord y = cubeLine (diagonal s a) S s u := by
    funext i
    have e := hu i.succ i.succ_ne_zero
    rw [lift_line,prepend,Fin.cons_succ] at e
    exact e
  have small : keys y ⊆ {orbitKey a, orbitKey u} := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    rw [tail]
    by_cases hi : i ∈ S <;> cases e : s i <;> simp [cubeLine,diagonal,e,key_flip,hi]
  have key : orbitKey a ∈ keys y := by
    obtain ⟨j,hj⟩ := same
    refine mem_image.mpr ⟨j,mem_univ _,?_⟩
    rw [tail]
    cases e : w j <;> simp [cubeLine,diagonal,S,hj,e,key_flip]
  have mark (v) (hv : prepend t (diagonal v a) ∈ A)
      (sign : readSigns (half a) (tailWord y) = v) : (v,t) ∈ layerMarks f y := by
    have lab : t ∈ (keys y).image (fun r => f (corner y r)) :=
      mem_image.mpr ⟨_,key,by rw [recover_corner even a v y sign,hf _ _ hv]⟩
    refine mem_product.mpr ⟨mem_image.mpr ⟨half a,mem_univ _,sign⟩,?_⟩
    have size := (card_le_card small).trans card_le_two
    dsimp only [layerTags]
    split
    · exact mem_insert_of_mem lab
    · exact lab
  refine ⟨y,hy,?_⟩
  rcases read_line even s w a u with e | e
  · exact Or.inl (mark _ both.1 (by rwa [tail]))
  · exact Or.inr (mark _ both.2 (by rwa [tail]))

theorem layer_surplus_bound (even : Even k) (hk : 0 < k) (hd : 0 < d)
    (h : CubeCover L) : 2^d*k ≤ k*k + 4*(#L - k^d) := by
  obtain ⟨A,sub,core⟩ := choose_core h hk 0
  obtain ⟨f,hf⟩ := core_label hk core
  choose g hit symm using fun t => diagonal_choice (cube_layer h t) hd hk
  let B := (L \ A).biUnion (layerMarks f)
  have bound : #B ≤ 4*(#L - k^d) := by
    have le : #B ≤ ∑ _y ∈ L \ A, 4 := card_biUnion_le.trans
      (sum_le_sum fun y _ => marks_le f y)
    simpa [card_sdiff_of_subset sub,core_size core hk,Nat.mul_comm] using le
  let G (p : (Fin d → Bool) × Fin k) := (g p.2 p.1,p.2)
  have inj : Set.InjOn G ↑(Bᶜ : Finset ((Fin d → Bool) × Fin k)) := by
    rintro ⟨s,t⟩ hs ⟨w,b⟩ hw eq
    obtain ⟨eg,rfl⟩ : g t s = g b w ∧ t = b := Prod.mk.inj eq
    have same := common_bit even (symm t) eg
    by_contra diff
    have ne : s ≠ w := fun e => diff (by rw [e])
    have x := (mem_filter.mp (hit t s)).2
    have y := (mem_filter.mp (hit t w)).2
    rw [← eg] at y
    obtain ⟨v,hv,hits⟩ := layer_collision even h core hf x y ne same
    exact hits.elim (fun e => mem_compl.mp hs (mem_biUnion.mpr ⟨v,hv,e⟩))
      (fun e => mem_compl.mp hw (mem_biUnion.mpr ⟨v,hv,e⟩))
  have le := (card_image_of_injOn inj).symm.le.trans (card_le_univ _)
  simp only [card_compl,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool] at le
  omega

end Layers

/-! ### Counting all collisions from one fixed axis -/

/-- Match the surplus in direction i to that in direction r, preserving
the coordinates outside i and r. Each fibre is matched separately. -/
private lemma match_surplus (hk : 0 < k) {i r : Fin d}
    {A B : Finset (Fin d → Fin k)} (sa : A ⊆ C) (sb : B ⊆ C)
    (ha : CoreAt A i) (hb : CoreAt B r) :
    ∃ g : (Fin d → Fin k) → Fin d → Fin k,
      ∀ y ∈ C \ A, ∃ z ∈ C \ B, g z = y ∧ ∀ l, l ≠ i → l ≠ r → z l = y l := by
  classical
  let p (x : Fin d → Fin k) := update (update x i (⟨0,hk⟩ : Fin k)) r (⟨0,hk⟩ : Fin k)
  have eq (v) :
      #((C \ B).filter fun z => p z = v) = #((C \ A).filter fun y => p y = v) := by
    refine common_projection hk sb sa hb ha _ ?_ ?_
    · intro x u
      have e : p (update x r u) = p x := by
        funext l
        by_cases hi : l = i <;> by_cases hr : l = r <;> simp [p,update_apply,hi,hr]
      rw [e]
    · intro x u
      simp [p]
  let e (v) := Finset.equivOfCardEq (eq v)
  let g (z) := if h : z ∈ C \ B then
    (e (p z) ⟨z,mem_filter.mpr ⟨h,rfl⟩⟩).val else z
  refine ⟨g,fun y hy => ?_⟩
  obtain ⟨⟨z,hz⟩,ez⟩ := (e (p y)).surjective ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  obtain ⟨hb,he⟩ := mem_filter.mp hz
  refine ⟨z,hb,?_,?_⟩
  · have val := congrArg Subtype.val ez
    dsimp only [g]
    rw [dite_eq_left hb]
    have move (v) (h : p z = v) :
        (e (p z) ⟨z,mem_filter.mpr ⟨hb,rfl⟩⟩).val =
        (e v ⟨z,mem_filter.mpr ⟨hb,h⟩⟩).val := by subst v; rfl
    exact (move _ he).trans val
  · intro l li lr
    simpa [p,li,lr] using congrFun he l

private def axisKeys (V : Finset (Fin d)) (z : Fin d → Fin k) :=
  V.image (fun l => orbitKey (z l))

/-- In a word of length at least four with more than two keys, at most
two positions can be erased to leave at most two keys. -/
private lemma rare_positions (V : Finset (Fin d)) (hv : 4 ≤ #V)
    (z : Fin d → Fin k) (many : 2 < #(axisKeys V z))
    (I : Finset (Fin d)) (sub : I ⊆ V)
    (small : ∀ i ∈ I, #(axisKeys (V.erase i) z) ≤ 2) : #I ≤ 2 := by
  let key (l) := orbitKey (z l)
  have unique (i) (hi : i ∈ I) (j) (hj : j ∈ V) (e : key j = key i) : j = i := by
    by_contra ne
    have cover : axisKeys V z ⊆ axisKeys (V.erase i) z := by
      intro a ha
      obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
      by_cases h : l = i
      · subst l
        exact mem_image.mpr ⟨j,mem_erase.mpr ⟨ne,hj⟩,e⟩
      · exact mem_image.mpr ⟨l,mem_erase.mpr ⟨h,hl⟩,rfl⟩
    exact (not_le.mpr many) ((card_le_card cover).trans (small i hi))
  by_contra! large
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #I by omega)
  have cover : axisKeys V z ⊆ insert (key i) (axisKeys (V.erase i) z) := by
    intro a ha
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    by_cases h : l = i
    · subst l; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.mpr ⟨l,mem_erase.mpr ⟨h,hl⟩,rfl⟩)
  have le := (card_le_card cover).trans (card_insert_le _ _)
  have := small i hi
  have inj : Set.InjOn key ↑I := fun j hj l hl e => unique l hl j (sub hj) e
  have eq := eq_of_subset_of_card_le
    (show I.image key ⊆ axisKeys V z from image_mono key sub) (by rw [card_image_of_injOn inj]; omega)
  have back : V ⊆ I := by
    intro j hj
    have mem : key j ∈ axisKeys V z := mem_image.mpr ⟨j,hj,rfl⟩
    obtain ⟨l,hl,e⟩ := mem_image.mp (eq.symm ▸ mem : key j ∈ I.image key)
    exact (unique l hl j hj e.symm).symm ▸ hl
  have := card_le_card back
  have bound := congrArg Finset.card eq
  rw [card_image_of_injOn inj] at bound
  omega

private def candidateKeys (r : Fin d) (g : Fin d → (Fin d → Fin k) → Fin d → Fin k)
    (z : Fin d → Fin k) :=
  let V := univ.erase r
  let T (i) := insert (orbitKey (g i z r)) (axisKeys (V.erase i) z)
  if #(axisKeys V z) ≤ 2 then axisKeys V z else
    (V.filter fun i => #(T i) ≤ 2).biUnion fun i => (T i).erase (orbitKey (g i z r))

private lemma candidate_le (hd : 5 ≤ d) (r : Fin d)
    (g : Fin d → (Fin d → Fin k) → Fin d → Fin k) (z : Fin d → Fin k) :
    #(candidateKeys r g z) ≤ 2 := by
  let V := univ.erase r
  let T (i) := insert (orbitKey (g i z r)) (axisKeys (V.erase i) z)
  let I := V.filter fun i => #(T i) ≤ 2
  let U (i) := (T i).erase (orbitKey (g i z r))
  unfold candidateKeys
  dsimp only
  split
  · assumption
  rename_i few
  change #(I.biUnion U) ≤ 2
  have rare : #I ≤ 2 := by
    refine rare_positions V (by simp [V]; omega) z (lt_of_not_ge few) I (filter_subset _ _) ?_
    intro i hi
    exact (card_le_card (subset_insert _ _)).trans (mem_filter.mp hi).2
  have size (i) (hi : i ∈ I) : #(U i) ≤ 1 := by
    have le : #(T i) ≤ 2 := (mem_filter.mp hi).2
    unfold U
    rw [card_erase_of_mem (show orbitKey (g i z r) ∈ T i from
      mem_insert_self _ _)]
    omega
  have le := (card_biUnion_le (s := I) (t := U)).trans (sum_le_sum size)
  exact le.trans (by simpa using rare : ∑ _i ∈ I, 1 ≤ 2)

private def axisTags (r : Fin d) (g : Fin d → (Fin d → Fin k) → Fin d → Fin k)
    (z : Fin d → Fin k) :=
  (candidateKeys r g z).biUnion fun a => ({a,a.rev} : Finset (Fin k))

private lemma tag_size (hd : 5 ≤ d) (r : Fin d)
    (g : Fin d → (Fin d → Fin k) → Fin d → Fin k) (z : Fin d → Fin k) :
    #(axisTags r g z) ≤ 4 := by
  have le : #(axisTags r g z) ≤ ∑ _a ∈ candidateKeys r g z, 2 :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_le_two)
  have := candidate_le hd r g z
  rw [sum_const,smul_eq_mul] at le
  omega

private lemma tag_of_witness (r i : Fin d) (ir : i ≠ r)
    (g : Fin d → (Fin d → Fin k) → Fin d → Fin k) (z : Fin d → Fin k)
    {s w : Fin d → Bool} {a t : Fin k} (diff : s r ≠ w r)
    (fixed : ∃ l, l ≠ r ∧ l ≠ i ∧ s l = w l)
    (line : ∀ l, l ≠ i → g i z l =
      cubeLine (diagonal s a) (univ.filter fun j => s j ≠ w j) s t l)
    (matchAt : ∀ l, l ≠ i → l ≠ r → z l = g i z l) :
    a ∈ axisTags r g z := by
  let V := univ.erase r
  let K := axisKeys V z
  let U := axisKeys (V.erase i) z
  have key (l) (li : l ≠ i) :
      orbitKey (g i z l) = if s l = w l then orbitKey a else orbitKey t := by
    rw [line l li]
    have symm (b : Fin k) (c : Bool) : orbitKey (if c then b.rev else b) = orbitKey b := by
      cases c <;> simp [key_flip]
    by_cases h : s l = w l <;> simp [cubeLine,diagonal,h,symm]
  have first : orbitKey (g i z r) = orbitKey t := by rw [key r ir.symm,ite_eq_right diff]
  have mem : orbitKey a ∈ U := by
    obtain ⟨l,lr,li,hl⟩ := fixed
    refine mem_image.mpr ⟨l,by simp [V,lr,li],?_⟩
    rw [matchAt l li lr,key l li,ite_eq_left hl]
  have sub : U ⊆ {orbitKey a,orbitKey t} := by
    intro b hb
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hb
    obtain ⟨li,hl⟩ := mem_erase.mp hl
    rw [matchAt l li (mem_erase.mp hl).1,key l li]
    split <;> simp
  refine mem_biUnion.mpr ⟨orbitKey a,?_,?_⟩
  · unfold candidateKeys
    dsimp only
    split
    · exact image_mono (fun l => orbitKey (z l)) (erase_subset i V) mem
    · rename_i large
      have ne : orbitKey a ≠ orbitKey t := by
        intro eq
        have pair : K ⊆ {orbitKey a,orbitKey (z i)} := by
          intro b hb
          obtain ⟨l,hl,rfl⟩ := mem_image.mp hb
          by_cases li : l = i
          · simp [li]
          have h := sub (mem_image.mpr ⟨l,mem_erase.mpr ⟨li,hl⟩,rfl⟩)
          exact mem_insert.mpr (Or.inl (by simpa [← eq] using h))
        exact large ((card_le_card pair).trans card_le_two)
      refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨by simp [ir],?_⟩,mem_erase.mpr ⟨by rwa [first],
        mem_insert_of_mem mem⟩⟩
      exact (card_le_card (insert_subset (by simp [first]) sub)).trans card_le_two
  · rcases le_total a a.rev with e | e
    · simp [orbitKey,min_eq_left e]
    · simp [orbitKey,min_eq_right e]

private lemma sign_mismatch {s w : Fin d → Bool} {r i : Fin d}
    {z : Fin d → Fin k} {c : Bool} (same : s i = w i)
    (us : s ∉ endpoints r z) (uw : w ∉ endpoints r z)
    (near : ∀ l, l ≠ i → l ≠ r → readSigns c z l = s l) :
    readSigns c z i ≠ s i ∧ ∃ l, l ≠ r ∧ l ≠ i ∧ s l = w l := by
  have miss : readSigns c z i ≠ s i := by
    intro e
    exact us (endpoints_mem (c := c) fun l lr =>
      if li : l = i then by rw [li,e] else near l li lr)
  refine ⟨miss,?_⟩
  by_contra! no
  apply uw
  apply endpoints_mem (c := !c)
  intro l lr
  rw [← read_flip]
  change (!(readSigns c z l)) = w l
  by_cases li : l = i
  · subst l; rw [← same]
    cases e : readSigns c z i <;> cases f : s i <;> simp_all
  · rw [near l li lr]
    have := no l lr li
    cases hs : s l <;> cases hw : w l <;> simp_all

/-- If an oriented parameter repeats outside the marked words, then
each common coordinate gives a tag, and two of the tags occur on
different surplus points. -/
private lemma repeated_tag (even : Even k) (h : CubeCover C)
    (r : Fin d) (A : Fin d → Finset (Fin d → Fin k))
    (core : ∀ i, CoreAt (A i) i) (g : Fin d → (Fin d → Fin k) → Fin d → Fin k)
    (matched : ∀ i, ∀ y ∈ C \ A i, ∃ z ∈ C \ A r,
      g i z = y ∧ ∀ l, l ≠ i → l ≠ r → z l = y l)
    {s w : Fin d → Bool} {a : Fin k} (hs : diagonal s a ∈ C) (hw : diagonal w a ∈ C)
    (us : ∀ z ∈ C \ A r, s ∉ endpoints r z)
    (uw : ∀ z ∈ C \ A r, w ∉ endpoints r z)
    (diff : s r ≠ w r) (same : ∃ i, s i = w i) :
    2 ≤ #((C \ A r).filter fun z => a ∈ axisTags r g z) := by
  have ne : s ≠ w := fun e => diff (congrFun e r)
  let S := univ.filter fun i => s i ≠ w i
  obtain ⟨moving,first,second⟩ := join_signs ne a
  let D := (C \ A r).filter fun z => a ∈ axisTags r g z
  have charge (i) (hi : s i = w i) :
      ∃ z ∈ D, readSigns (half a) z i ≠ s i ∧
        (∃ l, l ≠ r ∧ l ≠ i ∧ s l = w l) ∧
        ∀ l, l ≠ r → l ≠ i → s l = w l → readSigns (half a) z l = s l := by
    have ir : i ≠ r := by rintro rfl; contradiction
    obtain ⟨y,hy,t,ht⟩ := surplus_witness (cube_faces h) i (core i) _ S s moving
      (by simp [S,hi]) (reflection_free even a) (second.symm ▸ hw) (first.symm ▸ hs)
    obtain ⟨z,hz,eq,e⟩ := matched i y hy
    subst y
    have near (l) (li : l ≠ i) (lr : l ≠ r) :
        readSigns (half a) z l =
        readSigns (half a) (cubeLine (diagonal s a) S s t) l := by
      simp only [readSigns,e l li lr,ht l li]
    have info : readSigns (half a) z i ≠ s i ∧ (∃ l, l ≠ r ∧ l ≠ i ∧ s l = w l) ∧
        ∀ l, l ≠ r → l ≠ i → s l = w l → readSigns (half a) z l = s l := by
      rcases read_line even s w a t with u | u
      · have fit l li lr := (near l li lr).trans (congrFun u l)
        obtain ⟨miss,ex⟩ := sign_mismatch hi (us _ hz) (uw _ hz) fit
        exact ⟨miss,ex,fun l lr li _ => fit l li lr⟩
      · have fit l li lr := (near l li lr).trans (congrFun u l)
        obtain ⟨miss,l,lr,li,hl⟩ := sign_mismatch hi.symm (uw _ hz) (us _ hz) fit
        exact ⟨by rwa [hi],⟨l,lr,li,hl.symm⟩,fun j jr ji h => (fit j ji jr).trans h.symm⟩
    exact ⟨z,mem_filter.mpr ⟨hz,tag_of_witness r i ir g z diff info.2.1 ht e⟩,info⟩
  obtain ⟨i,hi⟩ := same
  obtain ⟨z,hz,_,⟨j,jr,ji,hj⟩,rest⟩ := charge i hi
  obtain ⟨v,hv,miss,_⟩ := charge j hj
  by_contra! few
  change #D < 2 at few
  have eq := card_le_one.mp (show #D ≤ 1 by omega) z hz v hv
  exact miss (eq ▸ rest j jr ji hj)

private lemma count_repeats (hd : 5 ≤ d) (r : Fin d)
    (g : Fin d → (Fin d → Fin k) → Fin d → Fin k)
    (D : Finset (Fin d → Fin k)) (P : Finset (Fin k))
    (twice : ∀ a ∈ P, 2 ≤ #(D.filter fun z => a ∈ axisTags r g z)) :
    #P ≤ 2 * #D := by
  have le (z) (_ : z ∈ D) : #(P.filter fun a => a ∈ axisTags r g z) ≤ 4 :=
    (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (tag_size hd r g z)
  have total : (∑ _a ∈ P, 2) ≤ ∑ _z ∈ D, 4 := by
    refine (sum_le_sum twice).trans (le_trans ?_ (sum_le_sum le))
    simp only [card_filter]
    exact (sum_comm).le
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  omega

private lemma reference_axis_bound (even : Even k) (hk : 0 < k) (hd : 5 ≤ d)
    (h : CubeCover C) : 2^d ≤ k + 6*(#C - k^(d-1)) := by
  choose A sub core using choose_core h hk
  let r : Fin d := ⟨0,by omega⟩
  choose g matched using fun i => match_surplus hk (sub i) (sub r) (core i) (core r)
  let D := C \ A r
  let M := D.biUnion (endpoints r)
  let V := Mᶜ
  have few : #M ≤ #D * 4 := by
    have le : #M ≤ ∑ _z ∈ D, 4 :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le.trans (by simp))
    rwa [sum_const,smul_eq_mul] at le
  have safe (s) (hs : s ∈ V) (z) (hz : z ∈ D) : s ∉ endpoints r z :=
    fun mem => mem_compl.mp hs (mem_biUnion.mpr ⟨z,hz,mem⟩)
  obtain ⟨f,hf,flip⟩ := diagonal_choice h (by omega) hk
  have unique (s) (hs : s ∈ V) (w) (hw : w ∈ V) (eq : f s = f w)
      (same : s r = w r) : s = w := by
    by_contra ne
    obtain ⟨z,hz,e⟩ := off_witness even h (hf s) (eq.symm ▸ hf w) ne r (core r) same
    exact e.elim (fun u => safe s hs z hz (endpoints_mem u))
      (fun u => safe w hw z hz (endpoints_mem u))
  let X := V.filter fun s => s r = true
  let Y := V.filter fun s => ¬s r = true
  have split : #X + #Y = #V := card_filter_add_card_filter_not _
  have left : #(X.image f) = #X := card_image_of_injOn (by
    intro s hs w hw eq
    exact unique _ (mem_filter.mp hs).1 _ (mem_filter.mp hw).1 eq
      ((mem_filter.mp hs).2.trans (mem_filter.mp hw).2.symm))
  have right : #(Y.image f) = #Y := card_image_of_injOn (by
    intro s hs w hw eq
    obtain ⟨hs,es⟩ := mem_filter.mp hs
    obtain ⟨hw,ew⟩ := mem_filter.mp hw
    exact unique _ hs _ hw eq (by cases e : s r <;> cases u : w r <;> simp_all))
  have bound : #(X.image f ∩ Y.image f) ≤ 2 * #D := by
    apply count_repeats hd r g D
    intro a ha
    obtain ⟨hs,hw⟩ := mem_inter.mp ha
    obtain ⟨s,hs,es⟩ := mem_image.mp hs
    obtain ⟨w,hw,ew⟩ := mem_image.mp hw
    obtain ⟨hs,ts⟩ := mem_filter.mp hs
    obtain ⟨hw,tw⟩ := mem_filter.mp hw
    exact repeated_tag even h r A core g matched (es ▸ hf s) (ew ▸ hf w)
      (safe _ hs) (safe _ hw) (fun e => tw (e.symm.trans ts))
      (common_bit even flip (es.trans ew.symm))
  have total := card_union_add_card_inter (X.image f) (Y.image f)
  have le := card_le_univ (X.image f ∪ Y.image f)
  rw [Fintype.card_fin] at le
  have card : #D = #C - k^(d-1) := by
    unfold D
    rw [card_sdiff_of_subset (sub r),core_size (core r) hk]
  have v : #V + #M = 2^d := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using card_compl_add_card M
  omega

/-- A dimension-independent linear bound for every even alphabet. -/
theorem cube_linear_bound (even : Even k) (hk : 0 < k) (hd : 0 < d)
    (h : CubeCover C) : 2^d ≤ k + 6*(#C - k^(d-1)) := by
  by_cases big : 5 ≤ d
  · exact reference_axis_bound even hk big h
  have axis := cube_lower h hd hk
  by_cases tight : #C = k^(d-1)
  · have := cube_surplus_bound even hk hd h
    rw [tight,Nat.sub_self,mul_zero] at this
    omega
  have two : 2 ≤ k := by obtain ⟨v,hv⟩ := even; omega
  by_cases small : d ≤ 3
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    omega
  have four : d = 4 := by omega
  subst d
  by_cases one : #C = k^(4-1)+1
  · have := single_surplus even hk (by decide) h one
    omega
  by_cases low : k + (4+2) < 2^4
  · have := even_cube_three even hk (by decide) h low
    omega
  omega

theorem dyadic_linear_surplus {m : ℕ} (hm : 1 ≤ m)
    {C : Finset (Fin (m+1) → Fin (2^m))} (h : CubeCover C) :
    2^m ≤ 6*(#C - (2^m)^m) := by
  have even : Even (2^m : ℕ) := Even.pow_of_ne_zero even_two (by omega : m ≠ 0)
  have le := cube_linear_bound even (Nat.pow_pos (by decide)) (by omega) h
  rw [pow_succ,Nat.add_sub_cancel] at le
  omega

/-- The first nonzero jump is between k/6 and k-1, uniformly in m. -/
theorem moser_linear_jump {m : ℕ} (hm : 1 ≤ m) :
    let J := 2^m * moser m (2^m) - moser (m+1) (2^m)
    2^m ≤ 6*J ∧ J ≤ 2^m-1 := by
  obtain ⟨C,hC,eq,_⟩ := moser_cover (m+1) (show 0 < 2^m from Nat.pow_pos (by decide))
  have lo := dyadic_linear_surplus hm hC
  have t := congrArg (fun n => 2^m * n) (moser_dyadic hm hm le_rfl)
  rw [Nat.mul_add,← pow_succ',← pow_succ',Nat.sub_add_cancel hm] at t
  dsimp only
  exact ⟨by omega,(moser_first_jump hm).2.2⟩

/-! ### Sparse surplus tables -/

/-- Four surplus points in dimension four. Unless the tables lift
or split into one word and a star, every layer has at most k²+2 hits.
The axis selections can be arbitrary. -/
theorem four_surplus_layers {C : Finset (Fin 4 → Fin k)} (hk : 0 < k)
    (size : #C = k^3+4) (A : Fin 4 → Finset (Fin 4 → Fin k))
    (sub : ∀ i, A i ⊆ C) (core : ∀ i, CoreAt (A i) i) :
    let D := fun i => C \ A i
    ProjectionLift D 4 ∨ StarRemainder D 4 ∨
      ∀ (r : Fin 4) (a : Fin k), #(C.filter fun x => x r = a) ≤ k^2+2 := by
  dsimp only
  rw [← or_assoc]
  by_cases layers : ∀ (r : Fin 4) (a : Fin k), #(C.filter fun x => x r = a) ≤ k^2+2
  · exact Or.inr layers
  push Not at layers
  obtain ⟨r,a,large⟩ := layers
  obtain ⟨i,ir,_⟩ := spare_index (d := 4) (by decide) r r r
  let P (x : Fin 4 → Fin k) := x r = a
  have layer : CoreAt (univ.filter P) r := by
    refine ⟨fun x => ⟨a,by simp [P]⟩,?_⟩
    intro x u v hu hv
    simp only [mem_filter,P,update_self] at hu hv
    exact hu.2.trans hv.2.symm
  have count : #((A i).filter P) = k^2 := by
    apply Nat.eq_of_mul_eq_mul_right hk
    rw [core_count (core i) P (by simp [P,ir]),core_size layer hk,← pow_succ]
  have diff : (C \ A i).filter P = C.filter P \ (A i).filter P := by
    ext
    simp only [mem_filter,mem_sdiff]
    tauto
  left
  refine classify_four_dominant rfl ?_ ?_ (i := i) (r := r) (a := a) ir.symm ?_
  · intro j l Q dec hj hl
    exact common_projection hk (sub j) (sub l) (core j) (core l) Q hj hl
  · intro j
    rw [card_sdiff_of_subset (sub j),core_size (core j) hk,size]
    exact Nat.add_sub_cancel_left _ _
  · change 3 ≤ #((C \ A i).filter P)
    rw [diff,card_sdiff_of_subset (filter_subset_filter P (sub i)),count]
    change k^2+2 < #(C.filter P) at large
    omega


/-- The three surplus rows of arbitrary axis selections either lift
to three words or form the exceptional four-dimensional star. -/
theorem cube_three_projections (hk : 0 < k) (hd : 4 ≤ d)
    (size : #C = k^(d-1)+3) (A : Fin d → Finset (Fin d → Fin k))
    (sub : ∀ i, A i ⊆ C)
    (hit : ∀ i x, ∃ t, update x i t ∈ A i)
    (one : ∀ i x t u, update x i t ∈ A i → update x i u ∈ A i → t = u) :
    let D := fun i => C \ A i
    ProjectionTriple D ∨ (d = 4 ∧ ProjectionStar D) := by
  have core (i) : CoreAt (A i) i := ⟨hit i,one i⟩
  apply classify_three_projections hd
  · intro i j P dec hi hj
    exact common_projection hk (sub i) (sub j) (core i) (core j) P hi hj
  · intro i
    rw [card_sdiff_of_subset (sub i),core_size (core i) hk,size,Nat.add_sub_cancel_left]

private lemma single_neighbour {s : Fin d → Bool} {H : Finset (Fin d → Bool)}
    (out : s ∉ sharedNeighbours H) {i j} {p q : Fin d → Bool}
    (hp : p ∈ H) (hq : q ∈ H) (hi : s = switchBit i p) (hj : s = switchBit j q) :
    i = j := by
  have dist (l : Fin d) (z : Fin d → Bool) : bitDistance z (switchBit l z) = 1 := by
    apply card_eq_one.mpr
    refine ⟨l,?_⟩
    ext a
    by_cases e : a = l <;> simp [switchBit,e]
  by_cases pq : p = q
  · subst q
    by_contra ne
    have e := congrFun (hi.symm.trans hj) i
    simp [switchBit,ne] at e
  exact (out (mem_filter.mpr ⟨mem_univ _,p,hp,q,hq,pq,by rw [hi,dist],by rw [hj,dist]⟩)).elim

private lemma last_opposite {s w : Fin d → Bool} {H : Finset (Fin d → Bool)}
    (same : ∃ i, s i = w i)
    (fit : ∀ i, s i = w i → ∃ p ∈ H, Off i p s ∨ Off i p w)
    (us : s ∉ H) (uw : w ∉ H) (fs : flipSigns s ∉ H) (fw : flipSigns w ∉ H)
    (ns : s ∉ sharedNeighbours H) (nw : w ∉ sharedNeighbours H) :
    ∃ p ∈ H, flipSigns p ∈ H ∧ ∃ i j, s = switchBit i p ∧ w = switchBit j (flipSigns p) := by
  have links (i) (hi : s i = w i) : ∃ p ∈ H, Linked i p s w := by
    obtain ⟨p,hp,e⟩ := fit i hi
    exact ⟨p,hp,e.imp (fun u => off_switch u (fun e => us (e.symm ▸ hp)))
      (fun u => off_switch u (fun e => uw (e.symm ▸ hp)))⟩
  obtain ⟨i,hi⟩ := same
  obtain ⟨p,hp,first⟩ := fit i hi
  have second : ∃ j, s j = w j ∧ i ≠ j := by
    by_contra! unique
    have bad := forced_sign (v := p) ⟨i,hi⟩ (fun j hj => (unique j hj) ▸ first)
    rcases bad with e | e | e | e <;> subst p <;> contradiction
  obtain ⟨j,hj,ij⟩ := second
  have pair : ∃ i j, i ≠ j ∧ s i = w i ∧ s j = w j ∧
      ∃ p ∈ H, ∃ q ∈ H, s = switchBit i p ∧ w = switchBit j q := by
    obtain ⟨p,hp,h₁ | h₁⟩ := links i hi <;> obtain ⟨q,hq,h₂ | h₂⟩ := links j hj
    · exact (ij (single_neighbour ns hp hq h₁ h₂)).elim
    · exact ⟨i,j,ij,hi,hj,p,hp,q,hq,h₁,h₂⟩
    · exact ⟨j,i,ij.symm,hj,hi,q,hq,p,hp,h₂,h₁⟩
    · exact (ij (single_neighbour nw hp hq h₁ h₂)).elim
  obtain ⟨a,b,ab,ha,hb,u,hu,v,hv,es,ew⟩ := pair
  have eq : v = flipSigns u := by
    apply link_opposite ab es ew
    intro l
    refine ⟨fun h => ?_,?_⟩
    · obtain ⟨z,hz,e | e⟩ := links l h
      · exact Or.inl (single_neighbour ns hz hu e es)
      · exact Or.inr (single_neighbour nw hz hv e ew)
    · rintro (rfl | rfl) <;> assumption
  subst v
  exact ⟨u,hu,hv,a,b,es,ew⟩

private lemma opposite_budget (hd : 5 ≤ d) (p q t : Fin d → Bool) :
    let H := ({p,q,t} : Finset (Fin d → Bool))
    ∃ N : Finset (Fin d → Bool), 2*(#H + #(sharedNeighbours H)) + #N ≤ d+10 ∧
      ∀ u ∈ H, flipSigns u ∈ H → ∀ i j,
        (switchBit i u ∈ N ∨ switchBit j (flipSigns u) ∈ N) ∧
        (flipSigns (switchBit i u) ∈ N ∨ flipSigns (switchBit j (flipSigns u)) ∈ N) := by
  intro H
  have le : #H ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  by_cases has : ∃ u ∈ H, flipSigns u ∈ H
  case neg =>
    have small : #(sharedNeighbours H) ≤ 4 := three_shared_bound p q t
    exact ⟨∅,by rw [card_empty]; omega,fun u hu hv => (has ⟨u,hu,hv⟩).elim⟩
  obtain ⟨u,hu,hv⟩ := has
  have nofix (v : Fin d → Bool) : v ≠ flipSigns v := by
    intro e
    have := congrFun e (⟨0,by omega⟩ : Fin d)
    simp [flipSigns] at this
  have form : ∃ w, H = {u,flipSigns u,w} := by
    let A : Finset _ := {u,flipSigns u}
    have sub : A ⊆ H := insert_subset hu (singleton_subset_iff.mpr hv)
    have few : #(H \ A) ≤ 1 := by
      rw [card_sdiff_of_subset sub,show #A = 2 by simp [A,nofix u]]
      omega
    rcases (H \ A).eq_empty_or_nonempty with e | ⟨w,hw⟩
    · have eq := Subset.antisymm (sdiff_eq_empty_iff_subset.mp e) sub
      exact ⟨u,by rw [eq]; ext; simp [A]; tauto⟩
    · refine ⟨w,Subset.antisymm ?_ (insert_subset hu (insert_subset hv
        (singleton_subset_iff.mpr (mem_sdiff.mp hw).1)))⟩
      intro v h
      by_cases e : v ∈ A
      · simp [A] at e
        simp; tauto
      · have := card_le_one.mp few v (mem_sdiff.mpr ⟨h,e⟩) w hw
        simp [this]
  obtain ⟨w,eq⟩ := form
  have small : #(sharedNeighbours H) ≤ 2 := by rw [eq]; exact antipodal_shared_bound hd u w
  let N := univ.image fun i => switchBit i u
  have sn : #N ≤ d := card_image_le.trans (card_fin d).le
  refine ⟨N,by omega,?_⟩
  intro v hv hf i j
  have mem (l) : switchBit l u ∈ N := mem_image.mpr ⟨l,mem_univ _,rfl⟩
  have split : v = u ∨ v = flipSigns u := by
    rw [eq] at hv hf
    simp only [mem_insert,mem_singleton] at hv hf
    have a : flipSigns v = u → v = flipSigns u := fun h => by rw [← h,flip_flip]
    have b : flipSigns v = flipSigns u → v = u := fun h => by
      simpa only [flip_flip] using congrArg flipSigns h
    have := nofix v
    grind
  rcases split with rfl | e
  · exact ⟨Or.inl (mem i),Or.inr (by rw [switch_flip,flip_flip]; exact mem j)⟩
  · rw [e,flip_flip]
    exact ⟨Or.inr (mem j),Or.inl (by rw [switch_flip,flip_flip]; exact mem i)⟩

private lemma three_marks (hd : 5 ≤ d) (p q t : Fin d → Bool) :
    let H := ({p,q,t} : Finset (Fin d → Bool))
    ∃ B : Finset (Fin d → Bool), #B ≤ d+10 ∧
      ∀ s w, (∃ i, s i = w i) →
      (∀ i, s i = w i → ∃ u ∈ H, Off i u s ∨ Off i u w) →
      (s ∈ B ∨ w ∈ B) ∧ (flipSigns s ∈ B ∨ flipSigns w ∈ B) := by
  intro H
  obtain ⟨N,budget,extra⟩ := opposite_budget hd p q t
  let U := H ∪ sharedNeighbours H
  let B := (U ∪ U.image flipSigns) ∪ N
  have le : #B ≤ d+10 := by
    have h₁ : #U ≤ #H + #(sharedNeighbours H) := card_union_le _ _
    have h₂ : #(U.image flipSigns) ≤ #U := card_image_le
    have := card_union_le U (U.image flipSigns)
    apply (card_union_le _ _).trans
    change 2*(#H + #(sharedNeighbours H)) + #N ≤ d+10 at budget
    omega
  have both (s) (h : s ∈ U) : s ∈ B ∧ flipSigns s ∈ B :=
    ⟨mem_union_left _ (mem_union_left _ h),
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h))⟩
  refine ⟨B,le,?_⟩
  intro s w same fit
  by_cases us : s ∈ U
  · exact ⟨Or.inl (both _ us).1,Or.inl (both _ us).2⟩
  by_cases uw : w ∈ U
  · exact ⟨Or.inr (both _ uw).1,Or.inr (both _ uw).2⟩
  by_cases fs : flipSigns s ∈ H
  · have e := both _ (mem_union_left _ fs)
    rw [flip_flip] at e
    exact ⟨Or.inl e.2,Or.inl e.1⟩
  by_cases fw : flipSigns w ∈ H
  · have e := both _ (mem_union_left _ fw)
    rw [flip_flip] at e
    exact ⟨Or.inr e.2,Or.inr e.1⟩
  rw [show U = H ∪ sharedNeighbours H from rfl,mem_union,not_or] at us uw
  obtain ⟨v,hv,hf,i,j,rfl,rfl⟩ := last_opposite same fit us.1 uw.1 fs fw us.2 uw.2
  obtain ⟨a,b⟩ := extra v hv hf i j
  exact ⟨a.imp (mem_union_right _) (mem_union_right _),
    b.imp (mem_union_right _) (mem_union_right _)⟩

/-- Three surplus points cannot account for more than d+10 missing
oriented parameters once every table lifts to three words. -/
theorem triple_surplus (even : Even k) (hk : 0 < k) (hd : 5 ≤ d)
    (h : CubeCover C) (size : #C = k^(d-1)+3) : 2^d ≤ k+(d+10) := by
  choose A sub core using choose_core h hk
  have tri := cube_three_projections hk (by omega) size A sub
    (fun i => (core i).1) (fun i => (core i).2)
  obtain ⟨P,Q,T,rows⟩ := tri.resolve_right (fun e => by have := e.1; omega)
  let H := ({readSigns false P,readSigns false Q,readSigns false T} : Finset _)
  obtain ⟨B,le,stop⟩ := three_marks hd (readSigns false P) (readSigns false Q) (readSigns false T)
  obtain ⟨f,hf,flip⟩ := diagonal_choice h (by omega) hk
  refine (count_signs B f ?_).trans (Nat.add_le_add_left le k)
  intro s w eq ne
  have same := common_bit even flip eq
  let norm (v : Fin d → Bool) := if half (f s) then flipSigns v else v
  have bits (i) : norm s i = norm w i ↔ s i = w i := by
    cases e : half (f s) <;> simp [norm,flipSigns,e]
  have fit (i) (hi : norm s i = norm w i) :
      ∃ u ∈ H, Off i u (norm s) ∨ Off i u (norm w) := by
    obtain ⟨z,hz,wit⟩ := off_witness even h (hf s) (eq.symm ▸ hf w) ne i (core i) ((bits i).mp hi)
    obtain ⟨x,y,v,form,hx,hy,hv⟩ := rows i
    have use (p) (hp : readSigns false p ∈ H) (proj : AgreesOff i z p) :
        ∃ u ∈ H, Off i u (norm s) ∨ Off i u (norm w) := by
      have move (b) (hb : Off i (readSigns (half (f s)) z) b) :
          Off i (readSigns false p) (norm b) := by
        intro l li
        have e := hb l li
        cases c : half (f s) <;> simp [norm,c,readSigns,flipSigns,proj l li] at e ⊢
        · exact e
        · rw [← e]
      exact ⟨_,hp,wit.imp (move s) (move w)⟩
    change C \ A i = {x,y,v} at form
    rw [form,mem_insert,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact use P (by simp [H]) hx
    · exact use Q (by simp [H]) hy
    · exact use T (by simp [H]) hv
  obtain ⟨l,hl⟩ := same
  have both := stop (norm s) (norm w) ⟨l,(bits l).mpr hl⟩ fit
  cases e : half (f s)
  · simpa only [norm,e,Bool.false_eq_true,ite_false] using both.1
  · simpa [norm,e,flip_flip] using both.2

theorem even_cube_four (even : Even k) (hk : 0 < k) (hd : 5 ≤ d)
    (h : CubeCover C) (small : k+(d+10) < 2^d) : k^(d-1)+4 ≤ #C := by
  have first := even_cube_three even hk (by omega) h (by omega)
  have ne : #C ≠ k^(d-1)+3 := fun e => (not_le.mpr small) (triple_surplus even hk hd h e)
  omega

theorem cube_sixteen_first_lower {C : Finset (Fin 5 → Fin 16)} (h : CubeCover C) :
    65540 ≤ #C := even_cube_four (by decide) (by decide) (by decide) h (by decide)

theorem moser_sixteen_first :
    983025 ≤ moser 5 16 ∧ moser 5 16 ≤ 983036 := by
  obtain ⟨C,hC,eq,_⟩ := moser_cover 5 (show 0 < 16 by decide)
  have lo := cube_sixteen_first_lower hC
  have top := (moser_linear_jump (show 1 ≤ 4 by decide)).2
  have base := moser_dyadic (show 0 < 4 by decide) (show 0 < 4 by decide) le_rfl
  change moser 5 16 + #C = 1048576 at eq
  rw [show (2:ℕ)^4 = 16 by decide,show 4+1 = 5 by decide] at top
  rw [show (2:ℕ)^4 = 16 by decide] at base
  rw [show (16:ℕ)^(4-1) = 4096 by decide,show (16:ℕ)^4 = 65536 by decide] at base
  omega

/-- Uniform lower bound combining the three-point obstruction and
the incidence bound for a single reference axis. -/
theorem moser_first_refined {m : ℕ} (hm : 4 ≤ m) :
    let J := 2^m * moser m (2^m) - moser (m+1) (2^m)
    max 4 ((2^m+5)/6) ≤ J ∧ J ≤ 2^m-1 := by
  have gap : m+11 < 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have pos : 0 < m := by omega
  have even : Even (2^m : ℕ) := Even.pow_of_ne_zero even_two (by omega : m ≠ 0)
  have hk : 0 < 2^m := Nat.pow_pos (by decide)
  obtain ⟨C,hC,eq,_⟩ := moser_cover (m+1) hk
  have lo := even_cube_four even hk (by omega) hC (by rw [pow_succ]; omega)
  rw [Nat.add_sub_cancel] at lo
  have t := congrArg (fun n => 2^m * n) (moser_dyadic pos pos le_rfl)
  rw [Nat.mul_add,← pow_succ',← pow_succ',Nat.sub_add_cancel pos] at t
  obtain ⟨linear,upper⟩ := moser_linear_jump pos
  dsimp only
  exact ⟨by omega,upper⟩

/-! ### Consequences for powers of two -/

theorem dyadic_first_surplus {m : ℕ} (hm : 3 ≤ m)
    {C : Finset (Fin (m+1) → Fin (2^m))} (h : CubeCover C) :
    (2^m)^m + 3 ≤ #C ∧ 2^m ≤ 4*(m+1)*(#C - (2^m)^m) := by
  have gap : m+3 < 2^m := by
    clear h C
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ n h ih => rw [pow_succ]; omega
  have even : Even (2^m : ℕ) := Even.pow_of_ne_zero even_two (by omega : m ≠ 0)
  have hk : 0 < 2^m := Nat.pow_pos (by decide)
  have one := even_cube_three even hk (by omega) h (by rw [pow_succ]; omega)
  have two := cube_surplus_bound even hk (by omega) h
  rw [pow_succ] at two
  rw [Nat.add_sub_cancel] at one two
  exact ⟨one,by omega⟩

theorem dyadic_second_surplus {m : ℕ} (hm : 1 ≤ m)
    {C : Finset (Fin (m+2) → Fin (2^m))} (h : CubeCover C) :
    (2^m)^2 ≤ 4*(#C - (2^m)^(m+1)) := by
  have even : Even (2^m : ℕ) := Even.pow_of_ne_zero even_two (by omega : m ≠ 0)
  have le := layer_surplus_bound (d := m+1) even (Nat.pow_pos (by decide)) (by omega) h
  rw [pow_succ, Nat.mul_right_comm] at le
  rw [pow_two]
  omega

theorem moser_jump_bounds {m : ℕ} (hm : 3 ≤ m) :
    let J := 2^m * moser m (2^m) - moser (m+1) (2^m)
    3 ≤ J ∧ 2^m ≤ 4*(m+1)*J ∧ J ≤ 2^m-1 := by
  have pos : 0 < m := by omega
  obtain ⟨C,hC,eq,_⟩ := moser_cover (m+1) (show 0 < 2^m from Nat.pow_pos (by decide))
  obtain ⟨lo,le⟩ := dyadic_first_surplus hm hC
  have t := congrArg (fun n => 2^m * n) (moser_dyadic pos pos le_rfl)
  rw [Nat.mul_add,← pow_succ',← pow_succ',Nat.sub_add_cancel pos] at t
  have e : 2^m * moser m (2^m) - moser (m+1) (2^m) = #C - (2^m)^m := by omega
  dsimp only
  exact ⟨by omega,by rw [e]; exact le,(moser_first_jump pos).2.2⟩

theorem moser_eight_refined : 3577 ≤ moser 4 8 ∧ moser 4 8 ≤ 3581 := by
  obtain ⟨C,hC,eq,_⟩ := moser_cover 4 (show 0 < 8 by decide)
  have := cube_eight_lower hC
  exact ⟨moser_eight.2.1,by omega⟩

theorem cube_sixteen_lower {C : Finset (Fin 6 → Fin 16)} (h : CubeCover C) :
    1048640 ≤ #C := by
  have le := dyadic_second_surplus (show 1 ≤ 4 by decide) h
  change 16^2 ≤ 4*(#C - 16^5) at le
  omega

end MixedVanDerWaerden
