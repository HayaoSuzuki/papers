module
public import MixedVanDerWaerden.Lines

/-! Reconstruction of three-point projections with multiplicities.
An entry of D i is a row whose coordinate i is ignored. Distinct
entries may give identical rows after projection. -/

@[expose] public section
noncomputable section
namespace MixedVanDerWaerden
open Finset Function

variable {k d n : ℕ}

/-- The two tables have equal counts for every test that ignores
the two missing coordinates. -/
def CompatibleProjections (D : Fin d → Finset (Fin d → Fin k)) : Prop :=
  ∀ i j (P : (Fin d → Fin k) → Prop) [DecidablePred P],
    (∀ x u, P (update x i u) ↔ P x) → (∀ x u, P (update x j u) ↔ P x) →
    #((D i).filter P) = #((D j).filter P)

def AgreesOff (i : Fin d) (x p : Fin d → Fin k) : Prop :=
  ∀ l, l ≠ i → x l = p l

/-- Three words, with repetitions allowed, account for all the rows. -/
def ProjectionTriple (D : Fin d → Finset (Fin d → Fin k)) : Prop :=
  ∃ p q t : Fin d → Fin k, ∀ i, ∃ x y z, D i = {x,y,z} ∧
    AgreesOff i x p ∧ AgreesOff i y q ∧ AgreesOff i z t

/-- After omitting i, the rows are exactly the single-coordinate
changes of p toward q in the remaining coordinates. -/
def ProjectionStar (D : Fin d → Finset (Fin d → Fin k)) : Prop :=
  ∃ p q : Fin d → Fin k, (∀ l, p l ≠ q l) ∧
    ∀ i j, j ≠ i → ∃ x ∈ D i, AgreesOff i x (update p j (q j))

variable {D : Fin d → Finset (Fin d → Fin k)}

private def HasRow (D : Fin d → Finset (Fin d → Fin k)) : Prop :=
  ∃ p, ∀ i, ∃ x ∈ D i, AgreesOff i x p

private def Varies (D : Fin d → Finset (Fin d → Fin k)) (r : Fin d) : Prop :=
  ∃ i, r ≠ i ∧ ∃ x ∈ D i, ∃ y ∈ D i, x r ≠ y r

private lemma spare_coord (hd : 4 ≤ d) (r i : Fin d) :
    ∃ j, r ≠ j ∧ i ≠ j := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show #({r,i} : Finset _) < #(univ : Finset (Fin d)) from
      card_le_two.trans_lt (by rw [card_fin]; omega))
  exact ⟨j,by simpa [eq_comm] using hj⟩

private lemma another_row (con : CompatibleProjections D)
    (i j : Fin d) (x) (hx : x ∈ D i) :
    ∃ y ∈ D j, ∀ l, l ≠ i → l ≠ j → y l = x l := by
  classical
  let P (y : Fin d → Fin k) := ∀ l, l ≠ i → l ≠ j → y l = x l
  have eq := con i j P (by intro y u; simp [P,update_apply]; grind)
    (by intro y u; simp [P,update_apply]; grind)
  have pos : 0 < #((D i).filter P) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp [P]⟩⟩
  rw [eq] at pos
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact ⟨y,mem_filter.mp hy⟩

private lemma coordinate_count (con : CompatibleProjections D) {r i j : Fin d}
    (ri : r ≠ i) (rj : r ≠ j) (a : Fin k) :
    #((D i).filter fun x => x r = a) = #((D j).filter fun x => x r = a) :=
  con i j _ (by simp [ri]) (by simp [rj])

private lemma exists_varied (hd : 4 ≤ d) (con : CompatibleProjections D)
    (pos : ∀ j, (D j).Nonempty) (none : ¬ HasRow D) : ∃ r, Varies D r := by
  by_contra! same
  unfold Varies at same
  push Not at same
  have pick (r : Fin d) : ∃ a, ∀ i, r ≠ i → ∀ x ∈ D i, x r = a := by
    obtain ⟨j,rj,_⟩ := spare_coord hd r r
    obtain ⟨y,hy⟩ := pos j
    refine ⟨y r,?_⟩
    intro i ri x hx
    obtain ⟨z,hz,e⟩ := another_row con i j x hx
    exact (e r ri rj).symm.trans (same r j rj z hz y hy)
  choose p hp using pick
  apply none
  refine ⟨p,fun i => ?_⟩
  obtain ⟨x,hx⟩ := pos i
  exact ⟨x,hx,fun l li => hp l i li x hx⟩

private lemma singleton_letter (con : CompatibleProjections D)
    (small : ∀ i, #(D i) ≤ 3) {r} (varies : Varies D r) :
    ∃ a, ∀ j, r ≠ j → #((D j).filter fun z => z r = a) = 1 := by
  obtain ⟨i,ri,x,hx,y,hy,ne⟩ := varies
  let X := (D i).filter fun z => z r = x r
  let Y := (D i).filter fun z => z r = y r
  have dis : Disjoint X Y := disjoint_left.mpr fun z hz hw =>
    ne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2)
  have le := (card_le_card (show X ∪ Y ⊆ D i from
    union_subset (filter_subset _ _) (filter_subset _ _))).trans (small i)
  rw [card_union_of_disjoint dis] at le
  have px : 0 < #X := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have py : 0 < #Y := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  rcases (show #X = 1 ∨ #Y = 1 by omega) with e | e
  · exact ⟨x r,fun j rj => (coordinate_count con rj ri _).trans e⟩
  · exact ⟨y r,fun j rj => (coordinate_count con rj ri _).trans e⟩

/-- If the singleton rows glue except in table r and the common word
is absent there, a different neighbour is required for each j ≠ r. -/
private def Spokes (D : Fin d → Finset (Fin d → Fin k)) (r : Fin d)
    (p : Fin d → Fin k) (f : Fin d → Fin d → Fin k) : Prop :=
  ∀ j, j ≠ r → f j ∈ D r ∧ f j j ≠ p j ∧ ∀ l, l ≠ r → l ≠ j → f j l = p l

private lemma missing_spokes (hd : 4 ≤ d) (con : CompatibleProjections D)
    (small : ∀ i, #(D i) ≤ 3) (none : ¬ HasRow D) {r} (varies : Varies D r) :
    ∃ p f, Spokes D r p f := by
  obtain ⟨a,one⟩ := singleton_letter con small varies
  let _ : Nonempty (Fin k) := ⟨a⟩
  choose! x hx using fun j rj => card_eq_one.mp (one j rj)
  have hit (j) (rj : r ≠ j) : x j ∈ D j ∧ x j r = a :=
    mem_filter.mp (by rw [hx j rj]; simp : x j ∈ (D j).filter fun z => z r = a)
  have pick (l : Fin d) : ∃ b, ∀ j, r ≠ j → l ≠ j → x j l = b := by
    obtain ⟨i,ri,li⟩ := spare_coord hd r l
    refine ⟨x i l,?_⟩
    intro j rj lj
    obtain ⟨y,hy,e⟩ := another_row con j i (x j) (hit j rj).1
    have mem : y ∈ (D i).filter fun z => z r = a :=
      mem_filter.mpr ⟨hy,(e r rj ri).trans (hit j rj).2⟩
    rw [hx i ri,mem_singleton] at mem
    exact (e l lj li).symm.trans (congrFun mem l)
  choose p hp using pick
  have absent (y) (hy : y ∈ D r) : ¬AgreesOff r y p := by
    intro ok
    apply none
    refine ⟨p,fun j => ?_⟩
    by_cases rj : r = j
    · subst j; exact ⟨y,hy,ok⟩
    · exact ⟨x j,(hit j rj).1,fun l lj => hp l j rj lj⟩
  choose! f hf he using fun j (jr : j ≠ r) => another_row con j r (x j) (hit j jr.symm).1
  refine ⟨p,f,fun j jr => ?_⟩
  have same (l) (lr : l ≠ r) (lj : l ≠ j) : f j l = p l :=
    (he j jr l lj lr).trans (hp l j jr.symm lj)
  refine ⟨hf j jr,fun e => absent _ (hf j jr) ?_,same⟩
  intro l lr
  by_cases lj : l = j
  · rwa [lj]
  · exact same l lr lj

private lemma spoke_inj {r} {p : Fin d → Fin k} {f} (st : Spokes D r p f) :
    Set.InjOn f ↑(univ.erase r) := by
  intro i hi j hj eq
  have ir := (mem_erase.mp hi).1
  have jr := (mem_erase.mp hj).1
  by_contra ij
  exact (st i ir).2.1 ((congrFun eq i).trans ((st j jr).2.2 i ir ij))

private lemma spoke_fill (hd : d = 4) (size : ∀ i, #(D i) = 3)
    {r} {p : Fin d → Fin k} {f} (st : Spokes D r p f) :
    (univ.erase r).image f = D r := eq_of_subset_of_card_le
  (image_subset_iff.mpr fun i hi => (st i (mem_erase.mp hi).1).1)
  (by rw [card_image_of_injOn (spoke_inj st),size]; simp [hd])

private lemma spoke_count {r} {p : Fin d → Fin k} {f} (st : Spokes D r p f) :
    d-1 ≤ #(D r) := by
  have inj := spoke_inj st
  have le := card_le_card_of_injOn (s := univ.erase r) (t := D r) f
    (fun i hi => (st i (mem_erase.mp hi).1).1) inj
  simpa using le

private lemma small_has_row (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n) (pos : 0 < n) (small : n ≤ 3) (space : n < d-1) :
    HasRow D := by
  by_contra none
  obtain ⟨r,varies⟩ := exists_varied hd con (fun j => card_pos.mp (by rwa [size])) none
  obtain ⟨_,_,st⟩ := missing_spokes hd con (fun i => (size i).le.trans small) none varies
  exact (not_le.mpr space) ((spoke_count st).trans (size r).le)

/-- Removing one common row preserves all the marginal equalities. -/
private lemma peel_row (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n+1) (row : HasRow D) :
    ∃ (p : Fin d → Fin k) (x : Fin d → Fin d → Fin k), (∀ i, x i ∈ D i ∧ AgreesOff i (x i) p) ∧
      CompatibleProjections (fun i => (D i).erase (x i)) ∧
      ∀ i, #((D i).erase (x i)) = n := by
  obtain ⟨p,hp⟩ := row
  choose x hx he using hp
  refine ⟨p,x,fun i => ⟨hx i,he i⟩,?_,fun i => by
    rw [card_erase_of_mem (hx i),size,Nat.add_sub_cancel]⟩
  intro i j P dec hi hj
  have word (l) : update p l (x l l) = x l := by
    funext t
    by_cases tl : t = l
    · simp [tl]
    · simpa [tl] using (he l t tl).symm
  have a := hi p (x i i)
  have b := hj p (x j j)
  rw [word] at a b
  rw [filter_erase,filter_erase]
  by_cases h : P p
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hx i,a.mpr h⟩),
      card_erase_of_mem (mem_filter.mpr ⟨hx j,b.mpr h⟩),con i j P hi hj]
  · rw [erase_eq_of_notMem (fun m => h (a.mp (mem_filter.mp m).2)),
      erase_eq_of_notMem (fun m => h (b.mp (mem_filter.mp m).2)),con i j P hi hj]

private lemma triple_of_row (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = 3) (row : HasRow D) : ProjectionTriple D := by
  obtain ⟨p,x,hx,c₂,s₂⟩ := peel_row (n := 2) con size row
  obtain ⟨q,y,hy,c₁,s₁⟩ := peel_row (n := 1) c₂ s₂
    (small_has_row hd c₂ s₂ (by decide) (by decide) (by omega))
  obtain ⟨t,z,hz,_,s₀⟩ := peel_row (n := 0) c₁ s₁
    (small_has_row hd c₁ s₁ (by decide) (by decide) (by omega))
  refine ⟨p,q,t,fun i => ⟨x i,y i,z i,?_,(hx i).2,(hy i).2,(hz i).2⟩⟩
  have e := insert_erase (hz i).1
  rw [card_eq_zero.mp (s₀ i)] at e
  rw [← insert_erase (hx i).1,← insert_erase (hy i).1,← e]
  rfl

private lemma majority (hd : d = 4) (size : ∀ i, #(D i) = 3)
    {r} {p : Fin d → Fin k} {f} (st : Spokes D r p f) (l) (lr : l ≠ r) :
    #((D r).filter fun x => x l = p l) = 2 ∧
    ∀ x ∈ D r, x l ≠ p l → x = f l := by
  have fill := spoke_fill hd size st
  have only (x) (hx : x ∈ D r) (diff : x l ≠ p l) : x = f l := by
    rw [← fill] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases li : l = i
    · rw [li]
    · exact (diff ((st i (mem_erase.mp hi).1).2.2 l lr li)).elim
  have minority : (D r).filter (fun x => ¬x l = p l) = {f l} := by
    ext x
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => only _ h.1 h.2,fun h => h.symm ▸ ⟨(st l lr).1,(st l lr).2.1⟩⟩
  have total := card_filter_add_card_filter_not (s := D r) (fun x => x l = p l)
  rw [minority,card_singleton,size] at total
  exact ⟨by omega,only⟩

private lemma star_of_missing (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = 3) (none : ¬ HasRow D) : d = 4 ∧ ProjectionStar D := by
  have small (i) : #(D i) ≤ 3 := (size i).le
  obtain ⟨r,vr⟩ := exists_varied hd con (fun j => card_pos.mp (by rw [size]; decide)) none
  obtain ⟨u,v,st⟩ := missing_spokes hd con small none vr
  have le := (spoke_count st).trans (small r)
  have four : d = 4 := by omega
  have all (i) : Varies D i := by
    by_cases ir : i = r
    · rwa [ir]
    obtain ⟨j,rj,ij⟩ := spare_coord hd r i
    exact ⟨r,ir,v i,(st i ir).1,v j,(st j rj.symm).1,by
      rw [(st j rj.symm).2.2 i ir ij]; exact (st i ir).2.1⟩
  choose p f star using fun i => missing_spokes hd con small none (all i)
  have glue (l : Fin d) : ∃ a b : Fin k, a ≠ b ∧
      ∀ i, l ≠ i → p i l = a ∧ f i l l = b := by
    obtain ⟨j,lj,_⟩ := spare_coord hd l l
    have distinct := (star j l lj).2.1
    refine ⟨p j l,f j l l,distinct.symm,?_⟩
    intro i li
    obtain ⟨_,only⟩ := majority four size (star i) l li
    have other := (coordinate_count con li lj (p j l)).trans
      (majority four size (star j) l lj).1
    have e : p i l = p j l := by
      by_contra ne
      have le : #((D i).filter fun x => x l = p j l) ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hx,ex⟩ := mem_filter.mp hx
        obtain ⟨hy,ey⟩ := mem_filter.mp hy
        exact (only x hx (by rw [ex]; exact Ne.symm ne)).trans
          (only y hy (by rw [ey]; exact Ne.symm ne)).symm
      omega
    obtain ⟨x,hx,h⟩ := another_row con j i (f j l) (star j l lj).1
    have matchAt := h l lj li
    have eq := only x hx (by rw [matchAt,e]; exact distinct)
    exact ⟨e,eq ▸ matchAt⟩
  choose a b ne e using glue
  refine ⟨four,a,b,ne,fun i j ji => ⟨f i j,(star i j ji).1,?_⟩⟩
  intro l li
  by_cases lj : l = j
  · subst l; simpa using (e j i ji).2
  · rw [update_of_ne lj,(star i j ji).2.2 l li lj,(e l i li).1]

/-- A compatible family of three-row tables either comes from three
words or is the exceptional family of neighbours in dimension four. -/
theorem classify_three_projections (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = 3) : ProjectionTriple D ∨ (d = 4 ∧ ProjectionStar D) := by
  by_cases row : HasRow D
  · exact Or.inl (triple_of_row hd con size row)
  · exact Or.inr (star_of_missing hd con size row)

/-- In dimension four the exceptional case cannot also be a triple.
A common word would have exactly one deviation after every deletion. -/
theorem star_not_triple (hd : d = 4) (size : ∀ i, #(D i) = 3)
    (star : ProjectionStar D) : ¬ ProjectionTriple D := by
  obtain ⟨p,q,diff,rows⟩ := star
  rintro ⟨u,v,w,triple⟩
  let _ : Nonempty (Fin k) := ⟨p ⟨0,by omega⟩⟩
  have one (i) : ∃ j, j ≠ i ∧ u j ≠ p j ∧ ∀ l, l ≠ i → l ≠ j → u l = p l := by
    choose! f hf he using rows i
    have st : Spokes D i p f := by
      intro j ji
      refine ⟨hf j ji,?_,?_⟩
      · simpa [he j ji j ji] using (diff j).symm
      · intro l li lj
        simpa [lj] using he j ji l li
    obtain ⟨x,y,z,e,hx,_⟩ := triple i
    have mem : x ∈ (univ.erase i).image f := by
      rw [spoke_fill hd size st,e]; simp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    have ji := (mem_erase.mp hj).1
    refine ⟨j,ji,by rw [← hx j ji]; exact (st j ji).2.1,?_⟩
    exact fun l li lj => (hx l li).symm.trans ((st j ji).2.2 l li lj)
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨j,_,dj,_⟩ := one i
  obtain ⟨l,lj,dl,_⟩ := one j
  obtain ⟨r,jr,lr⟩ := spare_coord (by omega) j l
  obtain ⟨t,_,_,same⟩ := one r
  have jt : j = t := by_contra fun h => dj (same j jr h)
  exact dl (same l lr (by rwa [← jt]))

/-- The four tables of neighbours satisfy every marginal test, so
compatibility alone cannot rule out the exceptional case. -/
theorem star_compatible_example (p q : Fin 4 → Fin k) (ne : ∀ i, p i ≠ q i) :
    ∃ D : Fin 4 → Finset (Fin 4 → Fin k), CompatibleProjections D ∧
      (∀ i, #(D i) = 3) ∧ ProjectionStar D ∧ ¬ ProjectionTriple D := by
  let f (i) := update p i (q i)
  let F := univ.image f
  let D (i) := F.erase (f i)
  have inj : Injective f := by
    intro i j e
    by_contra ij
    exact ne i (by simpa [f,ij] using (congrFun e i).symm)
  have mem (i) : f i ∈ F := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have size (i) : #(D i) = 3 := by
    unfold D
    rw [card_erase_of_mem (mem i)]
    simp [F,card_image_of_injective _ inj]
  have star : ProjectionStar D :=
    ⟨p,q,ne,fun i j ji => ⟨f j,mem_erase.mpr ⟨fun e => ji (inj e),mem j⟩,fun _ _ => rfl⟩⟩
  refine ⟨D,?_,size,star,star_not_triple rfl size star⟩
  intro i j P dec hi hj
  unfold D
  rw [filter_erase,filter_erase]
  by_cases h : P p
  · rw [card_erase_of_mem (mem_filter.mpr ⟨mem i,(hi p _).mpr h⟩),
      card_erase_of_mem (mem_filter.mpr ⟨mem j,(hj p _).mpr h⟩)]
  · rw [erase_eq_of_notMem (fun m => h ((hi p _).mp (mem_filter.mp m).2)),
      erase_eq_of_notMem (fun m => h ((hj p _).mp (mem_filter.mp m).2))]

end MixedVanDerWaerden
