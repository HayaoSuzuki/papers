module
public import MixedVanDerWaerden.Lines

/-! Reconstruction of sparse projections with multiplicities.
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

/-- On restricting one coordinate, we keep only the other tables.
Coordinates outside S are still present in each row. -/
private def CompatibleOn (S : Finset (Fin d)) (D : Fin d → Finset (Fin d → Fin k)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ (P : (Fin d → Fin k) → Prop) [DecidablePred P],
    (∀ x u, P (update x i u) ↔ P x) → (∀ x u, P (update x j u) ↔ P x) →
    #((D i).filter P) = #((D j).filter P)

private def Supported (S : Finset (Fin d)) (D : Fin d → Finset (Fin d → Fin k))
    (p : Fin d → Fin k) : Prop :=
  ∀ i ∈ S, ∃ x ∈ D i, AgreesOff i x p

private def HasRow (D : Fin d → Finset (Fin d → Fin k)) : Prop :=
  ∃ p, Supported univ D p

private lemma full_compat (con : CompatibleProjections D) : CompatibleOn univ D :=
  fun i _ j _ => con i j

variable {S : Finset (Fin d)} {r : Fin d}

private lemma spare_coord (hd : 4 ≤ d) (r i : Fin d) :
    ∃ j, r ≠ j ∧ i ≠ j := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show #({r,i} : Finset _) < #(univ : Finset (Fin d)) from
      card_le_two.trans_lt (by rw [card_fin]; omega))
  exact ⟨j,by simpa [eq_comm] using hj⟩

private lemma another_row (con : CompatibleOn S D)
    {i j : Fin d} (hi : i ∈ S) (hj : j ∈ S) (x) (hx : x ∈ D i) :
    ∃ y ∈ D j, ∀ l, l ≠ i → l ≠ j → y l = x l := by
  classical
  let P (y : Fin d → Fin k) := ∀ l, l ≠ i → l ≠ j → y l = x l
  have eq := con i hi j hj P (by intro y u; simp [P,update_apply]; grind)
    (by intro y u; simp [P,update_apply]; grind)
  have pos : 0 < #((D i).filter P) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp [P]⟩⟩
  rw [eq] at pos
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact ⟨y,mem_filter.mp hy⟩

private def block (D : Fin d → Finset (Fin d → Fin k)) (r : Fin d)
    (A : Fin k → Prop) [DecidablePred A] (i : Fin d) :=
  (D i).filter fun x => A (x r)

private lemma block_size (con : CompatibleOn S D) (A : Fin k → Prop) [DecidablePred A]
    {i j} (hi : i ∈ S.erase r) (hj : j ∈ S.erase r) :
    #(block D r A i) = #(block D r A j) := by
  obtain ⟨ir,hi⟩ := mem_erase.mp hi
  obtain ⟨jr,hj⟩ := mem_erase.mp hj
  exact con i hi j hj _ (by simp [ir.symm]) (by simp [jr.symm])

private lemma block_compat (con : CompatibleOn S D) (r : Fin d) (A : Fin k → Prop)
    [DecidablePred A] : CompatibleOn (S.erase r) (block D r A) := by
  intro i hi j hj P dec pi pj
  obtain ⟨ir,hi⟩ := mem_erase.mp hi
  obtain ⟨jr,hj⟩ := mem_erase.mp hj
  unfold block
  rw [filter_filter,filter_filter]
  exact con i hi j hj _ (by simp [ir.symm,pi]) (by simp [jr.symm,pj])

/-- If a column is constant, any row of the table omitting it extends.
Otherwise take a letter present in at most half of the rows. -/
private lemma rare_letter (con : CompatibleOn S D) (size : ∀ i ∈ S, #(D i) = n)
    (pos : 0 < n) (none : ¬ ∃ p, Supported S D p) (hr : r ∈ S) (two : 2 ≤ #S) :
    ∃ (a : Fin k) (m : ℕ), 0 < m ∧ 2*m ≤ n ∧
      ∀ j ∈ S.erase r, #(block D r (· = a) j) = m := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(S.erase r) by rw [card_erase_of_mem hr]; omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(D i) by rwa [size i (mem_erase.mp hi).2])
  have varied : ∃ y ∈ D i, x r ≠ y r := by
    by_contra! fixed
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(D r) by rwa [size r hr])
    apply none
    refine ⟨update z r (x r),fun j hj => ?_⟩
    by_cases jr : j = r
    · subst j
      exact ⟨z,hz,fun l lr => by simp [lr]⟩
    obtain ⟨w,hw,e⟩ := another_row con hr hj z hz
    obtain ⟨v,hv,h⟩ := another_row con hj (mem_erase.mp hi).2 w hw
    refine ⟨w,hw,fun l lj => ?_⟩
    by_cases lr : l = r
    · subst l
      rw [update_self,fixed v hv,h r (Ne.symm jr) (mem_erase.mp hi).1.symm]
    · rw [update_of_ne lr,e l lr lj]
  obtain ⟨y,hy,ne⟩ := varied
  let X := block D r (· = x r) i
  let Y := block D r (· = y r) i
  have dis : Disjoint X Y := disjoint_left.mpr fun z hz hw =>
    ne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2)
  have le := (card_le_card (show X ∪ Y ⊆ D i from
    union_subset (filter_subset _ _) (filter_subset _ _))).trans (size i (mem_erase.mp hi).2).le
  rw [card_union_of_disjoint dis] at le
  have px : 0 < #X := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have py : 0 < #Y := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  rcases (show 2*#X ≤ n ∨ 2*#Y ≤ n by omega) with e | e
  · exact ⟨x r,#X,px,e,fun _ hj => block_size con _ hj hi⟩
  · exact ⟨y r,#Y,py,e,fun _ hj => block_size con _ hj hi⟩

/-- Each other table forces a different neighbour of a missing row. -/
private def Spokes (S : Finset (Fin d)) (D : Fin d → Finset (Fin d → Fin k)) (r : Fin d)
    (p : Fin d → Fin k) (f : Fin d → Fin d → Fin k) : Prop :=
  ∀ j ∈ S.erase r, f j ∈ D r ∧ f j j ≠ p j ∧ ∀ l, l ≠ r → l ≠ j → f j l = p l

private lemma missing_spokes (con : CompatibleOn S D) (hr : r ∈ S)
    (none : ¬ ∃ p, Supported S D p) {p} (hp : Supported (S.erase r) D p) :
    ∃ f, Spokes S D r p f := by
  have absent (y) (hy : y ∈ D r) : ¬AgreesOff r y p := by
    intro ok
    apply none
    refine ⟨p,fun j hj => ?_⟩
    by_cases jr : j = r
    · subst j; exact ⟨y,hy,ok⟩
    · exact hp j (mem_erase.mpr ⟨jr,hj⟩)
  have : Nonempty (Fin d → Fin k) := ⟨p⟩
  suffices ∀ j ∈ S.erase r, ∃ y ∈ D r, y j ≠ p j ∧ ∀ l, l ≠ r → l ≠ j → y l = p l by
    choose! f hf using this
    exact ⟨f,hf⟩
  intro j hj
  obtain ⟨x,hx,ex⟩ := hp j hj
  obtain ⟨y,hy,e⟩ := another_row con (mem_erase.mp hj).2 hr x hx
  have same (l) (lr : l ≠ r) (lj : l ≠ j) : y l = p l := (e l lj lr).trans (ex l lj)
  refine ⟨y,hy,fun h => absent y hy ?_,same⟩
  intro l lr
  by_cases lj : l = j
  · rwa [lj]
  · exact same l lr lj

private lemma spoke_inj {p : Fin d → Fin k} {f} (st : Spokes S D r p f) :
    Set.InjOn f ↑(S.erase r) := by
  intro i hi j hj eq
  by_contra ij
  exact (st i hi).2.1 ((congrFun eq i).trans ((st j hj).2.2 i (mem_erase.mp hi).1 ij))

private lemma spoke_count {p : Fin d → Fin k} {f} (st : Spokes S D r p f) :
    #(S.erase r) ≤ #(D r) :=
  card_le_card_of_injOn f (fun i hi => (st i hi).1) (spoke_inj st)

private lemma small_has_row (con : CompatibleOn S D) (size : ∀ i ∈ S, #(D i) = n)
    (pos : 0 < n) (small : n < #S - 1) : ∃ p, Supported S D p := by
  induction n using Nat.strong_induction_on generalizing S D with
  | ind n ih =>
    by_contra none
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < #S by omega)
    obtain ⟨a,m,pm,le,sz⟩ := rare_letter con size pos none hr (by omega)
    have count := card_erase_of_mem hr
    obtain ⟨p,hp⟩ := ih m (by omega) (block_compat con r (· = a)) sz pm (by omega)
    have sub : Supported (S.erase r) D p := by
      intro j hj
      obtain ⟨y,hy,e⟩ := hp j hj
      exact ⟨y,(mem_filter.mp hy).1,e⟩
    obtain ⟨_,st⟩ := missing_spokes con hr none sub
    have le := (spoke_count st).trans (size r hr).le
    omega

/-- Removing one common row preserves all the marginal equalities. -/
private lemma peel_row (con : CompatibleOn S D)
    (size : ∀ i ∈ S, #(D i) = n+1) {p} (hp : Supported S D p) :
    ∃ x : Fin d → Fin d → Fin k, (∀ i ∈ S, x i ∈ D i ∧ AgreesOff i (x i) p) ∧
      CompatibleOn S (fun i => (D i).erase (x i)) ∧
      ∀ i ∈ S, #((D i).erase (x i)) = n := by
  have : Nonempty (Fin d → Fin k) := ⟨p⟩
  choose! x hx he using hp
  refine ⟨x,fun i hi => ⟨hx i hi,he i hi⟩,?_,fun i hi => by
    rw [card_erase_of_mem (hx i hi),size i hi,Nat.add_sub_cancel]⟩
  intro i hiS j hjS P dec hi hj
  have word (l) (hl : l ∈ S) : update p l (x l l) = x l := by
    funext t
    by_cases tl : t = l
    · simp [tl]
    · simpa [tl] using (he l hl t tl).symm
  have a := hi p (x i i)
  have b := hj p (x j j)
  rw [word i hiS] at a
  rw [word j hjS] at b
  rw [filter_erase,filter_erase]
  by_cases h : P p
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hx i hiS,a.mpr h⟩),
      card_erase_of_mem (mem_filter.mpr ⟨hx j hjS,b.mpr h⟩),con i hiS j hjS P hi hj]
  · rw [erase_eq_of_notMem (fun m => h (a.mp (mem_filter.mp m).2)),
      erase_eq_of_notMem (fun m => h (b.mp (mem_filter.mp m).2)),con i hiS j hjS P hi hj]

private lemma full_peel (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n+1) {p} (hp : Supported univ D p) :
    ∃ x : Fin d → Fin d → Fin k, (∀ i, x i ∈ D i ∧ AgreesOff i (x i) p) ∧
      CompatibleProjections (fun i => (D i).erase (x i)) ∧
      ∀ i, #((D i).erase (x i)) = n := by
  obtain ⟨x,hx,c,s⟩ := peel_row (full_compat con) (fun i _ => size i) hp
  exact ⟨x,fun i => hx i (mem_univ _),fun i j => c i (mem_univ _) j (mem_univ _),
    fun i => s i (mem_univ _)⟩

/-! ### A table with no common word -/

private lemma rare_spokes (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n) (pos : 0 < n) (small : n ≤ 2*d-5)
    (none : ¬ HasRow D) (r : Fin d) : ∃ p f, Spokes univ D r p f := by
  obtain ⟨a,m,pm,le,sz⟩ := rare_letter (full_compat con) (fun i _ => size i) pos none
    (mem_univ r) (by rw [card_fin]; omega)
  obtain ⟨p,hp⟩ := small_has_row (block_compat (full_compat con) r (· = a)) sz pm
    (by rw [card_erase_of_mem (mem_univ r),card_fin]; omega)
  refine ⟨p,missing_spokes (full_compat con) (mem_univ r) none ?_⟩
  intro j hj
  obtain ⟨x,hx,e⟩ := hp j hj
  exact ⟨x,(mem_filter.mp hx).1,e⟩

private lemma many_copies {p : Fin d → Fin k} {f} (st : Spokes univ D r p f)
    {l} (lr : l ≠ r) : d-2 ≤ #((D r).filter fun z => z l = p l) := by
  let T := (univ.erase r).erase l
  have sub : T ⊆ univ.erase r := erase_subset _ _
  have count : #T = d-2 := by
    unfold T
    rw [card_erase_of_mem (by simp [lr]),card_erase_of_mem (mem_univ r),card_fin]
    omega
  rw [← count]
  apply card_le_card_of_injOn f _ ((spoke_inj st).mono sub)
  intro j hj
  exact mem_filter.mpr ⟨(st j (sub hj)).1,(st j (sub hj)).2.2 l lr (mem_erase.mp hj).1.symm⟩

/-- Two different centres would need two disjoint majorities in a column. -/
private lemma same_centre (hd : 4 ≤ d) (small : #(D r) ≤ 2*d-5)
    {p q : Fin d → Fin k} {f g} (st : Spokes univ D r p f) (su : Spokes univ D r q g) :
    AgreesOff r p q := by
  intro l lr
  by_contra ne
  let X := (D r).filter fun x => x l = p l
  let Y := (D r).filter fun x => x l = q l
  have dis : Disjoint X Y := disjoint_left.mpr fun z hz hw =>
    ne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2)
  have le := card_le_card (show X ∪ Y ⊆ D r from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at le
  have px : d-2 ≤ #X := many_copies st lr
  have py : d-2 ≤ #Y := many_copies su lr
  omega

/-- A block of two to d-3 rows would give two partial words. They
agree off r, so each of the d-1 neighbours needs two copies. -/
private lemma small_block_unique (hd : 4 ≤ d) (con : CompatibleProjections D)
    (small : #(D r) ≤ 2*d-5) (none : ¬ HasRow D)
    (A : Fin k → Prop) [DecidablePred A] {m : ℕ}
    (sz : ∀ j ∈ univ.erase r, #(block D r A j) = m) (bound : m ≤ d-3) : m ≤ 1 := by
  by_contra! large
  cases m with
  | zero => omega
  | succ m =>
    have bc := block_compat (full_compat con) r A
    have count : #(univ.erase r) = d-1 := by simp
    obtain ⟨p,hp⟩ := small_has_row bc sz (by omega) (by omega)
    obtain ⟨x,hx,cc,sc⟩ := peel_row bc sz hp
    obtain ⟨q,hq⟩ := small_has_row cc sc (by omega) (by omega)
    have sp : Supported (univ.erase r) D p :=
      fun j hj => ⟨x j,(mem_filter.mp (hx j hj).1).1,(hx j hj).2⟩
    have sq : Supported (univ.erase r) D q := by
      intro j hj
      obtain ⟨y,hy,e⟩ := hq j hj
      exact ⟨y,(mem_filter.mp (mem_erase.mp hy).2).1,e⟩
    obtain ⟨f,st⟩ := missing_spokes (full_compat con) (mem_univ r) none sp
    obtain ⟨g,su⟩ := missing_spokes (full_compat con) (mem_univ r) none sq
    have same := same_centre hd small st su
    let F := (univ.erase r).image f
    have sub : F ⊆ D r := image_subset_iff.mpr fun j hj => (st j hj).1
    have countF : #F = d-1 := (card_image_of_injOn (spoke_inj st)).trans count
    have pair (j) (hj : j ∈ univ.erase r) :
        ∃ z ∈ D r \ F, z j ≠ p j ∧ ∀ l, l ≠ r → l ≠ j → z l = p l := by
      classical
      let P (z : Fin d → Fin k) := ∀ l, l ≠ r → l ≠ j → z l = p l
      obtain ⟨y,hy,e⟩ := hq j hj
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      have px : x j ∈ (D j).filter P := mem_filter.mpr
        ⟨(mem_filter.mp (hx j hj).1).1,fun l _ lj => (hx j hj).2 l lj⟩
      have py : y ∈ (D j).filter P := mem_filter.mpr
        ⟨(mem_filter.mp hy).1,fun l lr lj => (e l lj).trans (same l lr).symm⟩
      have two : 1 < #((D j).filter P) :=
        one_lt_card.mpr ⟨y,py,x j,px,ne⟩
      rw [con j r P (by intro z u; simp [P,update_apply]; grind)
        (by intro z u; simp [P,update_apply]; grind)] at two
      obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
        (show #({f j} : Finset _) < #((D r).filter P) by simpa)
      obtain ⟨hz,matchP⟩ := mem_filter.mp hz
      refine ⟨z,mem_sdiff.mpr ⟨hz,?_⟩,?_,matchP⟩
      · intro mem
        obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
        have ij : i ≠ j := by rintro rfl; exact out (mem_singleton_self _)
        exact (st i hi).2.1 (matchP i (mem_erase.mp hi).1 ij)
      · intro eq
        apply none
        refine ⟨p,fun i hi => ?_⟩
        by_cases ir : i = r
        · subst i
          exact ⟨z,hz,fun l lr => by
            by_cases lj : l = j
            · rwa [lj]
            · exact matchP l lr lj⟩
        exact sp i (mem_erase.mpr ⟨ir,hi⟩)
    have : Nonempty (Fin d → Fin k) := ⟨p⟩
    choose! h hh he using pair
    have st' : Spokes univ (fun i => D i \ F) r p h :=
      fun j hj => ⟨hh j hj,he j hj⟩
    have more := spoke_count st'
    rw [card_sdiff_of_subset sub] at more
    omega

/-- Fix a letter a at r. When all but at most one row carry a,
each of the other tables can prevent at most one extension by a. -/
private lemma dominant_letter (con : CompatibleProjections D) (none : ¬ HasRow D)
    (a : Fin k) (rare : ∀ j ∈ univ.erase r, #(block D r (· ≠ a) j) ≤ 1) :
    #(D r) ≤ d-1 := by
  classical
  let bad (j : Fin d) (x : Fin d → Fin k) :=
    ¬ ∃ z ∈ D j, AgreesOff j z (update x r a)
  have fails (x) (hx : x ∈ D r) : ∃ j ∈ univ.erase r, bad j x := by
    by_contra! h
    apply none
    refine ⟨update x r a,fun j hj => ?_⟩
    by_cases jr : j = r
    · subst j
      exact ⟨x,hx,fun l lr => by simp [lr]⟩
    exact not_not.mp (h j (mem_erase.mpr ⟨jr,hj⟩))
  let _ : Nonempty (Fin d) := ⟨r⟩
  choose! f hf he using fails
  suffices Set.InjOn f ↑(D r) by
    simpa using card_le_card_of_injOn f hf this
  intro x hx y hy eq
  let j := f x
  let P (z : Fin d → Fin k) := ∃ w ∈ D r, bad j w ∧ ∀ l, l ≠ r → l ≠ j → z l = w l
  have sub : (D j).filter P ⊆ block D r (· ≠ a) j := by
    intro z hz
    obtain ⟨hz,w,_,b,e⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz,fun za => b ⟨z,hz,fun l lj => ?_⟩⟩
    by_cases lr : l = r
    · simp [lr,za]
    · rw [update_of_ne lr,e l lr lj]
  have le := (card_le_card sub).trans (rare j (hf x hx))
  rw [con j r P (by intro z u; simp [P,update_apply]; grind)
    (by intro z u; simp [P,update_apply]; grind)] at le
  have by' : bad j y := by unfold j; rw [eq]; exact he y hy
  exact card_le_one.mp le x (mem_filter.mpr ⟨hx,x,hx,he x hx,fun _ _ _ => rfl⟩)
    y (mem_filter.mpr ⟨hy,y,hy,by',fun _ _ _ => rfl⟩)

/-- At the end of peeling, a nonempty obstruction has exactly d-1 rows. -/
private lemma terminal_size (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n) (pos : 0 < n) (small : n ≤ 2*d-5)
    (none : ¬ HasRow D) : n = d-1 := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨r,ir,_⟩ := spare_coord hd i i
  obtain ⟨p,f,st⟩ := rare_spokes hd con size pos small none i
  have lo := spoke_count st
  rw [card_erase_of_mem (mem_univ i),card_fin,size] at lo
  let a := p r
  let m := #(block D r (· ≠ a) i)
  have sz (j) (hj : j ∈ univ.erase r) : #(block D r (· ≠ a) j) = m :=
    block_size (full_compat con) _ hj (by simp [ir])
  have bound : m ≤ d-3 := by
    have many := many_copies st ir.symm
    have total := card_filter_add_card_filter_not (s := D i) (fun z => z r = p r)
    rw [size] at total
    change #((D i).filter fun z => z r = p r) + m = n at total
    omega
  have one := small_block_unique hd con (by rw [size]; exact small) none (· ≠ a) sz bound
  have hi := dominant_letter con none a (r := r) (fun j hj => (sz j hj).le.trans one)
  rw [size] at hi
  exact le_antisymm hi lo

private lemma away {i j : Fin d} (ji : j ≠ i) : j ∈ univ.erase i := by simp [ji]

private lemma star_of_missing (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = d-1) (none : ¬ HasRow D) : ProjectionStar D := by
  choose p f star using rare_spokes hd con size (by omega) (by omega) none
  have glue (l : Fin d) : ∃ a b : Fin k, a ≠ b ∧
      ∀ i, l ≠ i → p i l = a ∧ f i l l = b := by
    obtain ⟨j,lj,_⟩ := spare_coord hd l l
    have distinct := (star j l (away lj)).2.1
    refine ⟨p j l,f j l l,distinct.symm,?_⟩
    intro i li
    have one : #(block D l (· ≠ p j l) i) ≤ 1 := by
      rw [block_size (full_compat con) _ (away li.symm) (away lj.symm)]
      have total := card_filter_add_card_filter_not (s := D j) (fun z => z l = p j l)
      rw [size] at total
      have many := many_copies (star j) lj
      unfold block
      change #((D j).filter fun z => ¬z l = p j l) ≤ 1
      omega
    have e : p i l = p j l := by
      by_contra ne
      have sub : (D i).filter (fun z => z l = p i l) ⊆ block D l (· ≠ p j l) i := by
        intro z hz
        obtain ⟨hz,h⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz,by rw [h]; exact ne⟩
      have le := (many_copies (star i) li).trans ((card_le_card sub).trans one)
      omega
    obtain ⟨x,hx,h⟩ := another_row (full_compat con) (mem_univ j) (mem_univ i)
      (f j l) (star j l (away lj)).1
    have matchAt := h l lj li
    have eq : f i l = x := card_le_one.mp one _
      (mem_filter.mpr ⟨(star i l (away li)).1,by rw [← e]; exact (star i l (away li)).2.1⟩)
      _ (mem_filter.mpr ⟨hx,by rw [matchAt]; exact distinct⟩)
    exact ⟨e,by rw [eq,matchAt]⟩
  choose a b ne e using glue
  refine ⟨a,b,ne,fun i j ji => ⟨f i j,(star i j (away ji)).1,?_⟩⟩
  intro l li
  by_cases lj : l = j
  · subst l; simpa using (e j i ji).2
  · rw [update_of_ne lj,(star i j (away ji)).2.2 l li lj,(e l i li).1]

private lemma spoke_fill (size : ∀ i, #(D i) = d-1)
    {p : Fin d → Fin k} {f} (st : Spokes univ D r p f) :
    (univ.erase r).image f = D r := eq_of_subset_of_card_le
  (image_subset_iff.mpr fun i hi => (st i hi).1)
  (by rw [card_image_of_injOn (spoke_inj st),size]; simp)

private lemma star_no_row (hd : 4 ≤ d) (size : ∀ i, #(D i) = d-1)
    (star : ProjectionStar D) : ¬ HasRow D := by
  obtain ⟨p,q,diff,rows⟩ := star
  rintro ⟨u,hu⟩
  let _ : Nonempty (Fin k) := ⟨p ⟨0,by omega⟩⟩
  have one (i) : ∃ j, j ≠ i ∧ u j ≠ p j ∧ ∀ l, l ≠ i → l ≠ j → u l = p l := by
    choose! f hf he using rows i
    have st : Spokes univ D i p f := by
      intro j hj
      have ji := (mem_erase.mp hj).1
      refine ⟨hf j ji,?_,?_⟩
      · simpa [he j ji j ji] using (diff j).symm
      · intro l li lj
        simpa [lj] using he j ji l li
    obtain ⟨x,mem,hx⟩ := hu i (mem_univ _)
    rw [← spoke_fill size st] at mem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    have ji := (mem_erase.mp hj).1
    refine ⟨j,ji,by rw [← hx j ji]; exact (st j hj).2.1,?_⟩
    exact fun l li lj => (hx l li).symm.trans ((st j hj).2.2 l li lj)
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨j,_,dj,_⟩ := one i
  obtain ⟨l,lj,dl,_⟩ := one j
  obtain ⟨r,jr,lr⟩ := spare_coord hd j l
  obtain ⟨t,_,_,same⟩ := one r
  have jt : j = t := by_contra fun h => dj (same j jr h)
  exact dl (same l lr (by rwa [← jt]))

/-! ### Decomposition into full words and a possible final star -/

/-- In table i, the rows outside R i can be put in correspondence
with the list W, including any repetitions, after deleting i. -/
def ProjectsWith (D : Fin d → Finset (Fin d → Fin k))
    (W : List (Fin d → Fin k)) (R : Fin d → Finset (Fin d → Fin k)) : Prop :=
  ∀ i, ∃ L : List (Fin d → Fin k), L.Nodup ∧ Disjoint L.toFinset (R i) ∧
    D i = L.toFinset ∪ R i ∧ List.Forall₂ (AgreesOff i) L W

def ProjectionLift (D : Fin d → Finset (Fin d → Fin k)) (n : ℕ) : Prop :=
  ∃ W : List (Fin d → Fin k), W.length = n ∧ ProjectsWith D W (fun _ => ∅)

def StarRemainder (D : Fin d → Finset (Fin d → Fin k)) (n : ℕ) : Prop :=
  ∃ (W : List (Fin d → Fin k)) (R : Fin d → Finset (Fin d → Fin k)),
    W.length + (d-1) = n ∧ ProjectsWith D W R ∧ (∀ i, #(R i) = d-1) ∧ ProjectionStar R

private lemma add_word {W : List (Fin d → Fin k)} {R : Fin d → Finset (Fin d → Fin k)}
    {p} {x : Fin d → Fin d → Fin k} (hx : ∀ i, x i ∈ D i ∧ AgreesOff i (x i) p)
    (rest : ProjectsWith (fun i => (D i).erase (x i)) W R) :
    ProjectsWith D (p :: W) R := by
  intro i
  obtain ⟨L,nd,dis,e,agree⟩ := rest i
  have no : x i ∉ L.toFinset ∪ R i := by rw [← e]; simp
  rw [mem_union,not_or,List.mem_toFinset] at no
  refine ⟨x i :: L,List.nodup_cons.mpr ⟨no.1,nd⟩,?_,?_,.cons (hx i).2 agree⟩
  · simpa [disjoint_insert_left,no.2] using dis
  · rw [List.toFinset_cons,insert_union,← e,insert_erase (hx i).1]

private lemma classify_step (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n+1) (row : HasRow D)
    (ih : ∀ B : Fin d → Finset (Fin d → Fin k), CompatibleProjections B →
      (∀ i, #(B i) = n) → ProjectionLift B n ∨ StarRemainder B n) :
    ProjectionLift D (n+1) ∨ StarRemainder D (n+1) := by
  obtain ⟨p,hp⟩ := row
  obtain ⟨x,hx,c,s⟩ := full_peel con size hp
  rcases ih _ c s with ⟨W,len,rest⟩ | ⟨W,R,len,rest,sz,star⟩
  · exact Or.inl ⟨p :: W,by simp [len],add_word hx rest⟩
  · exact Or.inr ⟨p :: W,R,by simp only [List.length_cons]; omega,add_word hx rest,sz,star⟩

/-- Any nonempty terminal family in the sparse range is a star. -/
theorem terminal_projection_star (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n) (pos : 0 < n) (small : n ≤ 2*d-5)
    (none : ¬ ∃ p, ∀ i, ∃ x ∈ D i, AgreesOff i x p) :
    n = d-1 ∧ ProjectionStar D := by
  have stop : ¬ HasRow D := fun ⟨p,h⟩ => none ⟨p,fun i => h i (mem_univ i)⟩
  have eq := terminal_size hd con size pos small stop
  exact ⟨eq,star_of_missing hd con (fun i => (size i).trans eq) stop⟩

/-- A list of full words accounts for all rows, possibly leaving a star. -/
theorem classify_sparse_projections (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n) (small : n ≤ 2*d-5) :
    ProjectionLift D n ∨ StarRemainder D n := by
  induction n generalizing D with
  | zero =>
    left
    refine ⟨[],rfl,fun i => ⟨[],by simp,by simp,?_,.nil⟩⟩
    simpa using card_eq_zero.mp (size i)
  | succ n ih =>
    by_cases row : HasRow D
    · exact classify_step con size row (fun _ c s => ih c s (by omega))
    obtain ⟨eq,star⟩ := terminal_projection_star hd con size (by omega) small
      (fun ⟨p,h⟩ => row ⟨p,fun i _ => h i⟩)
    right
    exact ⟨[],D,by simp [eq],fun i => ⟨[],by simp,by simp,by simp,.nil⟩,
      fun i => (size i).trans eq,star⟩

/-- Below the first possible star there is always a lift. -/
theorem lift_below_star (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = n) (small : n < d-1) : ProjectionLift D n := by
  rcases classify_sparse_projections hd con size (by omega) with h | ⟨W,_,len,_⟩
  · exact h
  · omega

/-- One step beyond the sparse range in dimension four, a column
with a letter appearing at least three times guarantees a removable word. -/
theorem classify_four_dominant (hd : d = 4) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = 4) {i r : Fin d} (ir : i ≠ r) {a : Fin k}
    (freq : 3 ≤ #((D i).filter fun x => x r = a)) :
    ProjectionLift D 4 ∨ StarRemainder D 4 := by
  have row : HasRow D := by
    by_contra none
    have rare (j) (hj : j ∈ univ.erase r) : #(block D r (· ≠ a) j) ≤ 1 := by
      rw [block_size (full_compat con) _ hj (away ir)]
      have total := card_filter_add_card_filter_not (s := D i) (fun x => x r = a)
      rw [size] at total
      change #((D i).filter fun z => ¬z r = a) ≤ 1
      omega
    have le := dominant_letter con none a rare
    rw [size] at le
    omega
  exact classify_step (n := 3) con size row
    (fun _ c s => classify_sparse_projections (by omega) c s (by omega))

private lemma projects_row {W : List (Fin d → Fin k)} {R : Fin d → Finset (Fin d → Fin k)}
    (proj : ProjectsWith D W R) (pos : 0 < W.length) : HasRow D := by
  cases W with
  | nil => simp at pos
  | cons p W =>
    refine ⟨p,fun i _ => ?_⟩
    obtain ⟨L,_,_,e,h⟩ := proj i
    cases h with
    | cons hx _ => exact ⟨_,by rw [e]; simp,hx⟩

theorem star_not_lift (hd : 4 ≤ d) (size : ∀ i, #(D i) = d-1)
    (star : ProjectionStar D) : ¬ ProjectionLift D (d-1) := by
  rintro ⟨W,len,proj⟩
  exact star_no_row hd size star (projects_row proj (by omega))

/-- Compatibility alone cannot exclude the star, in any dimension d ≥ 4. -/
theorem compatible_star (hd : 4 ≤ d) (p q : Fin d → Fin k) (ne : ∀ i, p i ≠ q i) :
    ∃ D : Fin d → Finset (Fin d → Fin k), CompatibleProjections D ∧
      (∀ i, #(D i) = d-1) ∧ ProjectionStar D ∧ ¬ ProjectionLift D (d-1) := by
  let f (i) := update p i (q i)
  let F := univ.image f
  let D (i) := F.erase (f i)
  have inj : Injective f := by
    intro i j e
    by_contra ij
    exact ne i (by simpa [f,ij] using (congrFun e i).symm)
  have mem (i) : f i ∈ F := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have size (i) : #(D i) = d-1 := by
    unfold D
    rw [card_erase_of_mem (mem i)]
    simp [F,card_image_of_injective _ inj]
  have star : ProjectionStar D :=
    ⟨p,q,ne,fun i j ji => ⟨f j,mem_erase.mpr ⟨fun e => ji (inj e),mem j⟩,fun _ _ => rfl⟩⟩
  refine ⟨D,?_,size,star,star_not_lift hd size star⟩
  intro i j P dec hi hj
  unfold D
  rw [filter_erase,filter_erase]
  by_cases h : P p
  · rw [card_erase_of_mem (mem_filter.mpr ⟨mem i,(hi p _).mpr h⟩),
      card_erase_of_mem (mem_filter.mpr ⟨mem j,(hj p _).mpr h⟩)]
  · rw [erase_eq_of_notMem (fun m => h ((hi p _).mp (mem_filter.mp m).2)),
      erase_eq_of_notMem (fun m => h ((hj p _).mp (mem_filter.mp m).2))]

/-! ### Sharpness of the range for removing common words -/

/-- Cancelling two rows at every deletion preserves compatibility
when each cancelled row projects to a fixed word. -/
private lemma cancel_two {F : Finset (Fin d → Fin k)}
    {p q : Fin d → Fin k} {u v : Fin d → Fin k}
    (x y : Fin d → Fin d → Fin k)
    (ex : ∀ i, x i = update p i (u i)) (ey : ∀ i, y i = update q i (v i))
    (mx : ∀ i, x i ∈ F) (my : ∀ i, y i ∈ F) (ne : ∀ i, y i ≠ x i) :
    CompatibleProjections (fun i => (F.erase (x i)).erase (y i)) := by
  intro i j P dec hi hj
  have erase (A : Finset (Fin d → Fin k)) (z w : Fin d → Fin k) (hz : z ∈ A)
      (same : P z ↔ P w) :
      #((A.erase z).filter P) = #(A.filter P) - if P w then 1 else 0 := by
    rw [filter_erase]
    by_cases hw : P w
    · rw [ite_eq_left hw,card_erase_of_mem (mem_filter.mpr ⟨hz,same.mpr hw⟩)]
    · rw [ite_eq_right hw,erase_eq_of_notMem (fun h => hw (same.mp (mem_filter.mp h).2))]
      simp
  have count (l) (hl : ∀ z t, P (update z l t) ↔ P z) :
      #(((F.erase (x l)).erase (y l)).filter P) =
        #(F.filter P) - (if P p then 1 else 0) - (if P q then 1 else 0) := by
    rw [erase _ _ q (mem_erase.mpr ⟨ne l,my l⟩) (by rw [ey,hl]),
      erase _ _ p (mx l) (by rw [ex,hl])]
  exact (count i hi).trans (count j hj).symm

/-- Two binary centres at distance two give compatible tables with
2d-4 rows and no common word. The letters can belong to any alphabet. -/
theorem sparse_limit_sharp (hd : 4 ≤ d) {u v : Fin k} (uv : u ≠ v) :
    ∃ D : Fin d → Finset (Fin d → Fin k), CompatibleProjections D ∧
      (∀ i, #(D i) = 2*d-4) ∧
      (¬ ∃ p, ∀ i, ∃ x ∈ D i, AgreesOff i x p) ∧
      ¬ (ProjectionLift D (2*d-4) ∨ StarRemainder D (2*d-4)) := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  let T := (univ.erase a).erase b
  have memT (j) : j ∈ T ↔ j ≠ a ∧ j ≠ b := by simp [T,and_comm]
  have countT : #T = d-2 := by
    unfold T
    rw [card_erase_of_mem (away ab.symm),card_erase_of_mem (mem_univ a),card_fin]
    omega
  let p (_ : Fin d) := u
  let q (i : Fin d) := if i = a ∨ i = b then v else u
  let t (i : Fin d) := if i = a ∨ i = b then u else v
  let x (i) := update p i v
  let y (i) := update q i (t i)
  have ya : y a = x b := by
    funext i
    by_cases ia : i = a <;> by_cases ib : i = b <;>
      simp [x,y,p,q,t,ia,ib,ab,ab.symm]
  have yb : y b = x a := by
    funext i
    by_cases ia : i = a <;> by_cases ib : i = b <;>
      simp [x,y,p,q,t,ia,ib,ab,ab.symm]
  have vals (j) (hj : j ∈ T) : y j a = v ∧ y j b = v := by
    obtain ⟨ja,jb⟩ := (memT j).mp hj
    simp [y,q,ja.symm,jb.symm]
  have at_side (j) (hj : j ∈ T) (i) :
      x i j = (if j = i then v else u) ∧ y i j = (if j = i then v else u) := by
    obtain ⟨ja,jb⟩ := (memT j).mp hj
    by_cases ji : j = i
    · subst i; simp [x,y,t,ja,jb]
    · simp [x,y,p,q,ja,jb,ji]
  have inj : Injective x := by
    intro i j e
    by_contra ij
    exact uv (by simpa [x,p,ij] using (congrFun e i).symm)
  have injY : Set.InjOn y ↑T := by
    intro i hi j _ e
    by_contra ij
    have h := congrFun e i
    rw [(at_side i hi i).2,(at_side i hi j).2,ite_eq_left rfl,ite_eq_right ij] at h
    exact uv h.symm
  have distinct (i j) (hj : j ∈ T) : y j ≠ x i := by
    intro e
    obtain ⟨ea,eb⟩ := vals j hj
    by_cases ai : a = i
    · subst i; rw [e] at eb; exact uv (by simpa [x,p,ab.symm] using eb)
    · rw [e] at ea; exact uv (by simpa [x,p,ai] using ea)
  let F := univ.image x ∪ T.image y
  have mx (i) : x i ∈ F := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have my (i) : y i ∈ F := by
    by_cases ia : i = a
    · rw [ia,ya]; apply mx
    by_cases ib : i = b
    · rw [ib,yb]; apply mx
    exact mem_union_right _ (mem_image_of_mem _ ((memT i).mpr ⟨ia,ib⟩))
  have ne (i) : y i ≠ x i := by
    by_cases ia : i = a
    · rw [ia,ya]; exact fun h => ab (inj h.symm)
    by_cases ib : i = b
    · rw [ib,yb]; exact fun h => ab (inj h)
    exact distinct i i ((memT i).mpr ⟨ia,ib⟩)
  have dis : Disjoint (univ.image x) (T.image y) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    obtain ⟨j,hj,e⟩ := mem_image.mp hw'
    exact distinct i j hj e
  let D (i) := (F.erase (x i)).erase (y i)
  have size (i) : #(D i) = 2*d-4 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne i,my i⟩),card_erase_of_mem (mx i)]
    unfold F
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_image_of_injOn injY,
      card_fin,countT]
    omega
  have con : CompatibleProjections D :=
    cancel_two (p := p) (q := q) (u := fun _ => v) (v := t) x y
      (fun _ => rfl) (fun _ => rfl) mx my ne
  have none : ¬ HasRow D := by
    rintro ⟨w,hw⟩
    -- In table a exactly one position of T carries v.
    obtain ⟨z,hz,e⟩ := hw a (mem_univ _)
    obtain ⟨hya,hxa,hF⟩ := show z ≠ y a ∧ z ≠ x a ∧ z ∈ F by simpa [D] using hz
    have row : ∃ j ∈ T, z = x j ∨ z = y j := by
      rcases mem_union.mp hF with h | h
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        rw [ya] at hya
        exact ⟨j,(memT j).mpr ⟨fun h => hxa (congrArg x h),fun h => hya (congrArg x h)⟩,
          Or.inl rfl⟩
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact ⟨j,hj,Or.inr rfl⟩
    obtain ⟨j,hj,form⟩ := row
    have pat (l) (hl : l ∈ T) : w l = if l = j then v else u := by
      rw [← e l ((memT l).mp hl).1]
      rcases form with rfl | rfl
      · exact (at_side l hl j).1
      · exact (at_side l hl j).2
    -- On deleting j, only x a and x b remain possible.
    have first : w a ≠ w b := by
      obtain ⟨s,hs,h⟩ := hw j (mem_univ _)
      obtain ⟨sy,sx,sF⟩ := show s ≠ y j ∧ s ≠ x j ∧ s ∈ F by simpa [D] using hs
      have off (i) (hi : i ∈ T) (ij : i ≠ j) : s ≠ x i ∧ s ≠ y i := by
        have su := (h i ij).trans ((pat i hi).trans (ite_eq_right ij))
        constructor <;> intro eq <;> rw [eq] at su
        · exact uv (by simpa [(at_side i hi i).1] using su.symm)
        · exact uv (by simpa [(at_side i hi i).2] using su.symm)
      obtain ⟨ja,jb⟩ := (memT j).mp hj
      rw [← h a ja.symm,← h b jb.symm]
      rcases mem_union.mp sF with hF | hF
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hF
        by_cases ia : i = a
        · subst i; simpa [x,p,ab.symm] using uv.symm
        by_cases ib : i = b
        · subst i; simpa [x,p,ab] using uv
        exact ((off i ((memT i).mpr ⟨ia,ib⟩) (fun e => sx (congrArg x e))).1 rfl).elim
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hF
        exact ((off i hi (fun e => sy (congrArg y e))).2 rfl).elim
    -- Deleting another position of T forces agreement at a and b.
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < #(T.erase j) by
      rw [card_erase_of_mem hj,countT]; omega)
    obtain ⟨lj,hl⟩ := mem_erase.mp hl
    obtain ⟨la,lb⟩ := (memT l).mp hl
    obtain ⟨s,hs,h⟩ := hw l (mem_univ _)
    have sF := (mem_erase.mp (mem_erase.mp hs).2).2
    have sv : s j = v := by rw [h j lj.symm,pat j hj,ite_eq_left rfl]
    apply first
    rw [← h a la.symm,← h b lb.symm]
    rcases mem_union.mp sF with hF | hF
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hF
      have ji : j = i := by
        by_contra ji
        rw [(at_side j hj i).1,ite_eq_right ji] at sv
        exact uv sv
      subst i
      obtain ⟨ja,jb⟩ := (memT j).mp hj
      simp [x,p,ja.symm,jb.symm]
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hF
      exact (vals i hi).1.trans (vals i hi).2.symm
  refine ⟨D,con,size,fun ⟨w,hw⟩ => none ⟨w,fun i _ => hw i⟩,?_⟩
  rintro (⟨W,len,proj⟩ | ⟨W,R,len,proj,_⟩)
  · exact none (projects_row proj (by omega))
  · exact none (projects_row proj (by omega))

/-! ### Three rows, in the form used by the diagonal estimates -/

theorem classify_three_projections (hd : 4 ≤ d) (con : CompatibleProjections D)
    (size : ∀ i, #(D i) = 3) : ProjectionTriple D ∨ (d = 4 ∧ ProjectionStar D) := by
  rcases classify_sparse_projections hd con size (by omega) with
    ⟨W,len,proj⟩ | ⟨W,R,len,proj,_,star⟩
  · obtain ⟨p,q,t,rfl⟩ : ∃ p q t, W = [p,q,t] := by
      match W with
      | [p,q,t] => exact ⟨p,q,t,rfl⟩
      | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at len
    refine Or.inl ⟨p,q,t,fun i => ?_⟩
    obtain ⟨L,_,_,e,h⟩ := proj i
    cases h with
    | cons hp h =>
      cases h with
      | cons hq h =>
        cases h with
        | cons ht h =>
          cases h
          exact ⟨_,_,_,by simpa using e,hp,hq,ht⟩
  · have empty : W = [] := List.length_eq_zero_iff.mp (by omega)
    subst W
    have eq : D = R := by
      funext i
      obtain ⟨L,_,_,e,h⟩ := proj i
      cases h
      simpa using e
    exact Or.inr ⟨by omega,eq.symm ▸ star⟩

theorem star_not_triple (hd : d = 4) (size : ∀ i, #(D i) = 3)
    (star : ProjectionStar D) : ¬ ProjectionTriple D := by
  rintro ⟨u,_,_,triple⟩
  apply star_no_row (by omega) (by simpa [hd] using size) star
  refine ⟨u,fun i _ => ?_⟩
  obtain ⟨x,y,z,e,hx,_⟩ := triple i
  exact ⟨x,by rw [e]; simp,hx⟩

theorem star_compatible_example (p q : Fin 4 → Fin k) (ne : ∀ i, p i ≠ q i) :
    ∃ D : Fin 4 → Finset (Fin 4 → Fin k), CompatibleProjections D ∧
      (∀ i, #(D i) = 3) ∧ ProjectionStar D ∧ ¬ ProjectionTriple D := by
  obtain ⟨D,c,s,h,_⟩ := compatible_star (by decide) p q ne
  exact ⟨D,c,s,h,star_not_triple rfl s h⟩

end MixedVanDerWaerden
