module
public import ChapterTwo.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m q : ℕ} {C : ℤ → V} [NeZero m]

lemma deficit {D a b E : ℝ} (hd : 0 < D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ E) (bad : D^2 < a*b+E) : D*(2*D-a-b) < 2*E := by
  by_cases h : a+b ≤ 2*D
  · linarith only [bad,sq_nonneg (a-b),mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hb)]
  linarith only [mul_lt_mul_of_pos_left (not_le.mp h) hd,he]

lemma select_cut (w e : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i)
    {D r : ℝ} (hd : 0 < D) (total : (∑ i, w i)+r = m*D)
    (allow : ∑ i, e i ≤ D*r) :
    ∃ i, w i*w (i+1)+e i ≤ D^2 := by
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin m))
    (fun i _ => deficit hd (hw i) (hw (i+1)) (he i) (bad i))
  have shift : ∑ i, w (i+1) = ∑ i, w i := Equiv.sum_comp (Equiv.addRight 1) w
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,shift,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
  linarith only [strict,allow,congrArg (fun z => D*z) total]

omit [NeZero m] in
lemma incidence {α : Type} (A : Finset α) (P : Fin m → α → Prop)
    [∀ i, DecidablePred (P i)] (d : ℕ)
    (few : ∀ a ∈ A, #(univ.filter fun i => P i a) ≤ d) :
    ∑ i, #(A.filter (P i)) ≤ #A*d := by
  have eq (i : Fin m) : #(A.filter (P i)) = ∑ a ∈ A, if P i a then 1 else 0 := by simp
  simp_rw [eq]
  rw [sum_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  simpa using few a ha

lemma sweep (S : Finset V) (f : V → Fin m) (c : Fin m → V → Fin 2)
    (T : Fin m → Finset (V × V))
    (hit : ∀ i x y, G.Adj x y → c i x = c i y →
      (x ∈ S ∧ y ∈ S ∧ f x = i ∧ f y = i+1) ∨
      (y ∈ S ∧ x ∈ S ∧ f y = i ∧ f x = i+1) ∨ (x,y) ∈ T i ∨ (y,x) ∈ T i)
    (lim : m*(∑ i, #(T i)) ≤ Fintype.card V * #(Sᶜ)) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  let A (i : Fin m) := S.filter (fun x => f x = i)
  let w (i : Fin m) : ℝ := #(A i)
  let D := (Fintype.card V:ℝ)/m
  have pos : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have total : (∑ i, w i) + #(Sᶜ) = (m:ℝ)*D := by
    unfold w A D
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,← Nat.cast_add]
    simp only [mem_univ,filter_true,card_add_card_compl]
    field_simp
  have allow : ∑ i, (#(T i):ℝ) ≤ D*#(Sᶜ) := by
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm]
    exact_mod_cast lim
  rcases isEmpty_or_nonempty V with h|h
  · exact ⟨fun _ => 0,∅,by simp,fun x => isEmptyElim x⟩
  obtain ⟨i,hi⟩ := select_cut w _ (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
    (by unfold D; positivity) total allow
  refine ⟨c i,A i ×ˢ A (i+1) ∪ T i,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [card_product,Nat.cast_add,Nat.cast_mul]
    exact hi
  intro x y e eq
  simp only [mem_union,mem_product,A,mem_filter,↓reduceIte]
  rcases hit i x y e eq with h|h|h|h <;> tauto

def band (G : SimpleGraph V) (C : ℤ → V) (m q : ℕ) :=
  univ.filter (anchored G C m q)

omit [NeZero m] in
@[simp] lemma mem_band {x : V} : x ∈ band G C m q ↔ anchored G C m q x := by
  simp [band]

omit [NeZero m] in
def internal (G : SimpleGraph V) (R : Finset V) :=
  (R ×ˢ R).filter fun z => G.Adj z.1 z.2 ∧ Fintype.equivFin V z.1 < Fintype.equivFin V z.2

omit [NeZero m] in
def links (G : SimpleGraph V) (R T : Finset V) :=
  (R ×ˢ T).filter fun z => G.Adj z.1 z.2

omit [NeZero m] in
lemma order_edge {R : Finset V} {x y : V} (hx : x ∈ R) (hy : y ∈ R) (e : G.Adj x y) :
    (x,y) ∈ internal G R ∨ (y,x) ∈ internal G R := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne e.ne) with l|l
  · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e,l⟩)
  exact .inr (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,e.symm,l⟩)

omit [Fintype V] in
lemma labelling (h : Circuit G m C) :
    ∃ f : V → Fin m, (∀ x, anchored G C m q x → Pin G C q x (f x).val) ∧
      ∀ x, anchored G C m (q+1) x → Pin G C (q+1) x (f x).val := by
  have pick (x : V) : ∃ i : Fin m, (anchored G C m q x → Pin G C q x i.val) ∧
      (anchored G C m (q+1) x → Pin G C (q+1) x i.val) := by
    by_cases hx : anchored G C m q x
    · obtain ⟨i,hi⟩ := hx
      exact ⟨i,fun _ => hi,fun _ => raise_pin h hi⟩
    by_cases hy : anchored G C m (q+1) x
    · obtain ⟨i,hi⟩ := hy
      exact ⟨i,fun a => (hx a).elim,fun _ => hi⟩
    exact ⟨0,fun a => (hx a).elim,fun b => (hy b).elim⟩
  choose f hf using pick
  exact ⟨f,fun x => (hf x).1,fun x => (hf x).2⟩

omit [NeZero m] [Fintype V] in
lemma project {S A : Finset V} (sub : A ⊆ S)
    (dom : ∀ x ∉ S, ∃ y ∈ S, G.Adj x y) :
    ∃ a : V → V, ∀ x ∉ S, a x ∈ S ∧ G.Adj x (a x) ∧
      (∀ y ∈ A, G.Adj x y → a x ∈ A) := by
  have pick (x : V) : ∃ z, x ∉ S → z ∈ S ∧ G.Adj x z ∧
      (∀ y ∈ A, G.Adj x y → z ∈ A) := by
    by_cases hx : x ∈ S
    · exact ⟨x,fun n => (n hx).elim⟩
    by_cases use : ∃ y ∈ A, G.Adj x y
    · obtain ⟨y,hy,e⟩ := use
      exact ⟨y,fun _ => ⟨sub hy,e,fun _ _ _ => hy⟩⟩
    obtain ⟨y,hy,e⟩ := dom x hx
    exact ⟨y,fun _ => ⟨hy,e,fun z hz ez => (use ⟨z,hz,ez⟩).elim⟩⟩
  exact Classical.axiomOfChoice pick

omit [NeZero m] in
lemma nested (h : Circuit G m C) : band G C m q ⊆ band G C m (q+1) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_band.mp hx
  exact mem_band.mpr ⟨i,raise_pin h hi⟩

lemma charges (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (width : 4*(q+1)+3 < m) {S A : Finset V} (f : V → Fin m) (a : V → V)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val)
    (ha : ∀ x ∉ S, a x ∈ S ∧ G.Adj x (a x)) :
    ∃ T : Fin m → Finset (V × V),
      (∑ i, #(T i)) ≤ 3*#(internal G Sᶜ) + 2*#(links G Sᶜ (S \ A)) ∧
      (∀ i x y, x ∉ S → y ∉ S → G.Adj x y → paint i (f (a x)) = paint i (f (a y)) →
        (x,y) ∈ T i ∨ (y,x) ∈ T i) ∧
      (∀ i x y, x ∉ S → y ∈ S → y ∉ A → G.Adj x y → paint i (f (a x)) ≠ paint i (f y) →
        (x,y) ∈ T i) := by
  let E := internal G Sᶜ
  let B := links G Sᶜ (S \ A)
  let P (i : Fin m) (z : V × V) := paint i (f (a z.1)) = paint i (f (a z.2))
  let Q (i : Fin m) (z : V × V) := paint i (f (a z.1)) ≠ paint i (f z.2)
  have ecount : ∑ i, #(E.filter (P i)) ≤ #E*3 := by
    apply incidence E P
    rintro ⟨x,y⟩ hz
    obtain ⟨xy,e,_⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp xy
    obtain ⟨ux,ex⟩ := ha x (mem_compl.mp hx)
    obtain ⟨uy,ey⟩ := ha y (mem_compl.mp hy)
    exact triple_cost ho (by omega) (pins h hg ho (lab _ ux) (lab _ uy)
      (((one ex.symm).join (one e)).join (one ey)) width)
  have bcount : ∑ i, #(B.filter (Q i)) ≤ #B*2 := by
    apply incidence B Q
    rintro ⟨x,y⟩ hz
    obtain ⟨xy,e⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp xy
    obtain ⟨ux,ex⟩ := ha x (mem_compl.mp hx)
    exact pair_cost ho (pins h hg ho (lab _ ux) (lab _ (mem_sdiff.mp hy).1)
      ((one ex.symm).join (one e)) (by omega))
  refine ⟨fun i => E.filter (P i) ∪ B.filter (Q i),?_,?_,?_⟩
  · apply le_trans (sum_le_sum fun i _ => card_union_le (E.filter (P i)) (B.filter (Q i)))
    rw [sum_add_distrib,mul_comm 3,mul_comm 2]
    exact Nat.add_le_add ecount bcount
  · intro i x y hx hy e eq
    rcases order_edge (mem_compl.mpr hx) (mem_compl.mpr hy) e with hit|hit
    · exact .inl (mem_union_left _ (mem_filter.mpr ⟨hit,eq⟩))
    exact .inr (mem_union_left _ (mem_filter.mpr ⟨hit,eq.symm⟩))
  · intro i x y hx hy no e ne
    have hit : (x,y) ∈ B := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_compl.mpr hx,mem_sdiff.mpr ⟨hy,no⟩⟩,e⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hit,ne⟩)

theorem band_cut (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (width : 4*(q+1)+3 < m)
    (dom : ∀ x ∉ band G C m (q+1), ∃ y ∈ band G C m (q+1), G.Adj x y)
    (lim : let S := band G C m (q+1)
           m*(3*#(internal G Sᶜ) + 2*#(links G Sᶜ (S \ band G C m q))) ≤
             Fintype.card V * #Sᶜ) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  let S := band G C m (q+1)
  let A := band G C m q
  obtain ⟨f,prev,next⟩ := labelling (q:=q) h
  have lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val := fun x hx => next x (mem_band.mp hx)
  obtain ⟨a,ha⟩ := project (nested h) dom
  obtain ⟨T,cost,inside,outside⟩ := charges (A:=A) h hg ho width f a lab
    (fun x hx => ⟨(ha x hx).1,(ha x hx).2.1⟩)
  let c (i : Fin m) (x : V) := if x ∈ S then paint i (f x) else 1-paint i (f (a x))
  have cross (i : Fin m) (x y : V) (hx : x ∉ S) (hy : y ∈ S)
      (e : G.Adj x y) (eq : c i x = c i y) : (x,y) ∈ T i := by
    simp only [c,ite_eq_right hx,ite_eq_left hy] at eq
    have ne : paint i (f (a x)) ≠ paint i (f y) := by
      intro same
      rw [same] at eq
      generalize paint i (f y) = b at eq
      fin_cases b <;> contradiction
    apply outside i x y hx hy _ e ne
    intro old
    obtain ⟨_,edge,use⟩ := ha x hx
    have match' := single h hg ho (prev _ (mem_band.mp (use _ old e)))
      (prev _ (mem_band.mp old)) edge e (by omega) (fun pin => hx (mem_band.mpr pin))
    exact ne (congrArg (paint i) match')
  apply sweep S f c T _ ((Nat.mul_le_mul_left _ cost).trans lim)
  intro i x y e eq
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [c,ite_eq_left hx,ite_eq_left hy] at eq
    rcases adjacent (pins h hg ho (lab _ hx) (lab _ hy) (one e) (by omega)) with step|step
    · rw [← step] at eq
      have key := next_paint ho eq
      exact .inl ⟨hx,hy,key.symm,by rw [key,step]⟩
    rw [← step] at eq
    have key := next_paint ho eq.symm
    exact .inr (.inl ⟨hy,hx,key.symm,by rw [key,step]⟩)
  · exact .inr (.inr (.inr (cross i y x hy hx e.symm eq.symm)))
  · exact .inr (.inr (.inl (cross i x y hx hy e eq)))
  simp only [c,ite_eq_right hx,ite_eq_right hy,sub_right_inj] at eq
  exact .inr (.inr (inside i x y hx hy e eq))

omit [NeZero m] in
lemma mantel (hg : OddGirthAtLeast G m) (large : 3 < m) (R : Finset V) :
    4*#(internal G R) ≤ #R^2 := by
  rcases R.eq_empty_or_nonempty with rfl|hne
  · simp [internal]
  obtain ⟨v,hv,top⟩ := exists_max_image R (fun x => #(row G R x)) hne
  let A := row G R v
  have sub : A ⊆ R := filter_subset _ _
  have indep {x y : V} (hx : x ∈ A) (hy : y ∈ A) (e : G.Adj x y) : False := by
    have path := ((one (mem_filter.mp hx).2).join (one e)).join (one (mem_filter.mp hy).2.symm)
    obtain ⟨w,hw⟩ := path
    obtain ⟨z,c,cyc,odd,le⟩ := oddCycleOfClosedWalk w (by rw [hw]; decide)
    have := hg z c cyc odd
    omega
  obtain ⟨F,le,cover⟩ := row_count G (R \ A) R (#A) (fun x hx => top x (mem_sdiff.mp hx).1)
  let order (z : V × V) := if Fintype.equivFin V z.1 < Fintype.equivFin V z.2 then z else z.swap
  have incl : internal G R ⊆ F.image order := by
    rintro ⟨x,y⟩ hz
    obtain ⟨both,e,lt⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp both
    by_cases ax : x ∈ A
    · have ay : y ∉ A := fun ay => indep ax ay e
      exact mem_image.mpr ⟨(y,x),cover y (mem_sdiff.mpr ⟨hy,ay⟩) x hx e.symm,
        by simp only [order,ite_eq_right (not_lt.mpr lt.le),Prod.swap_prod_mk]⟩
    exact mem_image.mpr ⟨(x,y),cover x (mem_sdiff.mpr ⟨hx,ax⟩) y hy e,
      by simp only [order,ite_eq_left lt]⟩
  have big := (card_le_card incl).trans (card_image_le.trans le)
  have eq : #(R \ A)+#A = #R := by rw [card_sdiff_of_subset sub]; have := card_le_card sub; omega
  rw [← eq]
  nlinarith [sq_nonneg ((#(R \ A):ℤ)-#A)]

def dominates (G : SimpleGraph V) (S : Finset V) := ∀ x ∉ S, ∃ y ∈ S, G.Adj x y

def leftOver (G : SimpleGraph V) (C : ℤ → V) (m q : ℕ) := #(band G C m q)ᶜ

omit [Fintype V] [NeZero m] in
lemma dominates.mono {S T : Finset V} (dom : dominates G S) (sub : S ⊆ T) :
    dominates G T := by
  intro x hx
  obtain ⟨y,hy,e⟩ := dom x (fun h => hx (sub h))
  exact ⟨y,sub hy,e⟩

lemma loss (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (width : 4*(q+1)+3 < m) (dom : dominates G (band G C m (q+1)))
    (bad : ¬Covered G true (((Fintype.card V:ℝ)/m)^2)) :
    4*Fintype.card V + 5*m*leftOver G C m (q+1) < 8*m*leftOver G C m q := by
  let A := band G C m q
  let S := band G C m (q+1)
  let R := Sᶜ
  let T := S \ A
  have gap : Fintype.card V * #R < m*(3*#(internal G R)+2*#(links G R T)) :=
    lt_of_not_ge fun le => bad (band_cut h hg ho width dom le)
  have small := mantel hg (by omega) R
  have edge : #(links G R T) ≤ #R*#T :=
    (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
  have eq : #Aᶜ = #R + #T := by
    have ha := card_add_card_compl A
    have hs := card_add_card_compl S
    have sub : A ⊆ S := nested h
    have := card_le_card sub
    unfold R T
    rw [card_sdiff_of_subset sub]
    omega
  change 4*Fintype.card V + 5*m*#R < 8*m*#Aᶜ
  rw [eq]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (#R))
  linarith only [gap,Nat.mul_le_mul_left m small,Nat.mul_le_mul_left m edge]

theorem iterated (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {L : ℕ} (steps : 0 < L) (width : 4*(q+L)+3 < m)
    (dom : dominates G (band G C m (q+1)))
    (lim : 3*m*leftOver G C m q*8^L + 4*Fintype.card V*5^L ≤ 4*Fintype.card V*8^L) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  by_contra bad
  apply lim.not_gt
  clear lim
  induction L generalizing q with
  | zero => omega
  | succ L ih =>
    have lt := loss h hg ho (by omega : 4*(q+1)+3 < m) dom bad
    have next : 4*Fintype.card V*8^L ≤
        3*m*leftOver G C m (q+1)*8^L + 4*Fintype.card V*5^L := by
      rcases Nat.eq_zero_or_pos L with rfl|pos
      · simp
      exact (ih pos (by omega) (dom.mono (nested h))).le
    rw [pow_succ,pow_succ]
    linarith only [next,Nat.mul_lt_mul_of_pos_right lt (by positivity : 0 < 8^L)]

lemma shrink (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (width : 4*(q+1)+3 < m) (dom : dominates G (band G C m (q+1)))
    (bad : ¬Covered G true (((Fintype.card V:ℝ)/m)^2)) :
    Fintype.card V * leftOver G C m (q+1) <
      m*(2*#(internal G (band G C m q)ᶜ) + #(internal G (band G C m (q+1))ᶜ)) := by
  let A := band G C m q
  let S := band G C m (q+1)
  let R := Sᶜ
  let T := S \ A
  let E := internal G Aᶜ
  have sub : R ⊆ Aᶜ := compl_subset_compl.mpr (nested h)
  let F := E.filter (fun z => z.1 ∈ R ∧ z.2 ∈ R)
  have incl : internal G R ⊆ F := by
    rintro ⟨x,y⟩ hz
    obtain ⟨both,e⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp both
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨sub hx,sub hy⟩,e⟩,hx,hy⟩
  let turnOut (z : V × V) := if z.1 ∈ R then z else z.swap
  have incl' : links G R T ⊆ (E \ F).image turnOut := by
    rintro ⟨x,y⟩ hz
    obtain ⟨both,e⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp both
    have no : y ∉ R := fun a => mem_compl.mp a (mem_sdiff.mp hy).1
    have out : y ∈ Aᶜ := mem_compl.mpr (mem_sdiff.mp hy).2
    rcases order_edge (sub hx) out e with b|b
    · exact mem_image.mpr ⟨(x,y),mem_sdiff.mpr ⟨b,fun a => no (mem_filter.mp a).2.2⟩,
        by simp [turnOut,hx]⟩
    exact mem_image.mpr ⟨(y,x),mem_sdiff.mpr ⟨b,fun a => no (mem_filter.mp a).2.1⟩,
      by simp [turnOut,no]⟩
  have le : #(internal G R)+#(links G R T) ≤ #E := by
    apply le_trans (Nat.add_le_add (card_le_card incl) ((card_le_card incl').trans card_image_le))
    have s : F ⊆ E := filter_subset _ _
    rw [card_sdiff_of_subset s]
    have := card_le_card s
    omega
  have gap : Fintype.card V * #R < m*(3*#(internal G R)+2*#(links G R T)) :=
    lt_of_not_ge fun le => bad (band_cut h hg ho width dom le)
  exact gap.trans_le (Nat.mul_le_mul_left m (show 3*#(internal G R)+2*#(links G R T)
    ≤ 2*#E+#(internal G R) by omega))

omit [NeZero m] in
lemma lift_dom (h : Circuit G m C) (dom : dominates G (band G C m (q+1))) (i : ℕ) :
    dominates G (band G C m (q+i+1)) := by
  induction i with
  | zero => exact dom
  | succ i prev => exact prev.mono (nested h)

theorem thin_tails (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {L b : ℕ} (width : 4*(q+L+1)+3 < m) (scale : 0 < b)
    (long : 2*m*b^L ≤ (b+1)^L)
    (dom : dominates G (band G C m (q+1)))
    (sparse : ∀ j, q ≤ j → j ≤ q+L →
      (3*b+2)*m*#(internal G (band G C m j)ᶜ) ≤ b*Fintype.card V * leftOver G C m j) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  by_contra bad
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨C 0⟩
  have drop : (b+1)^L * leftOver G C m (q+L) ≤ b^L * leftOver G C m q := by
    clear long
    induction L with
    | zero => simp
    | succ L ih =>
      have old := ih (by omega) (fun j hj hj' => sparse j hj (by omega))
      have gap := shrink h hg ho (by omega) (lift_dom h dom L) bad
      have dec : (b+1)*leftOver G C m (q+L+1) < b*leftOver G C m (q+L) := by
        apply lt_of_mul_lt_mul_left _ pos.le
        linarith only [Nat.mul_lt_mul_of_pos_left gap (by omega : 0 < 3*b+2),
          sparse (q+L) (by omega) (by omega),sparse (q+L+1) (by omega) (by omega)]
      rw [Nat.add_succ q L,pow_succ,pow_succ,mul_assoc]
      apply le_trans (Nat.mul_le_mul_left _ dec.le)
      rw [mul_left_comm,mul_comm (b^L) b,mul_assoc b (b^L)]
      exact Nat.mul_le_mul_left b old
  have gap := loss h hg ho width (lift_dom h dom L) bad
  have bound : leftOver G C m q ≤ Fintype.card V := card_le_univ _
  linarith only [Nat.mul_lt_mul_of_pos_left gap (by positivity : 0 < b^L),drop,
    Nat.mul_le_mul_left (b^L) bound,Nat.mul_le_mul_right (leftOver G C m (q+L)) long,
    Nat.zero_le (b^L*m*leftOver G C m (q+L+1))]

omit [NeZero m] in
lemma room (hm : 41 ≤ m) : ∃ L : ℕ, 4*(1+L+1)+3 < m ∧ 2*m ≤ 2^L := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases low : m ≤ 44
    · exact ⟨7,by omega,by norm_num; omega⟩
    obtain ⟨L,span,le⟩ := ih (m-4) (by omega) (by omega)
    exact ⟨L+1,by omega,by rw [pow_succ]; omega⟩

theorem near_cycle (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (dom : dominates G (band G C m 2))
    (few : 10*m*leftOver G C m 1 ≤ 13*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  apply iterated (q:=1) (L:=8) h hg ho (by decide) (by omega) dom
  norm_num
  linarith only [few,Nat.zero_le (Fintype.card V)]

theorem sparse_after (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {L b d : ℕ} (width : 4*(q+L+1)+3 < m) (scale : 0 < b)
    (long : 2*m*b^L ≤ (b+1)^L) (dom : dominates G (band G C m (q+1)))
    (lim : (3*b+2)*m*d ≤ b*Fintype.card V)
    (sparse : ∀ U ⊆ (band G C m q)ᶜ, U.Nonempty → ∃ x ∈ U, #(row G U x) ≤ d) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  apply thin_tails h hg ho width scale long dom
  intro j hj last
  clear last
  have sub : band G C m q ⊆ band G C m j := by
    induction j, hj using Nat.le_induction with
    | base => exact Subset.refl _
    | succ j _ ih => exact ih.trans (nested h)
  let R := (band G C m j)ᶜ
  have le : #(internal G R) ≤ d*#R := by
    apply count_once _ (fun _ hp => (mem_filter.mp hp).2.1) _ R
      (fun U hu => sparse U (hu.trans (compl_subset_compl.mpr sub)))
      (fun _ hp => mem_product.mp (mem_filter.mp hp).1)
    intro a b e f
    exact (mem_filter.mp e).2.2.not_ge (mem_filter.mp f).2.2.le
  exact (Nat.mul_le_mul_left ((3*b+2)*m) le).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ lim)

theorem sparse_remainder (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (dom : dominates G (band G C m 2)) {d : ℕ}
    (lim : 5*m*d ≤ Fintype.card V)
    (sparse : ∀ U ⊆ (band G C m 1)ᶜ, U.Nonempty → ∃ x ∈ U, #(row G U x) ≤ d) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  obtain ⟨L,width,long⟩ := room hm
  exact sparse_after h hg ho width (by decide : 0 < 1) (by simpa using long) dom
    (d:=d) (by simpa using lim) sparse

end MasterThesis.Layers.Bridge.Rim
