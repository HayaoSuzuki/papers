module
public import ChapterTwo.RemoteColor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m q : ℕ} {C : ℤ → V} [NeZero m]

lemma capped_deficit {D t a b E : ℝ} (hd : 0 < D) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ E) (cap : t^2+E ≤ D^2)
    (bad : D^2 < a*b+E) : (D+t)*(2*D-a-b) < 2*E := by
  have wide : 2*t < a+b := by
    by_contra! small
    linarith only [sq_nonneg (a-b),bad,cap,
      pow_le_pow_left₀ (add_nonneg ha hb) small 2]
  by_cases h : a+b ≤ 2*D
  · linarith only [bad,sq_nonneg (a-b),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr wide.le)]
  linarith only [mul_lt_mul_of_pos_left (not_le.mp h) (add_pos_of_pos_of_nonneg hd ht),he]

lemma capped_select (w e : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i)
    {D r : ℝ} (hd : 0 < D) (total : (∑ i, w i)+r = m*D)
    {t : ℝ} (ht : 0 ≤ t) (cap : ∀ i, t^2+e i ≤ D^2) (allow : ∑ i, e i ≤ (D+t)*r) :
    ∃ i, w i*w (i+1)+e i ≤ D^2 := by
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin m))
    (fun i _ => capped_deficit hd ht (hw i) (hw (i+1)) (he i) (cap i) (bad i))
  have shift : ∑ i, w (i+1) = ∑ i, w i := Equiv.sum_comp (Equiv.addRight 1) w
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,shift,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
  linarith only [strict,allow,congrArg (fun z => (D+t)*z) total]

lemma capped_sweep (S : Finset V) (f : V → Fin m) (c : Fin m → V → Fin 2)
    (T : Fin m → Finset (V × V))
    (hit : ∀ i x y, G.Adj x y → c i x = c i y →
      (x ∈ S ∧ y ∈ S ∧ f x = i ∧ f y = i+1) ∨
      (y ∈ S ∧ x ∈ S ∧ f y = i ∧ f x = i+1) ∨ (x,y) ∈ T i ∨ (y,x) ∈ T i)
    {t : ℝ} (ht : 0 ≤ t)
    (cap : ∀ i, t^2+#(T i) ≤ ((Fintype.card V:ℝ)/m)^2)
    (lim : ∑ i, (#(T i):ℝ) ≤ ((Fintype.card V:ℝ)/m+t)*#Sᶜ) :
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
  rcases isEmpty_or_nonempty V with h|h
  · exact ⟨fun _ => 0,∅,by simp,fun x => isEmptyElim x⟩
  obtain ⟨i,hi⟩ := capped_select w _ (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
    (by unfold D; positivity) total ht cap lim
  refine ⟨c i,A i ×ˢ A (i+1) ∪ T i,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [card_product,Nat.cast_add,Nat.cast_mul]
    exact hi
  intro x y e eq
  simp only [mem_union,mem_product,A,mem_filter,↓reduceIte]
  rcases hit i x y e eq with h|h|h|h <;> tauto

omit [NeZero m] [Fintype V] in
lemma preferred {A S : Finset V} (sub : A ⊆ S) (G : SimpleGraph V) :
    ∃ a : V → V, ∀ x, Contact G S x → a x ∈ S ∧ G.Adj x (a x) ∧
      (∀ y ∈ A, G.Adj x y → a x ∈ A) := by
  have pick (x : V) : ∃ z, Contact G S x → z ∈ S ∧ G.Adj x z ∧
      (∀ y ∈ A, G.Adj x y → z ∈ A) := by
    by_cases hit : Contact G S x
    swap
    · exact ⟨x,fun no => (hit no).elim⟩
    by_cases use : Contact G A x
    · obtain ⟨y,hy,e⟩ := use
      exact ⟨y,fun _ => ⟨sub hy,e,fun _ _ _ => hy⟩⟩
    obtain ⟨y,hy,e⟩ := hit
    exact ⟨y,fun _ => ⟨hy,e,fun z hz ez => (use ⟨z,hz,ez⟩).elim⟩⟩
  exact Classical.axiomOfChoice pick

lemma boundary_colors (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (span : 4*(q+1)+24 ≤ m) (f : V → Fin m) (a : V → V) (c : V → Fin m → Fin 2)
    (prev : ∀ x, anchored G C m q x → Pin G C q x (f x).val)
    (next : ∀ x, anchored G C m (q+1) x → Pin G C (q+1) x (f x).val)
    (ha : ∀ x, Contact G (band G C m (q+1)) x → a x ∈ band G C m (q+1) ∧ G.Adj x (a x) ∧
      (∀ y ∈ band G C m q, G.Adj x y → a x ∈ band G C m q))
    (fix : ∀ x ∈ (band G C m (q+1))ᶜ, Contact G (band G C m (q+1)) x →
      ∀ s, c x s = tint s (f (a x)) 1) :
    let S := band G C m (q+1)
    let A := band G C m q
    ∃ F : Fin m → Finset (V × V),
      (∑ i, #(F i)) ≤ 2 * #Sᶜ * #(S \ A) ∧
      ∀ i x y, x ∉ S → y ∈ S → G.Adj x y → c x i = paint i (f y) →
        y ∉ A ∧ (x,y) ∈ F i := by
  intro S A
  let L := links G Sᶜ (S \ A)
  let P (i : Fin m) (z : V × V) := paint i (f (a z.1)) ≠ paint i (f z.2)
  refine ⟨fun i => L.filter (P i),?_,?_⟩
  · have step : ∑ i, #(L.filter (P i)) ≤ #L*2 := by
      apply incidence
      rintro ⟨x,y⟩ hp
      obtain ⟨both,edge⟩ := mem_filter.mp hp
      obtain ⟨_,hy⟩ := mem_product.mp both
      have mem : y ∈ S := (mem_sdiff.mp hy).1
      obtain ⟨ax,ex,_⟩ := ha x ⟨y,mem,edge⟩
      exact pair_cost ho (pins h hg ho (next _ (mem_band.mp ax)) (next _ (mem_band.mp mem))
        ((one ex.symm).join (one edge)) (by omega))
    have le : #L ≤ #Sᶜ * #(S \ A) :=
      (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
    linarith only [step,le]
  intro i x y hx hy e eq
  have contact : Contact G S x := ⟨y,hy,e⟩
  rw [fix x (mem_compl.mpr hx) contact i,tint_start] at eq
  have ne : paint i (f (a x)) ≠ paint i (f y) := by
    intro b
    rw [b] at eq
    generalize paint i (f y) = t at eq
    fin_cases t <;> contradiction
  have out : y ∉ A := by
    intro old
    obtain ⟨_,edge,use⟩ := ha x contact
    have same := single h hg ho (prev _ (mem_band.mp (use _ old e)))
      (prev _ (mem_band.mp old)) edge e (by omega) (fun pin => hx (mem_band.mpr pin))
    exact ne (congrArg (paint i) same)
  have l : (x,y) ∈ L := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_compl.mpr hx,mem_sdiff.mpr ⟨hy,out⟩⟩,e⟩
  exact ⟨out,mem_filter.mpr ⟨l,ne⟩⟩

omit [Fintype V] [NeZero m] in
lemma reduce_cover (F : Fin m → Finset (V × V)) (E : Finset (V × V)) :
    ∃ T : Fin m → Finset (V × V),
      (∀ i, #(T i) ≤ #E) ∧ (∑ i, #(T i)) ≤ ∑ i, #(F i) ∧
      ∀ i x y, ((x,y) ∈ E ∨ (y,x) ∈ E) → ((x,y) ∈ F i ∨ (y,x) ∈ F i) →
        (x,y) ∈ T i ∨ (y,x) ∈ T i := by
  refine ⟨fun i => if #E ≤ #(F i) then E else F i,?_,?_,?_⟩
  · intro i
    dsimp only
    split <;> omega
  · apply sum_le_sum
    intro i _
    dsimp only
    split <;> omega
  intro i x y he hf
  dsimp only
  split <;> assumption

theorem priced_sweep (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) {K : ℕ} (space : Room m q K) {t : ℝ} (ht : 0 ≤ t)
    (capMax : t^2 + (leftOver G C m q:ℝ)^2/4 ≤ ((Fintype.card V:ℝ)/m)^2)
    (allow : 40*(leftOver G C m q:ℝ) + K*leftOver G C m (q+1) ≤
      40*(leftOver G C m (q+1):ℝ) + 20*((Fintype.card V:ℝ)/m+t)) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  have span := space.2.1
  let A := band G C m q
  let S := band G C m (q+1)
  have sub : A ⊆ S := nested h
  obtain ⟨f,prev,next⟩ := labelling (q:=q) h
  obtain ⟨a,ha⟩ := preferred sub G
  have lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val := fun x hx => next x (mem_band.mp hx)
  obtain ⟨c,T,_,fix,cost,hit⟩ := remote_plan (a:=a) (U:=Sᶜ) h hg ho hm space lab
    (fun x _ con => ⟨(ha x con).1,(ha x con).2.1⟩)
  obtain ⟨F,price,cross⟩ := boundary_colors h hg ho span f a c prev next ha fix
  obtain ⟨W,cap,total,keep⟩ := reduce_cover (fun i => F i ∪ T i) (internal G Aᶜ)
  have sum : 20*(∑ i, #(W i)) + 40*#Sᶜ^2 ≤ 40*#Aᶜ*#Sᶜ + K*#Sᶜ^2 := by
    have bound := total.trans (sum_le_sum fun i _ => card_union_le (F i) (T i))
    rw [sum_add_distrib] at bound
    have eq : #Aᶜ = #Sᶜ + #(S \ A) := by
      have ha' := card_add_card_compl A
      have hs := card_add_card_compl S
      rw [card_sdiff_of_subset sub]
      have := card_le_card sub
      omega
    rw [eq]
    change ∑ i, #(F i) ≤ 2*#Sᶜ*#(S \ A) at price
    linarith only [bound,price,cost]
  let col (i : Fin m) (x : V) := if x ∈ S then paint i (f x) else c x i
  apply capped_sweep S f col W _ ht
  · intro i
    have e : 4*(#(W i):ℝ) ≤ (#(Aᶜ):ℝ)^2 := by
      exact_mod_cast (Nat.mul_le_mul_left 4 (cap i)).trans (mantel hg (by omega) Aᶜ)
    change t^2 + (#(Aᶜ):ℝ)^2/4 ≤ _ at capMax
    linarith only [e,capMax]
  · have total' : 20*(∑ i, (#(W i):ℝ)) + 40*(#Sᶜ:ℝ)^2 ≤
        40*(#Aᶜ:ℝ)*#Sᶜ + K*(#Sᶜ:ℝ)^2 := by exact_mod_cast sum
    change 40*(#Aᶜ:ℝ) + K*#Sᶜ ≤ 40*(#Sᶜ:ℝ) + _ at allow
    linarith only [total',mul_le_mul_of_nonneg_right allow (Nat.cast_nonneg (α:=ℝ) #Sᶜ)]
  intro i x y e eq
  have out {z : V} (hz : z ∉ S) : z ∈ Aᶜ := mem_compl.mpr fun ha => hz (sub ha)
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [col,ite_eq_left hx,ite_eq_left hy] at eq
    rcases adjacent (pins h hg ho (lab _ hx) (lab _ hy) (one e) (by omega)) with step|step
    · rw [← step] at eq
      have key := next_paint ho eq
      exact .inl ⟨hx,hy,key.symm,by rw [key,step]⟩
    rw [← step] at eq
    have key := next_paint ho eq.symm
    exact .inr (.inl ⟨hy,hx,key.symm,by rw [key,step]⟩)
  · simp only [col,ite_eq_left hx,ite_eq_right hy] at eq
    obtain ⟨no,b⟩ := cross i y x hy hx e.symm eq.symm
    exact .inr (.inr (keep i x y (order_edge (mem_compl.mpr no) (out hy) e)
      (.inr (mem_union_left _ b))))
  · simp only [col,ite_eq_right hx,ite_eq_left hy] at eq
    obtain ⟨no,b⟩ := cross i x y hx hy e eq
    exact .inr (.inr (keep i x y (order_edge (out hx) (mem_compl.mpr no) e)
      (.inl (mem_union_left _ b))))
  simp only [col,ite_eq_right hx,ite_eq_right hy] at eq
  have b := hit x (mem_compl.mpr hx) y (mem_compl.mpr hy) e i eq
  exact .inr (.inr (keep i x y (order_edge (out hx) (out hy) e)
    (b.imp (mem_union_right _) (mem_union_right _))))

theorem unrestricted (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (margin : Margin m q) (few : 509*m*leftOver G C m q ≤ 440*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  have space : Room m q 44 := by
    refine ⟨by decide,margin 3 (by omega),?_⟩
    intro j _ short
    have : ¬7*j^2 < 2*m := fun h => short.not_ge (margin j h)
    omega
  let D := (Fintype.card V:ℝ)/m
  have bound : 509*(leftOver G C m q:ℝ) ≤ 440*D := by
    unfold D
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have e : 509*(m:ℝ)*leftOver G C m q ≤ 440*Fintype.card V := by exact_mod_cast few
    linarith
  have sub : (leftOver G C m (q+1):ℝ) ≤ leftOver G C m q :=
    Nat.cast_le.mpr (card_le_card (compl_le_compl (nested h)))
  apply priced_sweep h hg ho hm space (by positivity : (0:ℝ) ≤ (459/509)*D)
  · change _ ≤ D^2
    linarith only [pow_le_pow_left₀ (by positivity) bound 2]
  · change _ ≤ _ + 20*(D+_)
    linarith only [bound,sub]

end MasterThesis.Layers.Bridge.Rim
