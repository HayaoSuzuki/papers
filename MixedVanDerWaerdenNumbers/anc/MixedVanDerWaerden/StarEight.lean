module
public import MixedVanDerWaerden.FaceEight
public import MixedVanDerWaerden.StarObstruction
import Mathlib.Tactic.FinCases

/-! Excluding surplus three at side eight. The two types of projection
triples use the same line and layer arguments. For a lift, the last
step orders its rows by the fixed coordinates of a collision. -/

@[expose] public section
noncomputable section
namespace MixedVanDerWaerden.Eight
open Finset Function

variable {C : Finset (I → L)} {p q : I → L}

/-- A double hit in any line must be witnessed in every projection
with the constant coordinate removed. -/
private def Pins (C : Finset (I → L)) (p q : I → L) :=
  ∀ x S s, S.Nonempty → ∀ j, j ∉ S → ∀ a b, a ≠ b →
    cubeLine x S s a ∈ C → cubeLine x S s b ∈ C →
    ∃ r, r ≠ j ∧ ∃ t, ∀ i, i ≠ j → update p r (q r) i = cubeLine x S s t i

private lemma star_pins (h : CubeCover C) (size : #C = 515)
    (A : I → Finset (I → L)) (sub : ∀ j, A j ⊆ C) (core : ∀ j, CoreAt (A j) j)
    (star : ProjectionStar (fun j => C \ A j)) :
    ∃ p q, (∀ i, p i ≠ q i) ∧ Pins C p q := by
  obtain ⟨p,q,diff,rows⟩ := star
  refine ⟨p,q,diff,?_⟩
  intro x S s hs j hj a b ne ha hb
  obtain ⟨y,hy,t,ht⟩ := surplus_witness (cube_faces h) j (core j) x S s hs hj ne ha hb
  let T := (univ : Finset I).erase j
  have sz : #(C \ A j) = 3 := by
    rw [card_sdiff_of_subset (sub j),size,core_size (core j) (by decide)]
    decide
  have r (i : ↥T) := rows j i (mem_erase.mp i.property).1
  choose f hf fit using r
  have inj : Injective f := by
    intro i l eq
    apply Subtype.ext
    by_contra il
    have hi := (mem_erase.mp i.property).1
    have e := (fit i i hi).symm.trans ((congrFun eq i).trans (fit l i hi))
    exact diff i (by simpa [il] using e.symm)
  have all : univ.image f = C \ A j := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hf i)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,sz]
    simp [T,I]
  obtain ⟨i,_,rfl⟩ := mem_image.mp (all.symm ▸ hy : y ∈ univ.image f)
  exact ⟨i,(mem_erase.mp i.property).1,t,fun l il => (fit i l il).symm.trans (ht l il)⟩

private abbrev Rows := ℕ → I → L

private def Table (C : Finset (I → L)) (star : Bool) (R : I ≃ I) (P : Rows) :=
  ∀ x S s, S.Nonempty → ∀ j, j ∉ S → ∀ a b, a ≠ b →
    cubeLine x S s a ∈ C → cubeLine x S s b ∈ C →
    ∃ r : I, (if star then r ≠ R j else r.val < 3) ∧
      ∃ t, ∀ i, i ≠ j → P (change star r (R i)) i = cubeLine x S s t i

private def pairRows (p q : I → L) : Rows := fun r => if r = 0 then p else q

private lemma as_table (pin : Pins C p q) (R : I ≃ I) :
    Table C true R (pairRows p q) := by
  intro x S s hs j hj a b ne ha hb
  obtain ⟨r,d,t,f⟩ := pin x S s hs j hj a b ne ha hb
  refine ⟨R r,R.injective.ne d,t,?_⟩
  intro i ij
  rw [← f i ij]
  by_cases ir : i = r
  · simp [change,pairRows,ir]
  have diff : (R i).val ≠ (R r).val := fun e => ir (R.injective (Fin.ext e))
  simp [change,pairRows,ir,diff]

variable {P : ℕ → I → L} {star : Bool} {R : I ≃ I}

/-- In a layer missing all table letters, its four main diagonals
must use all four reflection pairs. -/
private lemma clean_layer (h : CubeCover C) (pin : Table C star R P) (j : I) (u a : L)
    (out : ∀ n, n < (if star then 2 else 3) → P n j ≠ u) :
    ∃ y ∈ C, y j = u ∧ ∀ i, i ≠ j → y i = a ∨ y i = a.rev := by
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
    (show #({j} : Finset I) < #(univ : Finset I) by simp [I])
  have lj : l ≠ j := by simpa using hl
  let S := (univ : Finset I).erase j
  let x := fun _ : I => u
  have ne : S.Nonempty := ⟨l,mem_erase.mpr ⟨lj,mem_univ _⟩⟩
  choose g hg using fun s => h x S s ne
  let turn (s : I → Bool) := fun i => if i = j then s i else !(s i)
  let f (s : I → Bool) := if s l then (g (turn s)).rev else g s
  have hit (s) : cubeLine x S s (f s) ∈ C := by
    by_cases e : s l = true
    · have eq : cubeLine x S s (f s) = cubeLine x S (turn s) (g (turn s)) := by
        funext i
        by_cases ij : i = j <;> cases b : s i <;> simp [cubeLine,S,ij,f,e,turn,b]
      exact eq.symm ▸ hg _
    · simpa only [f,ite_eq_right e] using hg s
  have inj : Injective (fun s => (s j,f s)) := by
    intro s w eq
    obtain ⟨same,value⟩ : s j = w j ∧ f s = f w := Prod.mk.inj eq
    by_contra diff
    have agree : ∃ i, i ≠ j ∧ s i = w i := by
      by_contra! bad
      have tw : w = turn s := by
        funext i
        by_cases ij : i = j
        · simp [turn,ij,same]
        · have := bad i ij
          cases b : s i <;> cases c : w i <;> simp_all [turn]
      have invol : turn (turn s) = s := by
        funext i
        by_cases ij : i = j <;> simp [turn,ij]
      have rev : f (turn s) = (f s).rev := by
        have b : turn s l = !(s l) := by simp [turn,lj]
        cases c : s l <;> simp [f,b,c,invol]
      rw [tw,rev] at value
      exact reflection_free (by decide) _ value.symm
    obtain ⟨i,ij,si⟩ := agree
    let U := univ.filter fun t => s t ≠ w t
    let z := cubeLine x S s (f s)
    obtain ⟨r,hr⟩ := Function.ne_iff.mp diff
    have nn : U.Nonempty := ⟨r,by simp [U,hr]⟩
    have start : cubeLine z U s (f s) = z := by
      funext t
      by_cases tj : t = j <;> simp [z,S,U,cubeLine,tj,same]
    have stop : cubeLine z U s (f s).rev = cubeLine x S w (f w) := by
      funext t
      by_cases tj : t = j
      · simp [z,S,U,cubeLine,tj,same]
      cases b : s t <;> cases c : w t <;> simp [z,S,U,cubeLine,tj,b,c,value]
    obtain ⟨v,hv,t,fit⟩ := pin z U s nn i (by simp [U,si]) _ _
      (reflection_free (by decide) (f s)).symm (start.symm ▸ hit s) (stop.symm ▸ hit w)
    have fail := fit j ij.symm
    have bound : change star v (R j) < (if star then 2 else 3) := by
      cases star <;> simp [change] at hv ⊢
      · exact hv
      · split <;> decide
    exact out _ bound (by simpa [z,S,U,x,cubeLine,same] using fail)
  have sur := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [I]⟩).2
  obtain ⟨s,eq⟩ := sur (false,a)
  have val : f s = a := (Prod.mk.inj eq).2
  refine ⟨_,hit s,by simp [cubeLine,S,x],?_⟩
  intro i ij
  cases b : s i <;> simp [cubeLine,S,ij,b,val]

private def idx (i : ℕ) : I := ⟨i%4,by omega⟩

private def value (P : Rows) (r i : ℕ) := P r (idx i)

private def recode (lab : L ≃ L) (R : I ≃ I) (s : I → Bool) (p : I → L) (i : I) :=
  lab.symm (twist (s (R.symm i)) (p (R.symm i)))

private def data (C : Finset (I → L)) (lab : L ≃ L) (R : I ≃ I) (s : I → Bool)
    (star : Bool) (P : Rows) : StarData where
  cell n := decode lab R s n ∈ C
  tag r i u := (value P r i).val = u
  onLine a b c d j r := ∃ t : L, ∀ i : ℕ, i < 4 → i ≠ j →
    entry a b c d i < 10 ∧ (value P (change star r i) i).val = slot (entry a b c d i) t

private lemma idx_val (i : I) : idx i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma getEntry (a b c d : ℕ) (i : I) :
    entry a b c d i = ![a,b,c,d] i := by fin_cases i <;> rfl

private lemma shift (lab : L ≃ L) (R : I ≃ I) (s : I → Bool)
    (p : I → L) (i : I) :
    twist (s i) (lab (recode lab R s p (R i))) = p i := by
  simp only [recode,R.symm_apply_apply,Equiv.apply_symm_apply]
  cases b : s i <;> simp [twist]

private lemma line_model (h : CubeCover C) (pin : Table C star R P)
    {lab : L ≃ L} (pair : paired lab) (s : I → Bool)
    (a b c d : ℕ) (go : moving a b c d = true) :
    let D := data C lab R s star (fun n => recode lab R s (P n))
    Hit D.cell (line a b c d) ∧
    ∀ j x y : ℕ, j < 4 → entry a b c d j < 8 → x < y → y < 8 →
      D.cell (line a b c d x) → D.cell (line a b c d y) →
      ∃ r : I, (if star then r.val ≠ j else r.val < 3) ∧ D.wit a b c d j r := by
  simp only [moving,decide_eq_true_eq] at go
  obtain ⟨aa,bb,cc,dd,move⟩ := go
  let w (i : I) := ![a,b,c,d] (R i)
  let S := univ.filter fun i => 8 ≤ w i
  let z (i : I) := twist (s i) (lab (letter (w i)))
  let dir (i : I) := if w i = 8 then s i else !(s i)
  have hs : S.Nonempty := by
    rcases move with ha|hb|hc|hd
    · exact ⟨R.symm 0,by simp [S,w,ha]⟩
    · exact ⟨R.symm 1,by simp [S,w,hb]⟩
    · exact ⟨R.symm 2,by simp [S,w,hc]⟩
    · exact ⟨R.symm 3,by simp [S,w,hd]⟩
  have eq (t : L) : decode lab R s (line a b c d t) = cubeLine z S dir (lab t) := by
    funext i
    unfold decode
    rw [line_digits]
    change twist (s i) (lab (letter (slot (w i) t))) = _
    by_cases v : w i < 8
    · simp [slot,v,cubeLine,z,S,Nat.not_le.mpr v]
    have ht : letter t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    by_cases m : w i = 8
    · simp [slot,m,cubeLine,S,dir,ht,twist]
    · have vv := le_of_not_gt v
      cases q : s i <;> simp [slot,v,m,cubeLine,S,dir,vv,pair t,twist,q]
  constructor
  · obtain ⟨t,ht⟩ := h z S dir hs
    refine ⟨lab.symm t,?_⟩
    change decode lab R s (line a b c d (lab.symm t)) ∈ C
    rwa [eq,lab.apply_symm_apply]
  intro j x y hj fixed xy hy hx hyy
  let J : I := ⟨j,hj⟩
  let X : L := ⟨x,by omega⟩
  let Y : L := ⟨y,hy⟩
  have fix : R.symm J ∉ S := by
    rw [show j = J.val from rfl,getEntry] at fixed
    simp [S,w,Nat.not_le.mpr fixed]
  change decode lab R s (line a b c d X) ∈ C at hx
  change decode lab R s (line a b c d Y) ∈ C at hyy
  rw [eq] at hx hyy
  obtain ⟨r,ne,t,fit⟩ := pin z S dir hs _ fix _ _
    (lab.injective.ne (show X ≠ Y from fun e => xy.ne (congrArg Fin.val e))) hx hyy
  rw [R.apply_symm_apply] at ne
  have cond : (if star then r.val ≠ j else r.val < 3) := by
    cases star
    · exact ne
    · exact fun e => ne (Fin.ext e)
  refine ⟨r,cond,lab.symm t,?_⟩
  intro i hi ij
  let l : I := ⟨i,hi⟩
  have letterAt :
      entry (if j = 0 then 0 else a) (if j = 1 then 0 else b)
        (if j = 2 then 0 else c) (if j = 3 then 0 else d) i = ![a,b,c,d] l := by
    rw [← getEntry]
    change _ = entry a b c d i
    unfold entry
    split_ifs <;> omega
  rw [letterAt]
  have lt : ![a,b,c,d] l < 10 := by generalize l = v; fin_cases v <;> assumption
  refine ⟨lt,?_⟩
  have E : value (fun n => recode lab R s (P n)) (change star r i) i =
      letter (slot (![a,b,c,d] l) (lab.symm t)) := by
    apply lab.injective
    apply twist_inj (s (R.symm l))
    have e := fit (R.symm l) (R.symm.injective.ne (show l ≠ J from fun e => ij (congrArg Fin.val e)))
    have right := congrFun (eq (lab.symm t)) (R.symm l)
    unfold decode at right
    rw [line_digits,R.apply_symm_apply,lab.apply_symm_apply] at right
    rw [right,← e]
    have il : idx i = l := idx_val l
    have a := shift lab R s (P (change star r i)) (R.symm l)
    rw [R.apply_symm_apply] at a
    rw [R.apply_symm_apply]
    simpa only [value,il] using a
  rw [E]
  apply Nat.mod_eq_of_lt
  have bit : (lab.symm t).val ^^^ 1 < 8 := by generalize lab.symm t = v; fin_cases v <;> decide
  unfold slot
  split_ifs <;> omega

private lemma block_model (h : CubeCover C) (pin : Table C star R P)
    {lab : L ≃ L} (pair : paired lab) (s : I → Bool)
    (j u a : ℕ) (hj : j < 4) (hu : u < 8) (ha : a < 4) :
    let D := data C lab R s star (fun n => recode lab R s (P n))
    ¬D.tag 0 j u → ¬D.tag 1 j u → ¬D.tag (if star then 1 else 2) j u → Hit D.cell (corner j u a) := by
  let J : I := ⟨j,hj⟩
  let b := letter (2*a)
  let v := letter (2*a+1)
  let i := R.symm J
  have ne (z : I → L) (out : (recode lab R s z (idx j)).val ≠ u) :
      z i ≠ twist (s i) (lab (letter u)) := by
    intro eq
    apply out
    have E : recode lab R s z (idx j) = letter u := by
      rw [show idx j = J from idx_val J,show J = R i from (R.apply_symm_apply _).symm]
      exact lab.injective (twist_inj _ ((shift lab R s z i).trans eq))
    rw [E]
    exact Nat.mod_eq_of_lt hu
  intro D hp hq hr
  have out : ∀ n : ℕ, n < (if star then 2 else 3) →
      P n i ≠ twist (s i) (lab (letter u)) := by
    intro n bound
    apply ne
    by_cases f : n = 0
    · subst n; exact hp
    by_cases g : n = 1
    · subst n; exact hq
    have eq : n = (if star then 1 else 2) := by split_ifs at * <;> omega
    rw [eq]
    exact hr
  obtain ⟨y,hy,yj,off⟩ := clean_layer h pin i _ (lab b) out
  obtain ⟨fixed,rest,inj⟩ := corner_digits J hu ha
  let f (z : L × Bool) (l : I) :=
    if l = J then z.2 else decide (digit (corner j u a z.1) l = b)
  have fi : Injective f := by
    rintro ⟨t,c⟩ ⟨r,d⟩ e
    have cd : c = d := by simpa [f] using congrFun e J
    refine Prod.ext (inj ?_) cd
    funext l
    by_cases lj : l = J
    · exact lj.symm ▸ ((fixed t).trans (fixed r).symm)
    have bits : digit (corner j u a t) l = b ↔ digit (corner j u a r) l = b := by
      simpa [f,lj] using congrFun e l
    by_cases h₁ : digit (corner j u a t) l = b
    · exact h₁.trans (bits.mp h₁).symm
    exact ((rest t l lj).resolve_left h₁).trans
      ((rest r l lj).resolve_left (mt bits.mpr h₁)).symm
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,by simp [I,L]⟩).2
  obtain ⟨⟨t,c⟩,same⟩ := sur (fun l => decide (twist (s (R.symm l)) (y (R.symm l)) = lab b))
  refine ⟨t,?_⟩
  have rev : lab v = (lab b).rev := by
    have bit : letter (b.val ^^^ 1) = v := by
      have ea : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases ea with rfl|rfl|rfl|rfl <;> unfold b v <;> decide
    exact (congrArg lab bit.symm).trans (pair b)
  have e : decode lab R s (corner j u a t) = y := by
    funext l
    by_cases li : l = i
    · subst l
      have eq : R i = J := R.apply_symm_apply _
      unfold decode
      rw [eq]; exact (congrArg (fun z => twist (s i) (lab z)) (fixed t)).trans yj.symm
    have lj : R l ≠ J := fun e => li ((R.eq_symm_apply).mpr e)
    have bits : digit (corner j u a t) (R l) = b ↔ twist (s l) (y l) = lab b := by
      simpa [f,lj] using congrFun same (R l)
    have eq : lab (digit (corner j u a t) (R l)) = twist (s l) (y l) := by
      by_cases m : digit (corner j u a t) (R l) = b
      · exact (congrArg lab m).trans (bits.mp m).symm
      rw [(rest t (R l) lj).resolve_left m]
      have d := mt bits.mpr m
      change lab v = _
      rw [rev]
      rcases off l li with u|u <;> cases k : s l <;> simp [twist,k,u] at d ⊢
    unfold decode
    rw [eq]
    cases s l <;> simp [twist]
  change decode lab R s (corner j u a t) ∈ C
  rwa [e]

private lemma row_rules (h : CubeCover C) (pin : Table C star R P) (diff : star = true → ∀ i, P 0 i ≠ P 1 i)
    {lab : L ≃ L} (pair : paired lab) (s : I → Bool)
    (even : star = true → ∀ i, (recode lab R s (P 0) i).val % 2 = 0) :
    RowRules star (data C lab R s star (fun n => recode lab R s (P n))) := by
  let V := fun n => recode lab R s (P n)
  constructor
  · intro r i
    exact ⟨value V r i,rfl⟩
  · intro r i u v ok a b
    exact (of_decide_eq_true ok).1.ne (Eq.trans (Eq.symm a) b)
  · intro i u st a b
    have eq : V 0 (idx i) = V 1 (idx i) := Fin.ext (Eq.trans a (Eq.symm b))
    exact diff st _ (twist_inj _ (lab.symm.injective eq))
  · intro i u st odd a
    exact absurd ((congrArg (· % 2) (show (V 0 (idx i)).val = u from a)).symm.trans (even st _))
      (by have := of_decide_eq_true odd; omega)
  · intro a b c d ok
    exact (line_model h pin pair s a b c d ok).1
  · intro j u a ok
    obtain ⟨hj,hu,ha⟩ := of_decide_eq_true ok
    exact block_model h pin pair s j u a hj hu ha
  · intro a b c d j x y ok m n h0 h1 h2
    obtain ⟨go,v⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hj,fixed,xy,hy⟩ := of_decide_eq_true v
    obtain ⟨r,ne,pr⟩ := (line_model h pin pair s a b c d go).2 j x y hj fixed xy hy m n
    have cases' : r.val = pick star j 0 ∨ r.val = pick star j 1 ∨ r.val = pick star j 2 := by
      have lt : r.val < 4 := r.isLt
      unfold pick skip
      cases star <;> simp at ne ⊢
      · omega
      · split_ifs <;> omega
    rcases cases' with e|e|e
    · exact h0 (e ▸ pr)
    · exact h1 (e ▸ pr)
    · exact h2 (e ▸ pr)
  · intro a b c d j r i ok onL miss
    obtain ⟨hi,ne,lt⟩ := of_decide_eq_true ok
    obtain ⟨t,ht⟩ := onL
    exact miss ((ht i hi ne).2.trans (by simp [slot,lt]))
  · intro a b c d j r i l t u ok onL tag miss
    obtain ⟨hi,hl,ij,lj,ii,ll,_,rfl⟩ := of_decide_eq_true ok
    obtain ⟨v,hv⟩ := onL
    obtain ⟨iv,e⟩ := hv i hi ij
    obtain ⟨lv,f⟩ := hv l hl lj
    apply miss
    change (value V (change star r i) i).val = t at tag
    change (value V (change star r l) l).val = _
    rw [f,← tag,e]
    have bound : v.val ^^^ 1 ^^^ 1 = v.val := by fin_cases v <;> decide
    unfold slot
    split_ifs <;> first | rfl | omega

private lemma rules (h : CubeCover C) (pin : Pins C p q) (diff : ∀ i, p i ≠ q i)
    {lab : L ≃ L} (pair : paired lab) (R : I ≃ I) (s : I → Bool)
    (even : ∀ i, (recode lab R s p i).val % 2 = 0) :
    RowRules true (data C lab R s true (fun n => recode lab R s (pairRows p q n))) :=
  row_rules h (as_table pin R) (fun _ => diff) pair s (fun _ => even)

private def orient (lab : L ≃ L) (p : I → L) (i : I) :=
  decide ((lab.symm (p i)).val % 2 = 1)

private lemma centre_even {lab : L ≃ L} (pair : paired lab) (p : I → L)
    (R : I ≃ I) (i : I) : (recode lab R (orient lab p) p i).val % 2 = 0 := by
  let t := lab.symm (p (R.symm i))
  have turn : lab.symm (p (R.symm i)).rev = letter (t.val ^^^ 1) := by
    apply lab.injective
    rw [pair,lab.apply_symm_apply,show lab t = p _ from lab.apply_symm_apply _]
  unfold recode twist orient
  split
  next odd =>
    rw [turn]
    have bit : ∀ x : L, x.val % 2 = 1 → (letter (x.val ^^^ 1)).val % 2 = 0 := by decide
    exact bit t (of_decide_eq_true odd)
  next even =>
    simp only [decide_eq_true_eq] at even
    omega

private lemma rotate (h : CubeCover C) (pin : Pins C p q) (diff : ∀ i, p i ≠ q i)
    (i l : I) (il : i ≠ l) (ne : p i ≠ p l) (opp : p i ≠ (p l).rev) : False := by
  obtain ⟨lab,pair,zero,two⟩ := alphabet ne opp
  let U := Equiv.swap i (0 : I)
  let R := U.trans (Equiv.swap (U l) 1)
  have iz : U i = 0 := by simp [U]
  have nz : U l ≠ 0 := by rw [← iz]; exact U.injective.ne il.symm
  have ri : R.symm 0 = i := by
    apply R.injective
    simp [R,iz,Equiv.swap_apply_def,nz.symm]
  have rl : R.symm 1 = l := by
    apply R.injective
    simp [R]
  have H := rules h pin diff pair R (orient lab p) (centre_even pair p R)
  apply separated_centres _ H
  · change (recode lab R (orient lab p) p 0).val = 0
    simp [recode,ri,orient,← zero,twist]
  · change (recode lab R (orient lab p) p 1).val = 2
    simp [recode,rl,orient,← two,twist]

private lemma same_pair (h : CubeCover C) (pin : Pins C p q) (diff : ∀ i, p i ≠ q i)
    (i l : I) : p l = p i ∨ p l = (p i).rev := by
  by_cases e : p l = p i
  · exact Or.inl e
  exact Or.inr (Classical.byContradiction fun ne => rotate h pin diff l i (fun eq => e (congrArg p eq)) e ne)

private lemma impossible (h : CubeCover C) (pin : Pins C p q) (diff : ∀ i, p i ≠ q i) :
    False := by
  have eq (i : I) (lab : L ≃ L) (zero : lab 0 = p i) (R : I ≃ I) (l : ℕ) :
      (data C lab R (fun v => decide (p v ≠ p i))
        true (fun n => recode lab R (fun v => decide (p v ≠ p i)) (pairRows p q n))).tag 0 l 0 := by
    change (recode lab R (fun v => decide (p v ≠ p i)) p (idx l)).val = 0
    have rev := reflection_free (by decide : Even 8) (p i)
    have base : lab.symm (p i) = 0 := by rw [← zero]; simp
    rcases same_pair h pin diff i (R.symm (idx l)) with e|e <;>
      simp [recode,e,twist,rev,base]
  have norm (i : I) (lab : L ≃ L) (pair : paired lab) (zero : lab 0 = p i) (R : I ≃ I) :=
    rules h pin diff pair R (fun v => decide (p v ≠ p i)) (by
      intro v
      have a : (recode lab R (fun w => decide (p w ≠ p i)) p (idx v)).val = 0 :=
        eq i lab zero R v
      rw [idx_val] at a
      rw [a])
  by_cases alt : ∃ i, p i ≠ (q i).rev
  · obtain ⟨i,ne⟩ := alt
    obtain ⟨lab,pair,zero,two⟩ := alphabet (diff i) ne
    let R := Equiv.swap i (0 : I)
    apply separated_alternate _ (norm i lab pair zero R) (eq i lab zero R)
    change (recode lab R (fun v => decide (p v ≠ p i)) q 0).val = 2
    simp [recode,R,twist,← two]
  push Not at alt
  obtain ⟨b,hb,hbr⟩ := show ∃ b : L, p 0 ≠ b ∧ p 0 ≠ b.rev from
    (show ∀ a : L, ∃ b, a ≠ b ∧ a ≠ b.rev by decide) (p 0)
  obtain ⟨lab,pair,zero,_⟩ := alphabet hb hbr
  let R := Equiv.refl I
  apply opposite_alternates _ (norm 0 lab pair zero R) (eq 0 lab zero R)
  intro l
  have one : lab 1 = (p 0).rev := by
    have a := pair 0
    rw [zero,show letter ((0 : L).val ^^^ 1) = 1 by decide] at a
    exact a
  change (recode lab R (fun v => decide (p v ≠ p 0)) q (idx l)).val = 1
  have e : q (idx l) = (p (idx l)).rev := by rw [alt (idx l),Fin.rev_rev]
  have rev := reflection_free (by decide : Even 8) (p 0)
  have b : lab.symm (p 0).rev = 1 := by rw [← one]; simp
  rcases same_pair h pin diff 0 (idx l) with u|u <;>
    simp [recode,R,twist,e,u,rev,b]

/-- The exceptional compatible table cannot occur in a 515-point cover. -/
theorem no_star (h : CubeCover C) (size : #C = 515)
    (A : I → Finset (I → L)) (sub : ∀ j, A j ⊆ C) (core : ∀ j, CoreAt (A j) j) :
    ¬ProjectionStar (fun j => C \ A j) := by
  intro star
  obtain ⟨p,q,diff,pin⟩ := star_pins h size A sub core star
  exact impossible h pin diff

/-- Every choice of one retained hit per axis line has a common lift. -/
theorem lift_surplus (h : CubeCover C) (size : #C = 515)
    (A : I → Finset (I → L)) (sub : ∀ j, A j ⊆ C) (core : ∀ j, CoreAt (A j) j) :
    ProjectionTriple (fun j => C \ A j) := by
  rcases cube_three_projections (by decide) (by decide) size A sub
    (fun j => (core j).1) (fun j => (core j).2) with triple|⟨_,star⟩
  · exact triple
  · exact (no_star h size A sub core star).elim

/-! ### Collisions outside the three lifted words -/

private def sign (x : L) := decide (x.val ≥ 4)

private def label (a t : L) : L :=
  let x := letter ((a.val + t.val/2)%4 + 4*(a.val/4))
  if t.val % 2 = 0 then x else x.rev

private lemma labels (a : L) :
    ∃ lab : L ≃ L, paired lab ∧ lab 0 = a ∧
      ∀ x : L, ∀ b : Bool, ((lab.symm (twist b x)).val % 2 = 0 ↔
        (sign x != sign a) = b) := by
  have inj : ∀ a x y : L, label a x = label a y → x = y := by decide +kernel
  have ok : ∀ a t : L, label a (letter (t.val ^^^ 1)) = (label a t).rev := by decide +kernel
  have z : ∀ a : L, label a 0 = a := by decide
  have side : ∀ a x y : L, ∀ b : Bool, label a y = twist b x →
      (y.val % 2 = 0 ↔ (sign x != sign a) = b) := by decide +kernel
  have mono : Injective (label a) := fun x y => inj a x y
  let lab := Equiv.ofBijective (label a) ⟨mono,Finite.surjective_of_injective mono⟩
  exact ⟨lab,ok a,z a,fun x b => side a x _ b (lab.apply_symm_apply _)⟩

private lemma order_mask (s w : I → Bool) (ne : s ≠ w) (eq : ∃ i, s i = w i) :
    ∃ (R : I ≃ I) (d : ℕ), 1 ≤ d ∧ d ≤ 3 ∧
      ∀ i, s i ≠ w i ↔ (R i).val < d := by
  let f (i : I) := decide (s i ≠ w i)
  have check : ∀ a b c e : Bool,
      (∃ i : I, ![a,b,c,e] i = true) → (∃ i : I, ![a,b,c,e] i = false) →
      ∃ x y z t : I, ∃ d : Fin 4, 1 ≤ d.val ∧
      (∀ i : I, ![a,b,c,e] i = decide ((![x,y,z,t] i).val < d.val)) ∧
      (∀ i j : I, ![x,y,z,t] i = ![x,y,z,t] j → i = j) := by
    decide +kernel
  have app := check (f 0) (f 1) (f 2) (f 3)
  have rep : ![f 0,f 1,f 2,f 3] = f := by funext i; fin_cases i <;> rfl
  rw [rep] at app
  obtain ⟨u,hu⟩ := Function.ne_iff.mp ne
  obtain ⟨v,hv⟩ := eq
  obtain ⟨x,y,z,t,d,pos,fit,inj⟩ := app ⟨u,by simp [f,hu]⟩ ⟨v,by simp [f,hv]⟩
  let g : I → I := ![x,y,z,t]
  have mono : Injective g := fun i j => inj i j
  let R := Equiv.ofBijective g ⟨mono,Finite.surjective_of_injective mono⟩
  refine ⟨R,d,pos,by omega,fun i => ?_⟩
  change _ ↔ (![x,y,z,t] i).val < d.val
  simpa only [f,decide_eq_true_eq] using (iff_of_eq (congrArg (· = true) (fit i)))

/-- Neither the sign of a marker nor its opposite is one of the
two chosen diagonals. In normalized coordinates its bits cannot be
constant on each of the two parts. -/
private def Outside (Q : Rows) (d : ℕ) :=
  ∀ r, r < 3 → ∀ a b : ℕ, (∀ i : I, (Q r i).val % 2 =
    (if i.val < d then a else b)) → False

private def RowAt (Q : Rows) (d : ℕ) (j : I) (r : ℕ) :=
  ∃ t : L, ∀ i : I, i ≠ j → Q r i = if i.val < d then t else 0

private lemma unmarked (h : CubeCover C) (P : Rows) :
    ∃ (s w : I → Bool) (a : L), s ≠ w ∧ (∃ i, s i = w i) ∧
      diagonal s a ∈ C ∧ diagonal w a ∈ C ∧
      ∀ r, r < 3 → ∀ c : Bool, (fun i => sign (P r i) != c) ≠ s ∧
        (fun i => sign (P r i) != c) ≠ w := by
  obtain ⟨f,hf,flip⟩ := diagonal_choice h (by decide) (by decide)
  let B := (range 3 ×ˢ (univ : Finset Bool)).image fun z => fun i => sign (P z.1 i) != z.2
  have small : #B ≤ 6 := card_image_le.trans (by simp)
  have col : ∃ s w, f s = f w ∧ s ≠ w ∧ s ∉ B ∧ w ∉ B := by
    by_contra! fail
    have le := count_signs B f (by
      intro s w eq ne
      by_cases a : s ∈ B
      · exact Or.inl a
      · exact Or.inr (fail s w eq ne a))
    omega
  obtain ⟨s,w,eq,ne,hs,hw⟩ := col
  refine ⟨s,w,f s,ne,common_bit (by decide) flip eq,hf s,eq.symm ▸ hf w,?_⟩
  intro r hr c
  have mem : (fun i => sign (P r i) != c) ∈ B :=
    mem_image.mpr ⟨(r,c),mem_product.mpr ⟨mem_range.mpr hr,mem_univ _⟩,rfl⟩
  exact ⟨fun e => hs (e ▸ mem),fun e => hw (e ▸ mem)⟩

private lemma outside {s w : I → Bool} {a : L} {d : ℕ} {lab : L ≃ L}
    (order : ∀ i, s i ≠ w i ↔ (R i).val < d)
    (bits : ∀ x : L, ∀ b : Bool, (lab.symm (twist b x)).val % 2 = 0 ↔ (sign x != sign a) = b)
    (out : ∀ r, r < 3 → ∀ c : Bool, (fun i => sign (P r i) != c) ≠ s ∧
      (fun i => sign (P r i) != c) ≠ w) :
    Outside (fun r => recode lab R s (P r)) d := by
  intro r hr x y bad
  let c := if y = 0 then sign a else !(sign a)
  have matchBit (i) :
      ((sign (P r i) != sign a) = s i) ↔ (if (R i).val < d then x else y) = 0 := by
    have e := bad (R i)
    simp only [recode,R.symm_apply_apply] at e
    rw [← bits,e]
  by_cases same : (x = 0 ↔ y = 0)
  · apply (out r hr c).1
    funext i
    have e : ((sign (P r i) != sign a) = s i) ↔ y = 0 := by
      rw [matchBit]
      split <;> simp [same]
    cases u : sign (P r i) <;> cases v : sign a <;> cases z : s i <;>
      simp [c,u,v,z] at e ⊢ <;> simp_all
  · apply (out r hr c).2
    funext i
    have e := matchBit i
    simp only [← order i] at e
    cases u : sign (P r i) <;> cases v : sign a <;> cases z : s i <;> cases k : w i <;>
      simp [c,u,v,z,k] at e ⊢ <;> grind

private lemma witnessed (pin : Table C false R P)
    {s w : I → Bool} {a : L} {d : ℕ} {lab : L ≃ L}
    (zero : lab 0 = a)
    (ne : s ≠ w) (h₁ : diagonal s a ∈ C) (h₂ : diagonal w a ∈ C)
    (order : ∀ i, s i ≠ w i ↔ (R i).val < d) :
    ∀ j : I, d ≤ j.val → ∃ r : Fin 3, RowAt (fun r => recode lab R s (P r)) d j r := by
  intro j hj
  obtain ⟨nn,start,stop⟩ := join_signs ne a
  have fixed : R.symm j ∉ univ.filter (fun i => s i ≠ w i) := by
    simp only [mem_filter,mem_univ,true_and,order,R.apply_symm_apply,not_lt,hj]
  obtain ⟨r,hr,t,f⟩ := pin _ _ _ nn _ fixed _ _
    (reflection_free (by decide) a).symm (start.symm ▸ h₁) (stop.symm ▸ h₂)
  refine ⟨⟨r,hr⟩,lab.symm t,?_⟩
  intro i ij
  change recode lab R s (P r) i = _
  have e := f (R.symm i) (R.symm.injective.ne ij)
  have base : lab.symm a = 0 := by rw [← zero,Equiv.symm_apply_apply]
  simp only [change,Bool.false_eq_true,ite_false,cubeLine,mem_filter,mem_univ,true_and,
    order,R.apply_symm_apply] at e
  cases b : s (R.symm i) <;> by_cases v : i.val < d <;>
    simp [recode,twist,e,b,v,diagonal,base]

private lemma row_odd {Q : Rows} {d r : ℕ} {j : I} (out : Outside Q d)
    (hj : d ≤ j.val) (hr : r < 3) (row : RowAt Q d j r) :
    (Q r j).val % 2 ≠ 0 := by
  intro even
  obtain ⟨t,ht⟩ := row
  apply out r hr (t.val % 2) 0
  intro i
  by_cases e : i = j
  · subst i
    simpa [Nat.not_lt.mpr hj] using even
  rw [ht i e]
  split <;> rfl

private lemma arrange {Q : Rows} {d : ℕ} (hd : d = 1 ∨ d = 2) (out : Outside Q d)
    (row : ∀ j : I, d ≤ j.val → ∃ r : Fin 3, RowAt Q d j r) :
    ∃ F : ℕ → ℕ, (∀ r, r < 3 → F r < 3) ∧ (∀ i, i < 3 → ∃ r, r < 3 ∧ F r = i) ∧
      ∀ j : I, d ≤ j.val → RowAt Q d j (F (j.val-d)) := by
  let J := univ.filter fun j : I => d ≤ j.val
  choose f hf using fun j : ↥J => row j (mem_filter.mp j.property).2
  have inj : Injective f := by
    intro i j e
    by_contra ne
    have diff : i.val ≠ j.val := fun h => ne (Subtype.ext h)
    have hi := (mem_filter.mp i.property).2
    have odd := row_odd out hi (f i).isLt (hf i)
    obtain ⟨t,ht⟩ := hf j
    rw [e,ht i diff,ite_eq_right (Nat.not_lt.mpr hi)] at odd
    exact odd rfl
  let A := univ.image f
  have size : #A = 4-d := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    change #(univ.filter fun j : Fin 4 => d ≤ j.val) = 4-d
    rcases hd with rfl|rfl <;> decide
  obtain ⟨extra,hx⟩ : ∃ x : Fin 3, d = 2 → x ∉ A := by
    by_cases two : d = 2
    · obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
        (show #A < #(univ : Finset (Fin 3)) by rw [card_fin,size,two]; decide)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (two h).elim⟩
  let pos (r : ℕ) (h : d+r < 4) : ↥J := ⟨⟨d+r,h⟩,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  let g (r : ℕ) := if h : d+r < 4 then f (pos r h) else extra
  have gi : Injective (fun r : Fin 3 => g r.val) := by
    intro x y e
    dsimp only [g] at e
    split at e <;> split at e
    · have ee := congrArg (fun i : ↥J => i.val.val) (inj e)
      simp only [pos] at ee
      exact Fin.ext (by omega)
    · exact (hx (by omega) (mem_image.mpr ⟨_,mem_univ _,e⟩)).elim
    · exact (hx (by omega) (mem_image.mpr ⟨_,mem_univ _,e.symm⟩)).elim
    · exact Fin.ext (by omega)
  refine ⟨fun r => (g r).val,fun r _ => (g r).isLt,?_,?_⟩
  · intro i hi
    obtain ⟨r,hr⟩ := Finite.surjective_of_injective gi ⟨i,hi⟩
    exact ⟨r,r.isLt,congrArg Fin.val hr⟩
  · intro j hj
    have lt : d+(j.val-d) < 4 := by have := j.isLt; omega
    have eq : (pos (j.val-d) lt).val = j := Fin.ext (Nat.add_sub_of_le hj)
    dsimp only [g]
    split
    · simpa only [eq] using hf (pos (j.val-d) lt)
    · contradiction

private lemma ordered_obstruction {d : ℕ} {lab : L ≃ L} {s w : I → Bool}
    {a : L} (pair : paired lab) (zero : lab 0 = a)
    (hd : d = 1 ∨ d = 2) (h₁ : diagonal s a ∈ C) (h₂ : diagonal w a ∈ C)
    (order : ∀ i, s i ≠ w i ↔ (R i).val < d)
    (h : CubeCover C) (pin : Table C false R P)
    (out : Outside (fun r => recode lab R s (P r)) d)
    (row : ∀ j : I, d ≤ j.val → RowAt (fun r => recode lab R s (P r)) d j (j.val-d)) :
    False := by
  let Q := fun r => recode lab R s (P r)
  let D := data C lab R s false Q
  have rulesD : RowRules false D :=
    row_rules h pin (by simp) pair s (by simp)
  suffices first : Aligned D d by
    rcases hd with rfl|rfl
    · exact one_change D rulesD first
    · exact two_changes D rulesD first
  constructor
  · have e : decode lab R s 0 = diagonal s a := by
      funext i
      have z : digit 0 (R i) = 0 := by simp [digit,letter]
      simp [decode,z,zero,twist,diagonal]
    change decode lab R s 0 ∈ C
    rwa [e]
  · have one : lab 1 = a.rev := by
      have k := pair 0
      rw [zero,show letter ((0 : L).val ^^^ 1) = 1 by decide] at k
      exact k
    have bits (i : I) : digit (if d = 1 then 1 else 9) i =
        if i.val < d then 1 else 0 := by rcases hd with rfl|rfl <;> fin_cases i <;> decide
    have e : decode lab R s (if d = 1 then 1 else 9) = diagonal w a := by
      funext i
      simp only [decode,bits,← order i]
      cases u : s i <;> cases v : w i <;> simp [diagonal,twist,v,one,zero]
    change decode lab R s (if d = 1 then 1 else 9) ∈ C
    rwa [e]
  · intro j k ok
    obtain ⟨hj,jb,hk,kb,diff⟩ := of_decide_eq_true ok
    obtain ⟨t,ht⟩ := row ⟨j,jb⟩ hj
    have e : Q (j-d) (idx k) = 0 := by
      rw [show idx k = (⟨k,kb⟩ : I) from idx_val ⟨k,kb⟩]
      exact (ht ⟨k,kb⟩ (fun e => diff (congrArg Fin.val e))).trans (ite_eq_right (Nat.not_lt.mpr hk))
    exact congrArg Fin.val e
  · intro j t ok tag
    obtain ⟨hj,jb,even⟩ := of_decide_eq_true ok
    let l : I := ⟨j,jb⟩
    have e : (Q (j-d) (idx j)).val = t := tag
    rw [show idx j = l from idx_val l] at e
    have small : j-d < 3 := by omega
    exact row_odd out (j := l) hj small (row l hj) ((congrArg (· % 2) e).trans even)
  · intro j t ok tag miss
    obtain ⟨rfl,hj,jb⟩ := of_decide_eq_true ok
    obtain ⟨u,hu⟩ := row ⟨j,jb⟩ hj
    have e : Q (j-2) 0 = Q (j-2) 1 := by
      change ∀ i : I, i ≠ ⟨j,jb⟩ → Q (j-2) i = if i.val < 2 then u else 0 at hu
      rw [hu 0 (by intro h; have : 0 = j := congrArg Fin.val h; omega),
        hu 1 (by intro h; have : 1 = j := congrArg Fin.val h; omega)]
      rfl
    exact miss ((congrArg Fin.val e.symm).trans tag)
  · intro m t b ok h2 h3 a0 a1 a2 a3 b0 b1 b2 b3
    obtain ⟨rfl,small,e⟩ := of_decide_eq_true ok
    have same (v : L) (h0 : v.val ≠ b) (h1 : v.val ≠ b+2)
        (h2 : v.val ≠ b+4) (h3 : v.val ≠ b+6) : v.val % 2 = 1-b := by
      have lt : v.val < 8 := v.isLt
      omega
    have e0 := same (Q 2 0) a0 a1 a2 a3
    have e1 := same (Q 2 1) b0 b1 b2 b3
    have e2 : (Q 2 2).val = m := h2
    have e3 : (Q 2 3).val = t := h3
    change Outside Q 2 at out
    apply out 2 (by decide) (1-b) (m%2)
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact congrArg (· % 2) e2
    · exact (congrArg (· % 2) e3).trans e.symm

private lemma triple_impossible (h : CubeCover C) (pin : ∀ R, Table C false R P) : False := by
  obtain ⟨s,w,a,ne,agree,h₁,h₂,un⟩ := unmarked h P
  obtain ⟨R,d,lo,hi,order⟩ := order_mask s w ne agree
  obtain ⟨lab,pair,zero,bits⟩ := labels a
  let Q := fun r => recode lab R s (P r)
  have out : Outside Q d := outside order bits un
  have row := witnessed (pin R) zero ne h₁ h₂ order
  have nd : d ≠ 3 := by
    rintro rfl
    obtain ⟨r,t,ht⟩ := row 3 (by decide)
    apply out r r.isLt (t.val % 2) ((Q r 3).val % 2)
    intro i
    fin_cases i
    · exact congrArg (fun x : L => x.val % 2) (ht 0 (by decide))
    · exact congrArg (fun x : L => x.val % 2) (ht 1 (by decide))
    · exact congrArg (fun x : L => x.val % 2) (ht 2 (by decide))
    · rfl
  have few : d = 1 ∨ d = 2 := by omega
  obtain ⟨F,bound,onto,fit⟩ := arrange few out row
  have tab : Table C false R (fun i => P (F i)) := by
    intro x S dir hs j fixed a b diff ha hb
    obtain ⟨r,hr,t,f⟩ := pin R x S dir hs j fixed a b diff ha hb
    obtain ⟨k,hk,eq⟩ := onto r hr
    refine ⟨⟨k,by omega⟩,hk,t,?_⟩
    intro i ij
    change P (F k) i = _
    rw [eq]
    exact f i ij
  exact ordered_obstruction pair zero few h₁ h₂ order h tab
    (fun r hr => out (F r) (bound r hr)) fit

/-- Four or more surplus points are necessary at side eight in dimension four. -/
theorem lower_bound (h : CubeCover C) : 516 ≤ #C := by
  have lower := cube_eight_lower h
  by_contra! small
  have size : #C = 515 := by omega
  choose A sub core using choose_core h (by decide)
  obtain ⟨p,q,z,rows⟩ := lift_surplus h size A sub core
  let P : Rows := fun n => if n = 0 then p else if n = 1 then q else z
  apply triple_impossible (P := P) h
  intro R x S s hs j fixed a b ne ha hb
  obtain ⟨y,hy,t,f⟩ := surplus_witness (cube_faces h) j (core j) x S s hs fixed ne ha hb
  obtain ⟨v,w,u,eq,pv,qw,zu⟩ := rows j
  simp only [eq,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨0,by simp,t,fun i ij => (pv i ij).symm.trans (f i ij)⟩
  · exact ⟨1,by simp,t,fun i ij => (qw i ij).symm.trans (f i ij)⟩
  · exact ⟨2,by simp,t,fun i ij => (zu i ij).symm.trans (f i ij)⟩

theorem moser_bounds : 3577 ≤ moser 4 8 ∧ moser 4 8 ≤ 3580 := by
  obtain ⟨C,hC,eq,_⟩ := moser_cover 4 (show 0 < 8 by decide)
  have := lower_bound hC
  exact ⟨moser_eight.2.1,by omega⟩

/-- The four-point obstruction now applies from m = 3 onwards. -/
theorem first_increment {m : ℕ} (hm : 3 ≤ m) :
    let J := 2^m * moser m (2^m) - moser (m+1) (2^m)
    max 4 ((2^m+5)/6) ≤ J ∧ J ≤ 2^m-1 := by
  rcases hm.eq_or_lt with e|lt
  · subst m
    have base := moser_eight.1
    have bounds := moser_bounds
    dsimp only
    rw [show (2:ℕ)^3 = 8 by decide,show 3+1 = 4 by decide]
    omega
  · exact moser_first_refined lt

/-- Bounds on the number of singleton colours for a mixed avoiding colouring. -/
theorem mixed_bounds : (∀ b, MixedCube 4 8 b → 516 ≤ b) ∧ MixedCube 4 8 519 := by
  constructor
  · intro b colouring
    obtain ⟨C,h,small⟩ := mixed_cube_iff.mp colouring
    exact (lower_bound h).trans small
  · obtain ⟨C,h,eq,_⟩ := moser_cover 4 (show 0 < 8 by decide)
    have := moser_bounds.1
    change moser 4 8 + #C = 4096 at eq
    exact mixed_cube_iff.mpr ⟨C,h,by omega⟩

end MixedVanDerWaerden.Eight
end
