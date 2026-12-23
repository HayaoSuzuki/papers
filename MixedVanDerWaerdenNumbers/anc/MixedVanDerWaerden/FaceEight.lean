module
public import MixedVanDerWaerden.FacePairs
public import MixedVanDerWaerden.FaceObstruction
import Mathlib.Tactic.FinCases

/-! Geometric interpretation of the two finite obstructions at side eight.
Letters 2a and 2a+1 in the traces encode a reflection pair. -/

@[expose] public section
namespace MixedVanDerWaerden.Eight
open Finset Function

private abbrev I := Fin 4
private abbrev L := Fin 8

private def letter (n : ℕ) : L := ⟨n%8, Nat.mod_lt _ (by decide)⟩

private def digit (n : ℕ) (i : I) : L := letter (n / 8^i.val)

private lemma digits {a b c d : ℕ} (ha : a < 8) (hb : b < 8) (hc : c < 8) (_hd : d < 8) :
    digit (pack a b c d) = ![letter a,letter b,letter c,letter d] := by
  funext i
  apply Fin.ext
  fin_cases i <;> simp [digit,letter,pack] <;> omega

private def twist (b : Bool) (x : L) := if b then x.rev else x

private lemma twist_inj (b : Bool) : Injective (twist b) := by
  intro x y eq
  cases b <;> simpa [twist] using eq

private def paired (e : L ≃ L) := ∀ t : L, e (letter (t.val ^^^ 1)) = (e t).rev

private def decode (e : L ≃ L) (r : I ≃ I) (s : I → Bool) (n : ℕ) (i : I) :=
  twist (s i) (e (digit n (r i)))

private lemma line_digits (a b c d : ℕ) (t : L) (i : I) :
    digit (line a b c d t) i = letter (slot (![a,b,c,d] i) t) := by
  have bound (w : ℕ) : slot w t < 8 := by
    have bit : t.val ^^^ 1 < 8 := by fin_cases t <;> decide
    unfold slot
    split_ifs <;> omega
  unfold line
  rw [digits (bound a) (bound b) (bound c) (bound d)]
  fin_cases i <;> rfl

variable {A : Finset (Fin 4 → Fin 8)}

private lemma face_rule {lab : L ≃ L} (cover : FaceCover A) (size : #A = 512) (pair : paired lab)
    (r : I ≃ I) (s : I → Bool) (a b c d : ℕ) (h : valid a b c d = true) :
    OneHit (fun n => decode lab r s n ∈ A) (line a b c d) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,fixed⟩,moving⟩ := h
  let w (i : I) := ![a,b,c,d] (r i)
  let S := univ.filter fun i => 8 ≤ w i
  let x (i : I) := twist (s i) (lab (letter (w i)))
  let dir (i : I) := if w i = 8 then s i else !(s i)
  have hs : S.Nonempty := by
    rcases moving with ha|hb|hc|hd
    · exact ⟨r.symm 0,by simp [S,w,ha]⟩
    · exact ⟨r.symm 1,by simp [S,w,hb]⟩
    · exact ⟨r.symm 2,by simp [S,w,hc]⟩
    · exact ⟨r.symm 3,by simp [S,w,hd]⟩
  have proper : ∃ j, j ∉ S := by
    rcases fixed with ha|hb|hc|hd
    · exact ⟨r.symm 0,by simp [S,w,ha]⟩
    · exact ⟨r.symm 1,by simp [S,w,hb]⟩
    · exact ⟨r.symm 2,by simp [S,w,hc]⟩
    · exact ⟨r.symm 3,by simp [S,w,hd]⟩
  have eq (t : L) : decode lab r s (line a b c d t) = cubeLine x S dir (lab t) := by
    funext i
    unfold decode
    rw [line_digits]
    change twist (s i) (lab (letter (slot (w i) t))) = _
    by_cases v : w i < 8
    · simp [slot,v,cubeLine,x,S,Nat.not_le.mpr v]
    have ht : letter t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    by_cases m : w i = 8
    · simp [slot,m,cubeLine,S,dir,ht,twist]
    · have vv := le_of_not_gt v
      cases z : s i <;> simp [slot,v,m,cubeLine,S,dir,vv,pair t,twist,z]
  constructor
  · obtain ⟨t,ht⟩ := cover x S dir hs proper
    refine ⟨lab.symm t,?_⟩
    change decode lab r s (line a b c d (lab.symm t)) ∈ A
    rwa [eq,lab.apply_symm_apply]
  · intro i j hi hj
    change decode lab r s (line a b c d i) ∈ A at hi
    change decode lab r s (line a b c d j) ∈ A at hj
    rw [eq] at hi hj
    obtain ⟨l,hl⟩ := proper
    exact lab.injective (tight_face (by decide) (by decide) cover size _ _ _ hs l hl hi hj)

private lemma corner_digits (j : I) {u a : ℕ} (hu : u < 8) (ha : a < 4) :
    (∀ t : L, digit (corner j u a t) j = letter u) ∧
    (∀ (t : L) (i : I), i ≠ j → digit (corner j u a t) i = letter (2*a) ∨
      digit (corner j u a t) i = letter (2*a+1)) ∧
    Injective (fun t : L => digit (corner j u a t)) := by
  have b (z : ℕ) : 2*a + z%2 < 8 := by omega
  have two (z : ℕ) : letter (2*a + z%2) = letter (2*a) ∨
      letter (2*a + z%2) = letter (2*a+1) := by
    rcases show z%2 = 0 ∨ z%2 = 1 by omega with h|h <;> simp [h]
  have unique (x y : L)
      (e₁ : letter (2*a+x.val/4%2) = letter (2*a+y.val/4%2))
      (e₂ : letter (2*a+x.val/2%2) = letter (2*a+y.val/2%2))
      (e₃ : letter (2*a+x.val%2) = letter (2*a+y.val%2)) : x = y := by
    simp only [letter,Fin.mk.injEq,Nat.mod_eq_of_lt (b _)] at e₁ e₂ e₃
    have bits : ∀ x y : Fin 8, x.val/4%2 = y.val/4%2 → x.val/2%2 = y.val/2%2 →
        x.val%2 = y.val%2 → x = y := by decide
    exact bits x y (by omega) (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · intro t
    fin_cases j <;> simp [corner,digits,hu,b]
  · intro t i h
    fin_cases j <;> fin_cases i <;> simp [corner,digits,hu,b] at h ⊢ <;> apply two
  · intro x y eq
    fin_cases j <;> simp [corner,digits,hu,b] at eq <;> exact unique x y eq.1 eq.2.1 eq.2.2


private lemma pair_rule {lab : L ≃ L} (cover : FaceCover A) (size : #A = 512)
    (pair : paired lab) (r : I ≃ I) (s : I → Bool) (j u a : ℕ)
    (bound : decide (j < 4 ∧ u < 8 ∧ a < 4) = true) :
    OneHit (fun n => decode lab r s n ∈ A) (corner j u a) := by
  obtain ⟨hj,hu,ha⟩ := of_decide_eq_true bound
  let J : I := ⟨j,hj⟩
  let i := r.symm J
  let w (t : L) := decode lab r s (corner j u a t)
  let b := lab (letter (2*a))
  obtain ⟨atJ,rest,inj⟩ := corner_digits J hu ha
  have same (t : L) : w t i = twist (s i) (lab (letter u)) := by
    unfold w decode
    have e : r i = J := r.apply_symm_apply _
    rw [e,atJ]
  have rev : lab (letter (2*a+1)) = b.rev := by
    have bit : (letter (2*a)).val ^^^ 1 = 2*a+1 := by
      have ea : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases ea with rfl|rfl|rfl|rfl <;> decide
    simpa only [bit] using pair (letter (2*a))
  have off (t : L) (l : I) (hl : l ≠ i) : w t l = b ∨ w t l = b.rev := by
    have ne : r l ≠ J := fun e => hl (r.injective (e.trans (r.apply_symm_apply _).symm))
    have e : digit (corner j u a t) (r l) = letter (2*a) ∨
        digit (corner j u a t) (r l) = letter (2*a+1) := rest t (r l) ne
    rcases e with e|e
    · cases q : s l <;> simp [w,decode,twist,q,e,b]
    · cases q : s l <;> simp [w,decode,twist,q,e,rev]
  have wi : Injective w := by
    intro t v eq
    apply inj
    funext l
    have e := congrFun eq (r.symm l)
    unfold w decode at e
    rw [r.apply_symm_apply] at e
    exact lab.injective (twist_inj _ e)
  -- The eight sign choices have distinct hits on the i-lines.
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i} : Finset I) < #(univ : Finset I) by simp [I])
  choose v hv using fun t => cover (w t) {i} (fun _ => false) (singleton_nonempty i) ⟨l,hl⟩
  have hit (t) : update (w t) i (v t) ∈ A := by simpa only [axis_line] using hv t
  have aligned (t) (l) (ne : l ≠ i) :
      update (w t) i (v t) l = b ∨ update (w t) i (v t) l = b.rev := by
    simpa only [update_of_ne ne] using off t l ne
  have mv : Injective v := by
    intro t t' eq
    have e := face_pair_rigid (by decide) (by decide) cover size (j := i)
      (hit t) (hit t') (by simp [eq]) b (aligned t) (aligned t')
    apply wi
    funext l
    by_cases ne : l = i
    · rw [ne,same,same]
    · simpa [ne] using congrFun e l
  constructor
  · obtain ⟨t,ht⟩ := Finite.surjective_of_injective mv (twist (s i) (lab (letter u)))
    have e : v t = w t i := ht.trans (same t).symm
    exact ⟨t,by simpa only [e,update_eq_self] using hit t⟩
  · intro t t' a₀ a₁
    exact wi (face_pair_rigid (by decide) (by decide) cover size (j := i)
      a₀ a₁ ((same t).trans (same t').symm) b (off t) (off t'))

private lemma model {lab : L ≃ L} (cover : FaceCover A) (size : #A = 512)
    (pair : paired lab) (r : I ≃ I) (s : I → Bool) :
    Rules (fun n => decode lab r s n ∈ A) :=
  ⟨face_rule cover size pair r s,pair_rule cover size pair r s⟩


private lemma alphabet {a b : L} (ne : a ≠ b) (diff : a ≠ b.rev) :
    ∃ lab : L ≃ L, paired lab ∧ lab 0 = a ∧ lab 2 = b := by
  have complete : ∀ x y : Fin 8, x ≠ y → x ≠ y.rev → ∃ z w : Fin 8, ∀ v : Fin 8,
      v = x ∨ v = x.rev ∨ v = y ∨ v = y.rev ∨ v = z ∨ v = z.rev ∨ v = w ∨ v = w.rev := by
    decide +kernel
  obtain ⟨c,d,all⟩ := complete a b ne diff
  let f : L → L := ![a,a.rev,b,b.rev,c,c.rev,d,d.rev]
  have onto : Surjective f := by
    intro v
    rcases all v with h|h|h|h|h|h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
    · exact ⟨4,h.symm⟩
    · exact ⟨5,h.symm⟩
    · exact ⟨6,h.symm⟩
    · exact ⟨7,h.symm⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,rfl⟩)
  refine ⟨e,?_,rfl,rfl⟩
  intro t
  change f (letter (t.val ^^^ 1)) = (f t).rev
  fin_cases t <;> first | rfl | exact (Fin.rev_rev _).symm

private def mask (two : Bool) (i : I) : Bool :=
  decide (i = 0) || (two && decide (i = 1))

/-- Reorder a nonconstant binary word of length four and, if necessary,
complement it to put its ones in just the first one or two positions. -/
private lemma reorder (q : I → Bool) (at0 : q 0 = false) (someBit : ∃ i, q i = true) :
    ∃ (r : I ≃ I) (two invert : Bool), ∀ i, q i = (mask two (r i) != invert) := by
  have check : ∀ b c d : Bool, (b = true ∨ c = true ∨ d = true) →
      ∃ x y z w : Fin 4, ∃ t f : Bool,
      (∀ i : Fin 4, ![false,b,c,d] i = (mask t (![x,y,z,w] i) != f)) ∧
      (∀ i j : Fin 4, ![x,y,z,w] i = ![x,y,z,w] j → i = j) := by
    decide +kernel
  have nonzero : q 1 = true ∨ q 2 = true ∨ q 3 = true := by
    obtain ⟨i,h⟩ := someBit
    fin_cases i <;> simp_all
  obtain ⟨x,y,z,w,t,f,vals,inj⟩ := check (q 1) (q 2) (q 3) nonzero
  let g : I → I := ![x,y,z,w]
  have mono : Injective g := fun i j => inj i j
  let r := Equiv.ofBijective g ⟨mono,Finite.surjective_of_injective mono⟩
  have rep : ![false,q 1,q 2,q 3] = q := by funext i; fin_cases i <;> simp [at0]
  rw [rep] at vals
  exact ⟨r,t,f,vals⟩

private lemma normal_digits (two : Bool) (i : I) :
    digit (if two then 1179 else 1171) i = if mask two i then 3 else 2 := by
  cases two <;> fin_cases i <;> decide

private lemma diagonal_inj (cover : FaceCover A) (size : #A = 512)
    {s w : I → Bool} {a b : L} (same : s 0 = w 0)
    (hs : diagonal s a ∈ A) (hw : diagonal w b ∈ A) : s = w := by
  by_contra ne
  have separate : a ≠ b ∧ a ≠ b.rev := by
    by_cases ab : a = b
    · subst b
      obtain ⟨nonempty,start,stop⟩ := join_signs ne a
      exact (reflection_free (by decide : Even 8) a
        (tight_face (by decide) (by decide) cover size _ _ _ nonempty 0 (by simp [same])
          (stop.symm ▸ hw) (start.symm ▸ hs))).elim
    refine ⟨ab,?_⟩
    intro eq
    let v := flipSigns w
    have hv : diagonal v a ∈ A := by
      have e : diagonal v a = diagonal w b := by
        funext i
        cases h : w i <;> simp [diagonal,v,flipSigns,h,eq]
      rwa [e]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have com : s i = v i := by
      cases l : s i <;> cases m : w i <;> simp_all [v,flipSigns]
    have diff : s ≠ v := fun e => by
      have u := congrFun e 0
      simp [v,flipSigns,same] at u
    obtain ⟨nonempty,start,stop⟩ := join_signs diff a
    exact reflection_free (by decide : Even 8) a
      (tight_face (by decide) (by decide) cover size _ _ _ nonempty i (by simp [com])
        (stop.symm ▸ hv) (start.symm ▸ hs))
  let q (i : I) := s i != w i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨r,two,inv,vals⟩ := reorder q (by simp [q,same]) ⟨i,by simp [q,hi]⟩
  let b' := twist inv b
  have db : a ≠ b' ∧ a ≠ b'.rev := by
    cases h : inv <;> simp [b',twist,h,separate.1,separate.2]
  obtain ⟨lab,pair,zero,twoLab⟩ := alphabet db.1 db.2
  have first : decode lab r s 0 = diagonal s a := by
    funext l
    have digit0 : digit 0 (r l) = 0 := by simp [digit,letter]
    simp [decode,digit0,zero,twist,diagonal]
  have second : decode lab r s (if two then 1179 else 1171) = diagonal w b := by
    funext l
    unfold decode
    rw [normal_digits]
    have rel := vals l
    have three : lab 3 = b'.rev := (pair 2).trans (congrArg Fin.rev twoLab)
    cases mm : mask two (r l) <;> cases v : inv <;> cases ss : s l <;> cases ww : w l <;>
      simp [q,mm,v,ss,ww] at rel <;> simp [twoLab,three,twist,b',v,ww,diagonal]
  have p := model cover size pair r s
  cases two
  · exact obstructionOne _ p (first.symm ▸ hs) (second.symm ▸ hw)
  · exact obstructionTwo _ p (first.symm ▸ hs) (second.symm ▸ hw)


/-- All 512-point covers of the faces contain one entire main diagonal
and meet no other main diagonal. -/
theorem unique_diagonal (cover : FaceCover A) (size : #A = 512) :
    ∃ s : Fin 4 → Bool, (∀ t, diagonal s t ∈ A) ∧
      ∀ w t, diagonal w t ∈ A → w = s ∨ w = flipSigns s := by
  have hit := face_pair_hit (by decide : Even 8) (by decide : 2 ≤ 4) (by decide)
    cover size 0
  obtain ⟨s,zero,hs⟩ := hit 0
  refine ⟨s,?_,?_⟩
  · intro t
    obtain ⟨w,hw,mem⟩ := hit t
    rwa [diagonal_inj cover size (zero.trans hw.symm) hs mem]
  · intro w t mem
    by_cases same : w 0 = s 0
    · exact Or.inl (diagonal_inj cover size same mem hs)
    have e : diagonal (flipSigns s) (Fin.rev (0 : Fin 8)) = diagonal s 0 := by
      funext i
      cases h : s i <;> simp [diagonal,flipSigns,h]
    have eq : w 0 = flipSigns s 0 := by
      cases h : w 0 <;> simp_all [flipSigns]
    exact Or.inr (diagonal_inj cover size eq mem (e.symm ▸ hs))

end MixedVanDerWaerden.Eight
