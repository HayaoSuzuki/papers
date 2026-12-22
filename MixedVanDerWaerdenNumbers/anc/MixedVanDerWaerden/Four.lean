module
public import MixedVanDerWaerden.Lines
import Mathlib.Tactic.FinCases

/-! The first jump at side four. Each bit of a natural number stands for one
cell. Only the Boolean tests are evaluated on the concrete masks. -/

@[expose] public section
namespace MixedVanDerWaerden
open Finset

private abbrev Cell := Fin 3 → Fin 4
private abbrev Letter := Fin 4

private def meets (R : Finset Cell) (f : Cell → ℕ) (L : List ℕ) : Prop :=
  ∀ e ∈ L, ∃ x ∈ R, e.testBit (f x) = true

private lemma overlap {a b i : ℕ} (ha : a.testBit i = true) (hb : b.testBit i = true) :
    a &&& b ≠ 0 := by
  intro h
  have := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and,ha,hb] at this

private def pack : List ℕ → ℕ → ℕ
  | [], _ => 0
  | e::L, b => if e &&& b = 0 then pack L (e ||| b) + 1 else pack L b

private def prune (L : List ℕ) (b : ℕ) := L.filter fun e => e &&& b == 0

private lemma drop_hit {R : Finset Cell} {f : Cell → ℕ} {L : List ℕ}
    (h : meets R f L) {x : Cell} {a : ℕ} (ha : a.testBit (f x) = true) :
    meets (R.erase x) f (prune L a) := by
  intro e he
  obtain ⟨he,dis⟩ := List.mem_filter.mp he
  obtain ⟨y,hy,ey⟩ := h e he
  refine ⟨y,mem_erase.mpr ⟨?_,hy⟩,ey⟩
  rintro rfl
  exact overlap ey ha (eq_of_beq dis)

private lemma pack_le {R : Finset Cell} {f : Cell → ℕ} {L : List ℕ}
    (h : meets R f L) (b : ℕ) :
    pack L b ≤ #(R.filter fun x => b.testBit (f x) = false) := by
  induction L generalizing b with
  | nil => simp [pack]
  | cons e L ih =>
    have tail : meets R f L := fun a ha => h _ (List.mem_cons_of_mem _ ha)
    rw [pack]
    split
    next dis =>
      obtain ⟨x,hx,ex⟩ := h e (by simp)
      apply Nat.succ_le_of_lt
      refine (ih tail _).trans_lt (card_lt_card ⟨?_,?_⟩)
      · intro y hy
        simp only [mem_filter,Nat.testBit_or,Bool.or_eq_false_iff] at hy ⊢
        exact ⟨hy.1,hy.2.2⟩
      · intro sub
        have bx : b.testBit (f x) = false := by
          cases he : b.testBit (f x)
          · rfl
          · exact (overlap ex he dis).elim
        have := (mem_filter.mp (sub (mem_filter.mpr ⟨hx,bx⟩))).2
        simp [Nat.testBit_or,ex] at this
    next => exact ih tail _

/-- If a packing falls short, branch on the half of the first edge
containing a hit. Dropping all edges meeting that half is safe. -/
private def cert (cut : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, L => if n < pack L 0 then true else
    match L with
    | [] => false
    | e::_ => cert cut n (prune L (e &&& cut)) &&
      cert cut n (prune L (e ^^^ (e &&& cut)))

private lemma cert_le {R : Finset Cell} {f : Cell → ℕ} {L : List ℕ} {cut n : ℕ}
    (h : meets R f L) (c : cert cut n L = true) : n ≤ #R := by
  induction n generalizing R L with
  | zero => omega
  | succ n ih =>
    rw [cert.eq_def] at c
    dsimp only at c
    split at c
    next lt => exact lt.trans_le ((pack_le h 0).trans (card_filter_le _ _))
    next =>
      cases L with
      | nil => contradiction
      | cons e L =>
        obtain ⟨x,hx,ex⟩ := h e (by simp)
        have step (b) (hb : Nat.testBit b (f x) = true)
            (ok : cert cut n (prune (e::L) b) = true) : n+1 ≤ #R := by
          have := ih (drop_hit h hb) ok
          rw [card_erase_of_mem hx] at this
          have := card_pos.mpr ⟨x,hx⟩
          omega
        have := Bool.and_eq_true_iff.mp c
        cases hb : cut.testBit (f x)
        · exact step _ (by simp [Nat.testBit_xor,Nat.testBit_and,ex,hb]) this.2
        · exact step _ (by simp [Nat.testBit_and,ex,hb]) this.1


private def cellIndex (x : Cell) := 16 * (x 0).val + 4 * (x 1).val + (x 2).val

private def fourBits (v : Letter → Cell) : ℕ :=
  2 ^ cellIndex (v 0) ||| 2 ^ cellIndex (v 1) |||
  2 ^ cellIndex (v 2) ||| 2 ^ cellIndex (v 3)

private lemma bit_on (v : Letter → Cell) (t : Letter) :
    (fourBits v).testBit (cellIndex (v t)) = true := by
  fin_cases t <;> simp [fourBits,Nat.testBit_or,Nat.testBit_two_pow]

private inductive Move
  | up | down | fixed (a : Letter)
  deriving DecidableEq

open Move
private def Move.eval : Move → Letter → Letter
  | up, t => t
  | down, t => t.rev
  | fixed a, _ => a

private def path (a b c : Move) (t : Letter) : Cell := ![a.eval t, b.eval t, c.eval t]

private lemma hits_path {C : Finset Cell} (h : CubeCover C)
    (a b c : Move) (moving : a = up ∨ b = up ∨ c = up) : ∃ t, path a b c t ∈ C := by
  let w : Fin 3 → Move := ![a,b,c]
  let S := univ.filter fun i => w i = up ∨ w i = down
  have ne : S.Nonempty := by
    rcases moving with ha | hb | hc
    · exact ⟨0,mem_filter.mpr ⟨mem_univ _, Or.inl ha⟩⟩
    · exact ⟨1,mem_filter.mpr ⟨mem_univ _, Or.inl hb⟩⟩
    · exact ⟨2,mem_filter.mpr ⟨mem_univ _, Or.inl hc⟩⟩
  obtain ⟨t,ht⟩ := h (fun i => (w i).eval 0) S (fun i => decide (w i = down)) ne
  have e : cubeLine (fun i => (w i).eval 0) S (fun i => decide (w i = down)) t =
      path a b c t := by
    have e' : path a b c t = fun i => (w i).eval t := by funext i; fin_cases i <;> rfl
    rw [e']
    funext i
    cases h' : w i <;> simp [cubeLine,S,h',Move.eval]
  exact ⟨t,e ▸ ht⟩

private def letters : List Letter := [0,1,2,3]
private def moves := [up,down] ++ letters.map fixed
private def planar := (moves.map fun b => (up,b)) ++ letters.map fun a => (fixed a,up)
private def plane (i : Letter) := planar.map fun p => fourBits (path (fixed i) p.1 p.2)
private def edges := (moves.flatMap fun b => moves.map fun c => fourBits (path up b c)) ++
  letters.flatMap plane

private def layer (C : Finset Cell) (i : Letter) := C.filter (fun x => x 0 = i)

private lemma plane_meets {C : Finset Cell} (h : CubeCover C) (i : Letter) :
    meets (layer C i) cellIndex (plane i) := by
  intro e he
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp he
  have move : a = up ∨ b = up := by
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨_,_,e⟩ := List.mem_map.mp h
      exact Or.inl (congrArg Prod.fst e).symm
    · obtain ⟨_,_,e⟩ := List.mem_map.mp h
      exact Or.inr (congrArg Prod.snd e).symm
  obtain ⟨t,ht⟩ := hits_path h (fixed i) a b (Or.inr move)
  exact ⟨_,mem_filter.mpr ⟨ht,rfl⟩,bit_on _ t⟩

private lemma all_meet {C : Finset Cell} (h : CubeCover C) : meets C cellIndex edges := by
  intro e he
  rcases List.mem_append.mp he with h' | h'
  · obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h'
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨t,ht⟩ := hits_path h up b c (Or.inl rfl)
    exact ⟨_,ht,bit_on _ t⟩
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h'
    obtain ⟨x,hx,hit⟩ := plane_meets h i _ hi
    exact ⟨_,(mem_filter.mp hx).1,hit⟩


private def rows4 (i : Letter) (w : Letter → Letter) : Letter → Cell :=
  fun j => ![i,j,w j]

private def candidates (i : Letter) : List ℕ :=
  let rowMasks := letters.flatMap fun a => letters.flatMap fun b =>
    letters.flatMap fun c => letters.map fun d => fourBits (rows4 i ![a,b,c,d])
  rowMasks.filter (fun r => (plane i).all fun e => e &&& r != 0)

private lemma layer_points {C : Finset Cell} (h : CubeCover C) (i : Letter) :
    4 ≤ #(layer C i) ∧ (#(layer C i) = 4 →
      ∃ r ∈ candidates i, ∀ x ∈ layer C i, Nat.testBit r (cellIndex x) = true) := by
  choose w hw using fun j => hits_path h (fixed i) (fixed j) up (Or.inr (Or.inr rfl))
  have sub : univ.image (rows4 i w) ⊆ layer C i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨hw j,rfl⟩
  have inj : Function.Injective (rows4 i w) := fun _ _ e => congrFun e 1
  have size : #(univ.image (rows4 i w)) = 4 := by rw [card_image_of_injective _ inj,card_fin]
  refine ⟨size ▸ card_le_card sub,fun eq => ?_⟩
  have same := eq_of_subset_of_card_le sub (eq.trans size.symm).le
  let r := fourBits (rows4 i w)
  have inc (x) (hx : x ∈ layer C i) : r.testBit (cellIndex x) = true := by
    rw [← same] at hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact bit_on _ _
  refine ⟨r,List.mem_filter.mpr ⟨?_,List.all_eq_true.mpr ?_⟩,inc⟩
  · have mem : ∀ a : Letter, a ∈ letters := by decide
    refine List.mem_flatMap.mpr ⟨w 0,mem _,List.mem_flatMap.mpr ⟨w 1,mem _,
      List.mem_flatMap.mpr ⟨w 2,mem _,List.mem_map.mpr ⟨w 3,mem _,?_⟩⟩⟩⟩
    have e : ![w 0,w 1,w 2,w 3] = w := by funext x; fin_cases x <;> rfl
    rw [e]
  · intro e he
    obtain ⟨x,hx,hit⟩ := plane_meets h i e he
    exact bne_iff_ne.mpr (overlap hit (inc x hx))

private def slab (i : Letter) : ℕ := 65535 <<< (16*i.val)
private def rest (i j : Letter) (r s : ℕ) : List ℕ :=
  (prune edges (r ||| s)).map fun e => e ^^^ (e &&& (slab i ||| slab j))

private def cutMask (i j : Letter) :=
  slab (if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2)

private def twoPlanes (i j : Letter) : Bool :=
  (candidates i).all fun r => (candidates j).all fun s =>
    cert (cutMask i j) 11 (rest i j r s)


private lemma slab_index (i : Letter) (x : Cell) :
    (slab i).testBit (cellIndex x) = decide (x 0 = i) := by
  have h : ∀ a b c i : Letter, (slab i).testBit (16*a.val + 4*b.val + c.val) =
      decide (a = i) := by decide +kernel
  exact h _ _ _ _

private lemma residual {C : Finset Cell} (h : CubeCover C) (i j : Letter) (ne : i ≠ j)
    (ok : twoPlanes i j = true) (si : #(layer C i) = 4) (sj : #(layer C j) = 4) :
    19 ≤ #C := by
  obtain ⟨r,hr,ir⟩ := (layer_points h i).2 si
  obtain ⟨s,hs,js⟩ := (layer_points h j).2 sj
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok r hr) s hs
  let R := C \ (layer C i ∪ layer C j)
  have hit : meets R cellIndex (rest i j r s) := by
    intro m hm
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    obtain ⟨he,hdis⟩ := List.mem_filter.mp he
    obtain ⟨x,hx,ex⟩ := all_meet h e he
    have out : (r ||| s).testBit (cellIndex x) ≠ true :=
      fun h' => overlap ex h' (eq_of_beq hdis)
    rw [Nat.testBit_or,Ne,Bool.or_eq_true] at out
    have ni : x 0 ≠ i := fun eq => out (Or.inl (ir x (mem_filter.mpr ⟨hx,eq⟩)))
    have nj : x 0 ≠ j := fun eq => out (Or.inr (js x (mem_filter.mpr ⟨hx,eq⟩)))
    exact ⟨x,by simp [R,layer,hx,ni,nj],
      by simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,ex,slab_index,ni,nj]⟩
  have lower := cert_le hit test
  have dis : Disjoint (layer C i) (layer C j) := by
    refine disjoint_left.mpr (fun x hi hj => ne ?_)
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have sub : layer C i ∪ layer C j ⊆ C := union_subset (filter_subset _ _) (filter_subset _ _)
  unfold R at lower
  rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,si,sj] at lower
  omega

private lemma planes01 : twoPlanes 0 1 = true := by decide +kernel
private lemma planes02 : twoPlanes 0 2 = true := by decide +kernel
private lemma planes03 : twoPlanes 0 3 = true := by decide +kernel
private lemma planes12 : twoPlanes 1 2 = true := by decide +kernel
private lemma planes13 : twoPlanes 1 3 = true := by decide +kernel
private lemma planes23 : twoPlanes 2 3 = true := by decide +kernel

theorem cube_four_lower {C : Finset (Fin 3 → Fin 4)} (h : CubeCover C) : 19 ≤ #C := by
  have tot : #C = ∑ i, #(layer C i) :=
    card_eq_sum_card_fiberwise (f := fun x : Cell => x 0) (fun _ _ => mem_univ _)
  rw [Fin.sum_univ_four] at tot
  have l0 := (layer_points h 0).1
  have l1 := (layer_points h 1).1
  have l2 := (layer_points h 2).1
  have l3 := (layer_points h 3).1
  have h01 := residual h 0 1 (by decide) planes01
  have h02 := residual h 0 2 (by decide) planes02
  have h03 := residual h 0 3 (by decide) planes03
  have h12 := residual h 1 2 (by decide) planes12
  have h13 := residual h 1 3 (by decide) planes13
  have h23 := residual h 2 3 (by decide) planes23
  omega

theorem moser_four : moser 3 4 = 45 := by
  obtain ⟨C,hC,eq,minimal⟩ := moser_cover 3 (show 0 < 4 by decide)
  have lower := cube_four_lower hC
  obtain ⟨B,hB,upper⟩ := first_jump_upper (show 0 < 2 by decide)
  have := minimal B hB
  change #B ≤ 19 at upper
  change moser 3 4 + #C = 64 at eq
  omega

end MixedVanDerWaerden
