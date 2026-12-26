module

public import ChapterTwo.PentagonProfiles
import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace MasterThesis.PentagonPair

open PentagonGrid PentagonPalette PentagonProfiles

variable {V : Type*} (G : SimpleGraph V) (P Q : Index → V)

def support (c : Cell) : Prop := ∃ x, Profile G P x c.1 ∧ Profile G Q x c.2

variable {G P Q}

theorem private_ends : ∀ i k, Near i k →
    ∃ u v, Near i u ∧ Near k v ∧ ¬Near i v ∧ ¬Near k u ∧ ¬Near u v := by decide

theorem missed_pair : ∀ j, ∃ a b, Near a b ∧ ¬ Near j a ∧ ¬ Near j b := by decide

/-- Two cells cannot lie next to one another in the same row or column. -/
theorem line (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q)
    {x y i k j} (xi : Profile G P x i) (yk : Profile G P y k)
    (xj : Profile G Q x j) (yj : Profile G Q y j) (ik : Near i k) : False := by
  obtain ⟨u,v,iu,kv,iv,ku,uv⟩ := private_ends i k ik
  obtain ⟨a,b,e,ha,hb⟩ := missed_pair j
  exact no ((xi u).mpr iu) ((yk v).mpr kv) ((q a b).mpr e)
    ⟨fun h => (show ∀ j, ¬ Near j j by decide) j (xj.force tf yj h),
      fun h => iv ((xi v).mp h),fun h => ku ((yk u).mp h.symm),
      fun h => uv ((p u v).mp h)⟩
    ⟨fun h => ha ((xj a).mp h),fun h => hb ((xj b).mp h),pq _ _,pq _ _⟩
    ⟨fun h => ha ((yj a).mp h),fun h => hb ((yj b).mp h),pq _ _,pq _ _⟩

theorem separate (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q) :
    ∀ i j, support G P Q i → support G P Q j → ¬ Conflict i j := by
  rintro ⟨i,j⟩ ⟨k,l⟩ ⟨x,xi,xj⟩ ⟨y,yk,yl⟩ (⟨rfl,h⟩|⟨rfl,h⟩)
  · exact line tf no q p pq.swap xj yl xi yk h
  · exact line tf no p q pq xi yk xj yl h

theorem slope : ∀ b s, Near (turn b s 4) b ∧ ¬ Near (turn b s 2) b ∧
    ¬ Near b (turn b s 2) ∧ ¬ Near (turn b s 2) (turn b s 4) := by decide

/-- The matching consists of xP₄, yP₂ and zQ_b. -/
theorem forbidden (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (pq : Apart G P Q) :
    ∀ b s, ¬ ∀ c ∈ triple b s, support G P Q c := by
  intro b s h
  obtain ⟨x,xp,xq⟩ := h (0,b) (by simp [triple])
  obtain ⟨y,yp,yq⟩ := h (1,turn b s 2) (by simp [triple])
  obtain ⟨z,zp,zq⟩ := h (2,turn b s 4) (by simp [triple])
  obtain ⟨zb,yb,xy,yz⟩ := slope b s
  exact no ((xp 4).mpr (show Near 0 4 by decide)) ((yp 2).mpr (show Near 1 2 by decide)) ((zq b).mpr zb)
    ⟨fun e => xy (xq.force tf yq e),
      fun e => (show ¬Near 0 2 by decide) ((xp _).mp e),
      fun e => (show ¬Near 1 4 by decide) ((yp _).mp e.symm),
      fun e => (show ¬Near 4 2 by decide) ((p _ _).mp e)⟩
    ⟨fun e => (show ¬Near 0 2 by decide) (xp.force tf zp e),
      fun e => (show ∀ i, ¬Near i i by decide) b ((xq _).mp e),
      fun e => (show ¬Near 2 4 by decide) ((zp _).mp e.symm),pq _ _⟩
    ⟨fun e => yz (yq.force tf zq e),fun e => yb ((yq _).mp e),
      fun e => (show ¬Near 2 2 by decide) ((zp _).mp e.symm),pq _ _⟩

abbrev Pos := Option Index × Option Index

def activeCell (r : Fin 4) : Pos → Prop
  | (some i,some j) => (i,j) ∉ blocked r
  | _ => True

def Link (u v : Pos) : Prop :=
  compatible u.1 v.1 ∧ compatible u.2 v.2 ∧ ¬(misses u.1 v.1 ∧ misses u.2 v.2)

def left (i : Index) : Pos := (some i,none)
def right (j : Index) : Pos := (none,some j)

structure Chart (G : SimpleGraph V) (P Q : Index → V) where
  r : Fin 4
  lab : V → Pos
  inside : ∀ x, activeCell r (lab x)
  maps : ∀ ⦃x y⦄, G.Adj x y → Link (lab x) (lab y)
  firstCycle : ∀ i, ∃ k, lab (P k) = left i
  secondCycle : ∀ j, ∃ k, lab (Q k) = right j

theorem label_self (p : Cycle G P) {i j} (h : Label G P (P i) j) : j = some i := by
  cases j with
  | none => exact ((show Blank G P (P i) from h) _ ((p _ _).mpr (PentagonProfiles.next i))).elim
  | some j =>
    have unique : ∀ a b : Index, (∀ k, Near a k ↔ Near b k) → a = b := by decide
    exact congrArg some (unique j i fun k => (h k).symm.trans (p i k))

theorem label_other (pq : Apart G P Q) {i j} (h : Label G Q (P i) j) : j = none := by
  cases j with
  | none => rfl
  | some j => exact (pq i _ ((h _).mpr (PentagonProfiles.next j))).elim

theorem chart (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q)
    (fit : Fits (support G P Q)) : Nonempty (Chart G P Q) := by
  obtain ⟨a,b,s,r,h⟩ := fit
  obtain ⟨i,hi⟩ := Classical.axiomOfChoice (classify tf no p q pq)
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice (classify tf no q p pq.swap)
  let u := fun x => (i x).map (turn a s)
  let v := fun x => (j x).map (b + ·)
  refine ⟨⟨r,fun x => (u x,v x),?_,?_,?_,?_⟩⟩
  · intro x
    have hx := hi x
    have hy := hj x
    unfold u v
    cases e : i x <;> cases d : j x
    · trivial
    · trivial
    · trivial
    · rw [e] at hx
      rw [d] at hy
      exact h _ _ ⟨x,hx,hy⟩
  · intro x y e
    exact ⟨Label.adjacent tf (hi x) (hi y) e (turn_near a s),
      Label.adjacent tf (hj x) (hj y) e (fun t w => (shift_near b t w).mpr),
      fun w => shared tf no p q pq e
        (Label.missed (hi x) (hi y) w.1) (Label.missed (hj x) (hj y) w.2)⟩
  · intro z
    obtain ⟨k,hk⟩ := (show ∀ a s z, ∃ k, turn a s k = z by decide) a s z
    exact ⟨k,by simp [u,v,left,label_self p (hi (P k)),label_other pq (hj (P k)),hk]⟩
  · intro z
    obtain ⟨k,hk⟩ := (show ∀ b z : Index, ∃ k, b+k = z by decide) b z
    exact ⟨k,by simp [u,v,right,label_other pq.swap (hi (Q k)),label_self q (hj (Q k)),hk]⟩

theorem representation (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q) : Nonempty (Chart G P Q) := by
  by_cases active : ∃ c, support G P Q c
  · obtain ⟨⟨a,b⟩,x,h,k⟩ := active
    have s := shift a p
    have t := shift b q
    have st : Apart G (fun i => P (a+i)) (fun j => Q (b+j)) := fun i j => pq _ _
    obtain ⟨c⟩ := chart tf no s t st (anchored _ ⟨x,origin h,origin k⟩
      (separate tf no s t st) (forbidden tf no s st))
    refine ⟨⟨c.r,c.lab,c.inside,c.maps,?_,?_⟩⟩
    · intro i
      obtain ⟨u,hu⟩ := c.firstCycle i
      exact ⟨a+u,hu⟩
    · intro j
      obtain ⟨u,hu⟩ := c.secondCycle j
      exact ⟨b+u,hu⟩
  · exact chart tf no p q pq ⟨0,0,false,0,fun i j h => (active ⟨_,h⟩).elim⟩

theorem valid_color {r : Fin 4} {x : Pos} (h : activeCell r x) : allowed x.1 x.2 := by
  rcases x with ⟨_|i,_|j⟩
  · trivial
  · trivial
  · trivial
  · exact covers_holes r h

def color (x : Pos) := paint x.1 x.2

theorem link_color {x y : Pos} {r} (hx : activeCell r x) (hy : activeCell r y) (e : Link x y) :
    color x ≠ color y :=
  proper (valid_color hx) (valid_color hy) e.1 e.2.1 e.2.2

/-- Two anticomplete pentagons force a three-coloring in the absence
of triangles and induced matchings of size three. -/
theorem three_colorable (tf : TriangleFree G) (no : NoThree G)
    (p : Cycle G P) (q : Cycle G Q) (pq : Apart G P Q) :
    ∃ c : V → Fin 3, ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y := by
  obtain ⟨d⟩ := representation tf no p q pq
  exact ⟨fun x => color (d.lab x),fun x y e =>
    link_color (d.inside x) (d.inside y) (d.maps e)⟩

end MasterThesis.PentagonPair
