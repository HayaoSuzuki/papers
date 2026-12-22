module
public import ChapterTwo.RepeatedSweep
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m q p : ℕ} {C D E : ℤ → V}

lemma first_margin (hm : 41 ≤ m) : Margin m 1 := by
  apply margin_of_sq (by omega)
  have eq : m = (m-8)+8 := by omega
  have le : 33 ≤ m-8 := by omega
  linarith only [le,eq,Nat.mul_le_mul_left (m-8) le]

lemma sixth_margin (hm : 221 ≤ m) : Margin m (m/6) := by
  apply margin_of_sq (by omega)
  let d := m-4*(m/6+1)
  have large : 69 ≤ d := by unfold d; omega
  have span : m ≤ 3*d+12 := by unfold d; omega
  change 128*m ≤ 7*d^2
  linarith only [large,span,Nat.mul_le_mul_left d large]

/-- Each changed position lies between two unchanged positions at distance at most p
along the two directions of the new walk. -/
def Patch (C D : ℤ → V) (p : ℕ) :=
  ∀ i : ℤ, ∃ a b : ℕ, a ≤ p ∧ b ≤ p ∧ C (i-a) = D (i-a) ∧ C (i+b) = D (i+b)

lemma patch_pin (h : Circuit G m C) (hd : Circuit G m D) (edit : Patch C D p)
    (i : ℤ) : Pin G C p (D i) i := by
  obtain ⟨a,b,ha,hb,left,right⟩ := edit i
  have L := line hd (i-a) a
  rw [sub_add_cancel,← left] at L
  have L' := line h (i-p) (p-a)
  rw [Nat.cast_sub ha,show i-p+(p-(a:ℤ))=i-a by ring] at L'
  have R := line hd i b
  rw [← right] at R
  have R' := line h (i+b) (p-b)
  rw [Nat.cast_sub hb,show i+b+(p-(b:ℤ))=i+p by ring] at R'
  exact ⟨by simpa only [Nat.add_sub_of_le ha] using L.rev.join L'.rev,
    by simpa only [Nat.add_sub_of_le hb] using R.join R'⟩

lemma relay (back : ∀ i, Pin G C q (D i) i) {x : V} {i : ℤ}
    (pin : Pin G D p x i) : Pin G C (q+p) x i := by
  have l := pin.1.join (back (i-p)).1
  have r := pin.2.join (back (i+p)).2
  rw [show i-(p:ℤ)-q=i-(q+p:ℤ) by ring,add_comm p q] at l
  rw [show i+(p:ℤ)+q=i+(q+p:ℤ) by ring,add_comm p q] at r
  rw [Pin,Nat.cast_add]
  exact ⟨l,r⟩

/-- Charge each round by the largest distance needed on either side. -/
inductive Chain (G : SimpleGraph V) (m : ℕ) (C : ℤ → V) : ℕ → (ℤ → V) → Prop
  | start : Circuit G m C → Chain G m C 0 C
  | step {D E : ℤ → V} {q p : ℕ} : Chain G m C q D → Circuit G m E →
      Patch D E p → Chain G m C (q+p) E

lemma Chain.trace (chain : Chain G m C q D) :
    Circuit G m D ∧ ∀ i, Pin G C q (D i) i := by
  induction chain with
  | start h => exact ⟨h,fun i => by simp [Pin,Reach]⟩
  | step _ he edit ih =>
    exact ⟨he,fun i => relay ih.2 (patch_pin ih.1 he edit i)⟩

lemma pad {i : ℤ} {x : V} (h : Circuit G m C) (le : p ≤ q) (pin : Pin G C p x i) :
    Pin G C q x i := by
  induction q, le using Nat.le_induction with
  | base => exact pin
  | succ _ _ ih => exact raise_pin h ih

lemma index_pin (h : Circuit G m C) (hm : 0 < m) {i : ℤ} {x : V}
    (pin : Pin G C q x i) : anchored G C m q x := by
  have per : Function.Periodic C (m:ℤ) := h.period
  have lo := Int.emod_nonneg i (by omega : (m:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos i (by omega : (0:ℤ) < m)
  let j : Fin m := ⟨(i%m).toNat,by omega⟩
  have id : (j.val:ℤ) = i - (i/m) • (m:ℤ) := by
    rw [zsmul_eq_mul,Int.cast_id,mul_comm,← Int.emod_def]
    exact Int.toNat_of_nonneg lo
  refine ⟨j,?_⟩
  rw [Pin,id,sub_right_comm,sub_add_eq_add_sub,per.sub_zsmul_eq,per.sub_zsmul_eq]
  exact pin

/-- The two centers may come from different sequences of replacements. -/
def Pooled (G : SimpleGraph V) (m : ℕ) (C : ℤ → V) (q : ℕ) (x : V) :=
  ∃ (D E : ℤ → V) (a b : ℕ) (i : ℤ), Chain G m C a D ∧ Chain G m C b E ∧
    a < q ∧ b < q ∧ G.Adj x (D (i-1)) ∧ G.Adj x (E (i+1))

lemma pooled_pin (h : Circuit G m C) (hm : 0 < m) {x : V} (pool : Pooled G m C q x) :
    anchored G C m q x := by
  obtain ⟨D,E,a,b,i,ca,cb,la,lb,u,v⟩ := pool
  have l := (one u).join (pad h (by omega : a ≤ q-1) (ca.trace.2 (i-1))).1
  have r := (one v).join (pad h (by omega : b ≤ q-1) (cb.trace.2 (i+1))).2
  have eq : 1+(q-1) = q := by omega
  rw [eq,show i-1-(↑(q-1:ℕ):ℤ)=i-q by omega] at l
  rw [eq,show i+1+(↑(q-1:ℕ):ℤ)=i+q by omega] at r
  exact index_pin h hm (i:=i) ⟨l,r⟩

variable [Fintype V] [NeZero m]

lemma pool_bound (h : Circuit G m C) :
    leftOver G C m q ≤ #(univ.filter (fun x => ¬Pooled G m C q x)) := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun p =>
    mem_compl.mp hx (mem_band.mpr (pooled_pin h (NeZero.pos _) p))⟩

theorem pooling (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (margin : Margin m q)
    (few : 509*m*#(univ.filter (fun x => ¬Pooled G m C q x)) ≤ 440*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  apply unrestricted h hg ho hm margin
  exact (Nat.mul_le_mul_left _ (pool_bound h)).trans few

theorem first_band (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (few : 509*m*leftOver G C m 1 ≤ 440*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) :=
  unrestricted h hg ho hm (first_margin hm) few

theorem sixth_band (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 221 ≤ m) (few : 509*m*leftOver G C m (m/6) ≤ 440*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) :=
  unrestricted h hg ho (by omega) (sixth_margin hm) few

theorem broad_pooling (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (space : Room m q 35 ∧ Room m (q+1) 40)
    (few : 424*m*#(univ.filter (fun x => ¬Pooled G m C q x)) ≤ 441*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  apply two_depths h hg ho hm space
  exact (Nat.mul_le_mul_left _ (pool_bound h)).trans few

theorem first_wide (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (few : 3392*m*leftOver G C m 1 ≤ 3577*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  apply repeated_sweep (L:=2) h hg ho hm (fun _ hi => (early_room hm).1.lower (by omega))
    (early_room hm).2
  norm_num
  linarith only [few]

theorem sixth_wide (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 221 ≤ m) (few : 424*m*leftOver G C m (m/6) ≤ 441*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) :=
  two_depths h hg ho (by omega) (sixth_room hm) few

end MasterThesis.Layers.Bridge.Rim
