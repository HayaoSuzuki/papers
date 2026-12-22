module
public import ChapterTwo.InsidePacking
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m q i j : ℕ} {C : ℤ → V}
  {x y z : V} [NeZero m]

omit [NeZero m] in
lemma Reach.bound {t : ℕ} (p : Reach G x y t) : G.dist x y ≤ t := by
  obtain ⟨w,rfl⟩ := p
  exact dist_le w

omit [NeZero m] in
lemma pin_distance (h : Circuit G m C) {a : Fin m} (p : Pin G C q x a.val)
    (far : 2*q < G.dist (C 0) x) :
    G.dist (C 0) x ≤ a.val ∧ G.dist (C 0) x + a.val ≤ m := by
  obtain ⟨l,left,hl⟩ := around h 0 (a.val-q)
  obtain ⟨r,right,hr⟩ := around h m (a.val+q)
  have per : C m = C 0 := by simpa using h.period 0
  rw [per] at right
  have dl := (left.join p.1.rev).bound
  have dr := (right.join p.2.rev).bound
  omega

lemma radial_label (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {a : Fin m} (p : Pin G C q x a.val) (eq : G.dist (C 0) x = i)
    (far : 2*q < i) (short : 4*q+i < m) :
    a.val = i ∨ a.val+i = m := by
  have root : Pin G C q (C 0) (0 : Fin m).val :=
    pad (p:=0) h (Nat.zero_le _) (by simp [Pin,Reach])
  have near : G.Reachable (C 0) x := by
    obtain ⟨l,left,_⟩ := around h 0 (a.val-q)
    obtain ⟨w,_⟩ := left.join p.1.rev
    exact ⟨w⟩
  have walk : Reach G (C 0) x i := eq ▸ near.exists_walk_length_eq_dist
  obtain ⟨b,le,_,dist⟩ := pins h hg ho root p walk short
  rw [Fin.val_zero] at dist
  obtain ⟨lo,hi⟩ := pin_distance h p (by omega)
  omega

/-- In the central range a common neighbor determines the displacement
of the labels from the two distances alone. -/
theorem radial_pair (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {a b : Fin m} (pa : Pin G C q x a.val) (pb : Pin G C q y b.val)
    (ex : G.Adj z x) (ey : G.Adj z y)
    (dx : G.dist (C 0) x = i) (dy : G.dist (C 0) y = j)
    (lo : 2*q < i) (up : 4*q+j < m) (mid : 2*j < m) (ord : i ≤ j) (start : 2 ≤ i) :
    (i = j ∧ a = b) ∨ ((j = i+2 ∨ i+j+2 = m) ∧ (a+1+1 = b ∨ b+1+1 = a)) := by
  have left := radial_label h hg ho pa dx lo (by omega)
  have right := radial_label h hg ho pb dy (by omega) up
  obtain ⟨l,le,par,path⟩ := pins h hg ho pa pb ((one ex.symm).join (one ey)) (by omega)
  have odd := Nat.odd_iff.mp ho
  have step : (i = j ∧ a.val = b.val) ∨
      ((j = i+2 ∨ i+j+2 = m) ∧ (a.val+2 = b.val ∨ b.val+2 = a.val)) := by omega
  rcases step with ⟨rfl,eq⟩|⟨size,f⟩
  · exact .inl ⟨rfl,Fin.ext eq⟩
  refine .inr ⟨size,?_⟩
  simp only [Fin.ext_iff,successor]
  split_ifs <;> omega

theorem recruit (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (ax : anchored G C m q x) (ay : anchored G C m q y)
    (ex : G.Adj z x) (ey : G.Adj z y)
    (dx : G.dist (C 0) x = i) (dy : G.dist (C 0) y = i+2)
    (lo : 2*q < i) (up : 4*q+(i+2) < m) (mid : 2*(i+2) < m) (start : 2 ≤ i) :
    anchored G C m (q+1) z := by
  obtain ⟨a,pa⟩ := ax
  obtain ⟨b,pb⟩ := ay
  rcases radial_pair h hg ho pa pb ex ey dx dy lo up mid (by omega) start with
    ⟨bad,_⟩|⟨_,step⟩
  · omega
  rcases step with rfl|rfl
  · exact merge h pa pb ex ey
  exact merge h pb pa ey ex

lemma pin_residue (h : Circuit G m C) {l : ℤ} (p : Pin G C q x l) :
    ∃ a : Fin m, (a.val:ℤ) = l % m ∧ Pin G C q x a.val := by
  have per : Function.Periodic C (m:ℤ) := h.period
  have pos := NeZero.pos m
  have lo := Int.emod_nonneg l (by omega : (m:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos l (by omega : (0:ℤ) < m)
  let a : Fin m := ⟨(l%m).toNat,by omega⟩
  have eq : (a.val:ℤ) = l % m := by unfold a; dsimp; omega
  refine ⟨a,eq,?_⟩
  have id : (a.val:ℤ) = l - (l/m) • (m:ℤ) := by
    rw [eq,Int.emod_def,smul_eq_mul,mul_comm]
  rw [Pin,id,sub_right_comm,sub_add_eq_add_sub,per.sub_zsmul_eq,per.sub_zsmul_eq]
  exact p

theorem same_layer_obstruction (h : Circuit G m C) (hg : OddGirthAtLeast G m)
    (ho : Odd m) {D E : ℤ → V} {a b : ℕ} {l : ℤ}
    (left : Chain G m C a D) (right : Chain G m C b E) (ha : a ≤ q) (hb : b ≤ q)
    (ex : G.Adj z (D (l-1))) (ey : G.Adj z (E (l+1)))
    (dx : G.dist (C 0) (D (l-1)) = i) (dy : G.dist (C 0) (E (l+1)) = i)
    (lo : 2*q < i) (up : 4*q+i < m) (mid : 2*i < m) (start : 2 ≤ i) : False := by
  obtain ⟨u,hu,pu⟩ := pin_residue h (pad h ha (left.trace.2 (l-1)))
  obtain ⟨v,hv,pv⟩ := pin_residue h (pad h hb (right.trace.2 (l+1)))
  have eq : u = v := by
    rcases radial_pair h hg ho pu pv ex ey dx dy lo up mid le_rfl start with
      ⟨_,eq⟩|⟨bad,_⟩
    · exact eq
    have := Nat.odd_iff.mp ho
    omega
  have modEq : (l-1) % (m:ℤ) = (l+1) % (m:ℤ) := by rw [← hu,← hv,eq]
  have div : (m:ℤ) ∣ (l+1)-(l-1) := Int.modEq_iff_dvd.mp modEq
  rw [show l+1-(l-1) = 2 by ring] at div
  have := Int.le_of_dvd (by decide : (0:ℤ) < 2) div
  omega

end MasterThesis.Layers.Bridge.Rim
