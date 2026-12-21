module
public import ChapterTwo.CycleGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m q : ℕ} {C : ℤ → V}

/-- A closed walk repeated periodically in both directions. -/
structure Circuit (G : SimpleGraph V) (m : ℕ) (C : ℤ → V) : Prop where
  step : ∀ i, G.Adj (C i) (C (i+1))
  period : ∀ i, C (i+m) = C i

def Reach (G : SimpleGraph V) (x y : V) (d : ℕ) := ∃ w : G.Walk x y, w.length = d

def Pin (G : SimpleGraph V) (C : ℤ → V) (q : ℕ) (x : V) (i : ℤ) :=
  Reach G x (C (i-q)) q ∧ Reach G x (C (i+q)) q

lemma Reach.rev {x y : V} {d : ℕ} (h : Reach G x y d) : Reach G y x d := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨w.reverse,by simp⟩

lemma Reach.join {x y z : V} {a b : ℕ} (h : Reach G x y a) (f : Reach G y z b) :
    Reach G x z (a+b) := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨u,rfl⟩ := f
  exact ⟨w.append u,by simp⟩

lemma one {x y : V} (e : G.Adj x y) : Reach G x y 1 := ⟨e.toWalk,rfl⟩

lemma line (h : Circuit G m C) (i : ℤ) (d : ℕ) : Reach G (C i) (C (i+d)) d := by
  induction d with
  | zero => simp only [Nat.cast_zero,add_zero]; exact ⟨.nil,rfl⟩
  | succ d ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact ih.join (one (h.step _))

lemma around (h : Circuit G m C) (i j : ℤ) :
    ∃ d : ℕ, Reach G (C i) (C j) d ∧ ((d:ℤ) = j-i ∨ (d:ℤ) = i-j) := by
  by_cases le : i ≤ j
  · refine ⟨(j-i).toNat,?_,.inl (by omega)⟩
    simpa only [show i+((j-i).toNat:ℤ) = j by omega] using line h i (j-i).toNat
  refine ⟨(i-j).toNat,?_,.inr (by omega)⟩
  simpa only [show j+((i-j).toNat:ℤ) = i by omega] using (line h j (i-j).toNat).rev

lemma oriented (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {x y : V} {i j : ℤ} {d : ℕ} (a : Pin G C q x i) (b : Pin G C q y j)
    (p : Reach G x y d) (size : 4*q+d < m)
    (le : j-i ≤ m) (par : (j-i)%2 = d%2) : j-i ≤ d := by
  by_contra! bad
  obtain ⟨l,walk,span⟩ := around h (j+q) (i-q+m)
  rw [h.period] at walk
  obtain ⟨w,hw⟩ := ((a.1.rev.join p).join b.2).join walk
  rw [Nat.odd_iff] at ho
  have odd : Odd w.length := by rw [Nat.odd_iff]; omega
  obtain ⟨z,u,cyc,odd',lt⟩ := oddCycleOfClosedWalk w odd
  have := hg z u cyc odd'
  omega

lemma shift (h : Circuit G m C) {x : V} {i : ℤ} (a : Pin G C q x i) :
    Pin G C q x (i+m) := by
  unfold Pin
  rw [show i+(m:ℤ)-q=i-q+m by ring,show i+(m:ℤ)+q=i+q+m by ring,h.period,h.period]
  exact a

def Short (a b : Fin m) (d : ℕ) : Prop :=
  ∃ z : ℕ, z ≤ d ∧ z%2 = d%2 ∧
    (a.val+z = b.val ∨ a.val+z = b.val+m ∨ b.val+z = a.val ∨ b.val+z = a.val+m)

lemma pins (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {x y : V} {i j : Fin m} {d : ℕ} (a : Pin G C q x i.val) (b : Pin G C q y j.val)
    (p : Reach G x y d) (size : 4*q+d < m) : Short i j d := by
  have aux {u v : V} {s t : Fin m} (aa : Pin G C q u s.val) (bb : Pin G C q v t.val)
      (pp : Reach G u v d) (le : s.val ≤ t.val) : Short s t d := by
    by_cases par : (t.val-s.val)%2 = d%2
    · have := oriented h hg ho aa bb pp size (by omega) (by omega)
      exact ⟨t.val-s.val,by omega,par,.inl (by omega)⟩
    have odd := Nat.odd_iff.mp ho
    have := oriented h hg ho bb (shift h aa) pp.rev size (by omega) (by omega)
    exact ⟨s.val+m-t.val,by omega,by omega,.inr (.inr (.inr (by omega)))⟩
  rcases le_total i.val j.val with le|le
  · exact aux a b p le
  obtain ⟨z,hz,hp,hz'⟩ := aux b a p.rev le
  exact ⟨z,hz,hp,by tauto⟩

variable [NeZero m]

def anchored (G : SimpleGraph V) (C : ℤ → V) (m q : ℕ) (x : V) :=
  ∃ i : Fin m, Pin G C q x i.val

omit [NeZero m] in
lemma raise_pin (h : Circuit G m C) {x : V} {i : ℤ} (a : Pin G C q x i) :
    Pin G C (q+1) x i := by
  rw [Pin,Nat.cast_succ]
  constructor
  · have e := h.step (i-(q+1:ℤ))
    rw [show i-(q+1:ℤ)+1=i-q by ring] at e
    exact a.1.join (one e.symm)
  rw [← add_assoc]
  exact a.2.join (one (h.step _))

lemma merge (h : Circuit G m C) {x y v : V} {i : Fin m}
    (a : Pin G C q x i.val) (b : Pin G C q y (i+1+1).val)
    (e : G.Adj v x) (f : G.Adj v y) : anchored G C m (q+1) v := by
  have left : C ((↑(i+1).val:ℤ)-1-q) = C (i.val-q) := by
    rw [successor]
    split
    · rw [← h.period ((↑(0:ℕ):ℤ)-1-q)]
      congr 1
      omega
    congr 1
    omega
  have right : C ((↑(i+1+1).val:ℤ)+q) = C ((↑(i+1).val:ℤ)+1+q) := by
    rw [successor (i+1)]
    split
    · rw [← h.period ((↑(0:ℕ):ℤ)+q)]
      congr 1
      omega
    congr 1
  refine ⟨i+1,?_⟩
  rw [Pin,Nat.cast_succ,show (↑(i+1).val:ℤ)-(q+1) = (↑(i+1).val:ℤ)-1-q by ring,
    show (↑(i+1).val:ℤ)+(q+1) = (↑(i+1).val:ℤ)+1+q by ring,left,← right,Nat.add_comm q]
  exact ⟨(one e).join a.1,(one f).join b.2⟩

lemma single (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {x y v : V} {i j : Fin m} (a : Pin G C q x i.val) (b : Pin G C q y j.val)
    (e : G.Adj v x) (f : G.Adj v y) (size : 4*q+2 < m)
    (out : ¬anchored G C m (q+1) v) : i = j := by
  obtain ⟨z,hz,par,dist⟩ := pins h hg ho a b ((one e.symm).join (one f)) size
  by_contra ne
  have jump : i+1+1 = j ∨ j+1+1 = i := by
    simp only [Fin.ext_iff,successor] at ne ⊢
    split_ifs <;> omega
  apply out
  rcases jump with rfl|rfl
  · exact merge h a b e f
  exact merge h b a f e

def paint (k i : Fin m) := turn k i ⟨i.val%2,by omega⟩

lemma next_paint (ho : Odd m) {k i : Fin m} (eq : paint k i = paint k (i+1)) : k = i := by
  have odd := Nat.odd_iff.mp ho
  have along : Along i (i+1) ⟨i.val%2,by omega⟩ ⟨(i+1).val%2,by omega⟩ := by
    simp only [Along,ne_eq,Fin.ext_iff,successor]
    split <;> omega
  exact (seam along eq).1.symm

lemma adjacent {i j : Fin m} (s : Short i j 1) : i+1 = j ∨ j+1 = i := by
  obtain ⟨z,hz,hp,dist⟩ := s
  simp only [Fin.ext_iff,successor]
  split_ifs <;> omega

lemma pair_cost (ho : Odd m) {i j : Fin m} (s : Short i j 2) :
    #(univ.filter fun k => paint k i ≠ paint k j) ≤ 2 := by
  have aux (a : Fin m) : #(univ.filter fun k => paint k a ≠ paint k (a+1+1)) ≤ 2 := by
    apply le_trans (b:= #({a,a+1} : Finset (Fin m)))
    · apply card_le_card
      intro k hk
      have ne := (mem_filter.mp hk).2
      by_cases e : paint k a = paint k (a+1)
      · exact mem_insert.mpr (.inl (next_paint ho e))
      have e' : paint k (a+1) = paint k (a+1+1) := by omega
      exact mem_insert.mpr (.inr (mem_singleton.mpr (next_paint ho e')))
    exact (card_insert_le _ _).trans (by simp)
  obtain ⟨z,hz,hp,dist⟩ := s
  have jump : i = j ∨ i+1+1 = j ∨ j+1+1 = i := by
    simp only [Fin.ext_iff,successor]
    split_ifs <;> omega
  rcases jump with rfl|rfl|rfl
  · simp
  · exact aux i
  simpa only [ne_comm] using aux j

lemma triple_cost (ho : Odd m) (hm : 3 ≤ m) {i j : Fin m} (s : Short i j 3) :
    #(univ.filter fun k => paint k i = paint k j) ≤ 3 := by
  have aux {a b : Fin m} (step : a+1 = b ∨ a+1+1+1 = b) :
      #(univ.filter fun k => paint k a = paint k b) ≤ 3 := by
    have near : Short (a+1) b 2 := by
      rcases step with rfl|rfl
      · exact ⟨0,by decide,by decide,.inl rfl⟩
      refine ⟨2,le_rfl,rfl,?_⟩
      simp only [successor]
      split_ifs <;> omega
    apply le_trans _ ((card_insert_le a _).trans (Nat.add_le_add_right (pair_cost ho near) 1))
    apply card_le_card
    intro k hk
    have eq := (mem_filter.mp hk).2
    by_cases e : paint k a = paint k (a+1)
    · exact mem_insert.mpr (.inl (next_paint ho e))
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,fun h => e (eq.trans h.symm)⟩))
  obtain ⟨z,hz,hp,dist⟩ := s
  have step {a b : Fin m} (e : a.val+z=b.val ∨ a.val+z=b.val+m) :
      a+1 = b ∨ a+1+1+1 = b := by
    simp only [Fin.ext_iff,successor]
    split_ifs <;> omega
  rcases dist with h|h|h|h
  · exact aux (step (.inl h))
  · exact aux (step (.inr h))
  · simpa only [eq_comm] using aux (step (a:=j) (b:=i) (.inl h))
  simpa only [eq_comm] using aux (step (a:=j) (b:=i) (.inr h))

end MasterThesis.Layers.Bridge.Rim
