module
public import ChapterTwo.CycleGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B : Finset V} {d : ℕ}

def edgesAcross (G : SimpleGraph V) (A B : Finset V) :=
  ∑ x ∈ A, #(row G B x)

def Rich (G : SimpleGraph V) (d : ℕ) (A B : Finset V) :=
  4*d*#A*#B*(#A+#B) < edgesAcross G A B ^ 2

/-- Both centers lie on one side, all their witnesses on the other. -/
def mates (G : SimpleGraph V) (d : ℕ) (A B : Finset V) (x : V) :=
  (A.erase x).filter fun y => d < #(row G B x ∩ row G B y)

def Linked (G : SimpleGraph V) (d : ℕ) (A B : Finset V) :=
  A.Nonempty ∧ ∀ x ∈ A, 2*d ≤ #(mates G d A B x)

def Mutual (G : SimpleGraph V) (d : ℕ) (A B : Finset V) :=
  Linked G d A B ∧ Linked G d B A

lemma edgesAcross_swap : edgesAcross G A B = edgesAcross G B A := swap_rows G A B

lemma edgesAcross_le : edgesAcross G A B ≤ #A*#B := by
  unfold edgesAcross
  rw [← rows]
  exact (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)

lemma Rich.swap (h : Rich G d A B) : Rich G d B A := by
  unfold Rich at *
  rw [edgesAcross_swap (A:=B)]
  linarith only [h]

lemma Rich.left (h : Rich G d A B) : A.Nonempty := by
  by_contra! he
  simp [he,Rich,edgesAcross] at h

lemma Rich.half (h : Rich G d A B) {x : V} (hx : x ∈ A)
    (drop : ¬Rich G d (A.erase x) B) :
    edgesAcross G A B ≤ 2*#A*#(row G B x) := by
  have eq : edgesAcross G A B = #(row G B x) + edgesAcross G (A.erase x) B :=
    (add_sum_erase _ _ hx).symm
  have cut : edgesAcross G (A.erase x) B ^ 2 ≤ 4*d*#(A.erase x)*#B*(#A+#B) :=
    (le_of_not_gt drop).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (card_le_card (erase_subset x A)) _))
  have size := card_erase_add_one hx
  have pos : 0 < edgesAcross G A B := by
    by_contra! h0
    unfold Rich at h
    rw [show edgesAcross G A B = 0 by omega] at h
    simp at h
  apply Nat.le_of_mul_le_mul_right _ pos
  have h' : #(A.erase x)*edgesAcross G A B^2 ≥ #A*edgesAcross G (A.erase x) B^2 := by
    unfold Rich at h
    linarith only [Nat.mul_le_mul_left (#(A.erase x)) h.le,Nat.mul_le_mul_left (#A) cut]
  rw [eq] at h' ⊢
  linarith only [h',congrArg (fun z => z*(#(row G B x)+edgesAcross G (A.erase x) B)^2) size,
    Nat.zero_le (#A*#(row G B x)^2)]

lemma shared_sum (G : SimpleGraph V) (A B : Finset V) (x : V) :
    ∑ y ∈ A, #(row G B x ∩ row G B y) = ∑ z ∈ row G B x, #(row G A z) := by
  have eq (y : V) : row G B x ∩ row G B y = (row G B x).filter (G.Adj y) := by
    ext z
    simp only [mem_inter,row,mem_filter]
    tauto
  simp_rw [eq]
  simp only [card_eq_sum_ones,sum_filter,row]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  by_cases e : G.Adj x z
  · simp [e,adj_comm (u:=z)]
  · simp [e]

lemma mate_count {x : V} (hx : x ∈ A) (few : #(mates G d A B x) < 2*d) :
    ∑ y ∈ A, #(row G B x ∩ row G B y) ≤ 2*d*#(row G B x) + d*#A := by
  have aux (y : V) (_ : y ∈ A.erase x) :
      #(row G B x ∩ row G B y) ≤
      (if d < #(row G B x ∩ row G B y) then #(row G B x) else 0) + d := by
    split
    · exact (card_le_card inter_subset_left).trans (Nat.le_add_right _ _)
    · omega
  have le := sum_le_sum aux
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at le
  rw [← add_sum_erase _ _ hx,inter_self]
  unfold mates at few
  linarith only [le,Nat.mul_le_mul_right (#(row G B x)) few,
    Nat.mul_le_mul_left d (card_le_card (erase_subset x A))]

lemma Rich.linked (h : Rich G d A B)
    (left : ∀ x ∈ A, edgesAcross G A B ≤ 2*#A*#(row G B x))
    (right : ∀ y ∈ B, edgesAcross G A B ≤ 2*#B*#(row G A y)) :
    Linked G d A B := by
  refine ⟨h.left,?_⟩
  intro x hx
  by_contra! few
  have le := mate_count hx few
  rw [shared_sum] at le
  have lo := sum_le_sum (s:=row G B x) fun y hy => right y (mem_filter.mp hy).1
  rw [sum_const,smul_eq_mul,← mul_sum] at lo
  have upper : edgesAcross G A B ≤ #A*#B := edgesAcross_le
  have scale : 4*d*#B < edgesAcross G A B := by
    by_contra! small
    unfold Rich at h
    linarith only [h,Nat.mul_le_mul small upper,Nat.zero_le (d*#A^2*#B)]
  unfold Rich at h
  linarith only [h,Nat.mul_le_mul_left (4*#A*#B) le,Nat.mul_le_mul_left (2*#A) lo,
    Nat.mul_le_mul_left (edgesAcross G A B - 4*d*#B) (left x hx),
    congrArg (fun z => z * (2*#A*#(row G B x))) (Nat.sub_add_cancel scale.le),
    congrArg (fun z => z * edgesAcross G A B) (Nat.sub_add_cancel scale.le),
    Nat.mul_le_mul_left (4*d*#B) upper]

lemma Rich.extract (h : Rich G d A B) :
    ∃ a ⊆ A, ∃ b ⊆ B, Mutual G d a b := by
  suffices ∀ n : ℕ, ∀ X Y : Finset V, #X+#Y ≤ n → Rich G d X Y →
      ∃ a ⊆ X, ∃ b ⊆ Y, Mutual G d a b from this _ A B le_rfl h
  intro n
  induction n with
  | zero =>
    intro X Y hn rich
    have := card_pos.mpr rich.left
    omega
  | succ n ih =>
    intro X Y hn rich
    by_cases left : ∃ x ∈ X, Rich G d (X.erase x) Y
    · obtain ⟨x,hx,drop⟩ := left
      have := card_erase_add_one hx
      obtain ⟨a,ha,b,hb,m⟩ := ih _ _ (by omega) drop
      exact ⟨a,ha.trans (erase_subset _ _),b,hb,m⟩
    by_cases right : ∃ y ∈ Y, Rich G d (Y.erase y) X
    · obtain ⟨y,hy,drop⟩ := right
      have := card_erase_add_one hy
      obtain ⟨a,ha,b,hb,m⟩ := ih _ _ (by omega) drop.swap
      exact ⟨a,ha,b,hb.trans (erase_subset _ _),m⟩
    push Not at left right
    have l := fun x hx => rich.half hx (left x hx)
    have r := fun y hy => rich.swap.half hy (right y hy)
    refine ⟨X,Subset.rfl,Y,Subset.rfl,rich.linked l ?_,rich.swap.linked r ?_⟩
    · rw [edgesAcross_swap (A:=X) (B:=Y)]
      exact r
    · rw [edgesAcross_swap (A:=Y) (B:=X)]
      exact l

/-- Up to w vertices can be excluded independently on each side. -/
def StablePair (G : SimpleGraph V) (d w : ℕ) (A B : Finset V) :=
  ∀ X Y : Finset V, #X ≤ w → #Y ≤ w →
    ∃ a ⊆ A \ X, ∃ b ⊆ B \ Y, Mutual G d a b

lemma stable_of_square {w : ℕ}
    (h : (4*d+w)*#A*#B*(#A+#B) < edgesAcross G A B ^ 2) : StablePair G d w A B := by
  intro X Y hx hy
  apply Rich.extract
  by_contra small
  let a := A \ X
  let b := B \ Y
  have aa : #a ≤ #A := card_le_card sdiff_subset
  have bb : #b ≤ #B := card_le_card sdiff_subset
  have za : #(A ∩ X) ≤ w := (card_le_card inter_subset_right).trans hx
  have zb : #(B ∩ Y) ≤ w := (card_le_card inter_subset_right).trans hy
  have step : edgesAcross G a B ^ 2 ≤ #a*#B*(4*d*(#A+#B)+w*#A) := by
    rw [edgesAcross_swap,mul_comm #a #B]
    have low : edgesAcross G b a ^ 2 ≤ #b*#a*(4*d*(#A+#B)) := by
      rw [edgesAcross_swap]
      have le : edgesAcross G a b ^ 2 ≤ 4*d*#a*#b*(#a+#b) := le_of_not_gt small
      linarith only [le,Nat.mul_le_mul_left (4*d*#a*#b) (Nat.add_le_add aa bb)]
    apply (restore_one G B a Y low).trans
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul zb aa) _)
  have total := restore_one G A B X step
  unfold edgesAcross at h
  linarith only [total,h,Nat.mul_le_mul_left (#A*#B*#B) za]

lemma Linked.copy (hd : 0 < d) (h : Linked G d A B) (dis : Disjoint A B) {x : V} (hx : x ∈ A) :
    ∃ y ∈ A, y ≠ x ∧ ∃ T ⊆ B, #T = d+1 ∧ CompleteTwo G (d+1) (insert x (insert y T)) := by
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2*d) (h.2 x hx))
  obtain ⟨hy,gt⟩ := mem_filter.mp hy
  obtain ⟨ne,yA⟩ := mem_erase.mp hy
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (show d+1 ≤ _ from gt)
  have inB : T ⊆ B := fun z hz => (mem_filter.mp (mem_inter.mp (sub hz)).1).1
  refine ⟨y,yA,ne,T,inB,size,x,y,T,ne.symm,?_,?_,size,?_,rfl⟩
  · exact fun ht => disjoint_left.mp dis hx (inB ht)
  · exact fun ht => disjoint_left.mp dis yA (inB ht)
  intro z hz
  exact ⟨(mem_filter.mp (mem_inter.mp (sub hz)).1).2,
    (mem_filter.mp (mem_inter.mp (sub hz)).2).2⟩

end MasterThesis.Layers.Bridge
