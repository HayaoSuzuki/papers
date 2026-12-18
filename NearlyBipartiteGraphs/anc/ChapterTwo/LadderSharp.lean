module
public import ChapterTwo.LadderWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Ladder
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}

def Valid (G : SimpleGraph V) (f : V → Fin (2*m)) :=
  ∀ x y, G.Adj x y →
    LadderStep m (f x).val (f y).val ∨ LadderStep m (f y).val (f x).val

def fiber (f : V → Fin (2*m)) (i : ℕ) := univ.filter fun x => (f x).val = i
def A (f : V → Fin (2*m)) (i : ℕ) : ℝ := #(fiber f i)
def B (f : V → Fin (2*m)) (i : ℕ) : ℝ := A f (i+m)
def top (f : V → Fin (2*m)) := #(univ.filter fun x => (f x).val < m)

lemma total (f : V → Fin (2*m)) :
    ∑ i ∈ range m, mass (A f) (B f) i = (Fintype.card V:ℝ) := by
  unfold mass B
  rw [sum_add_distrib]
  simp_rw [add_comm _ m]
  rw [← sum_range_add,← two_mul]
  unfold A fiber
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  simp [mem_range]

def up (x : Fin (2*m)) : Fin (2*m) :=
  ⟨if x.val+1=2*m then 0 else x.val+1,by split <;> omega⟩

def down (x : Fin (2*m)) : Fin (2*m) :=
  ⟨if x.val=0 then 2*m-1 else x.val-1,by split <;> omega⟩

omit [Fintype V] in
lemma rotate {f : V → Fin (2*m)} (hf : Valid G f) :
    Valid G (up ∘ f) ∧ Valid G (down ∘ f) := by
  constructor
  · intro x y e
    have h := hf x y e
    simp only [Function.comp_apply,up,LadderStep,Next] at h ⊢
    split_ifs <;> omega
  · intro x y e
    have h := hf x y e
    simp only [Function.comp_apply,down,LadderStep,Next] at h ⊢
    split_ifs <;> omega

lemma orient (hm : 4 ≤ m) {f : V → Fin (2*m)} (hf : Valid G f) :
    ∃ g : V → Fin (2*m), Valid G g ∧ B g 0 ≤ A g 0 ∧ B g (m-1) ≤ A g (m-1) := by
  let F := univ.filter (Valid G : (V → Fin (2*m)) → Prop)
  obtain ⟨g,hg,hmax⟩ := exists_max_image F top ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  have hv := (mem_filter.mp hg).2
  obtain ⟨hu,hd⟩ := rotate hv
  have hy := hmax _ (mem_filter.mpr ⟨mem_univ _,hu⟩)
  have hz := hmax _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
  have left : top (down ∘ g) + #(fiber g 0) = top g + #(fiber g (0+m)) := by
    simp only [top,fiber,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [Function.comp_apply,down]
    split_ifs <;> omega
  have right : top (up ∘ g) + #(fiber g (m-1)) = top g + #(fiber g (m-1+m)) := by
    simp only [top,fiber,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [Function.comp_apply,up]
    split_ifs <;> omega
  exact ⟨g,hv,Nat.cast_le.mpr (by omega),Nat.cast_le.mpr (by omega)⟩

def rect (f : V → Fin (2*m)) (i j : ℕ) := fiber f i ×ˢ fiber f j

lemma rect_card (f : V → Fin (2*m)) (i j : ℕ) :
    (#(rect f i j) : ℝ) = A f i * A f j := by simp [rect,A]

omit [Fintype V] in
lemma union_le (S T : Finset (V × V)) : (#(S ∪ T) : ℝ) ≤ #S + (#T:ℝ) := by
  exact_mod_cast card_union_le S T

omit [Fintype V] in
lemma cover {f : V → Fin (2*m)} (hf : Valid G f) (c : ℕ → Fin 2)
    (F : Finset (V × V)) {r : ℝ} (hr : (#F:ℝ) ≤ r)
    (hc : ∀ x y, LadderStep m (f x).val (f y).val → c (f x).val = c (f y).val →
      (x,y) ∈ F) : Covered G true r := by
  refine ⟨fun x => c (f x).val,F,hr,?_⟩
  intro x y e he
  exact (hf x y e).imp (fun h => hc x y h he) (fun h => hc y x h he.symm)

def baseColor (m x : ℕ) := x + if x < m then 0 else 1

lemma wrap {f : V → Fin (2*m)} (hf : Valid G f) (he : Even m) :
    Covered G true (A f (m-1)*B f 0+B f (m-1)*A f 0) := by
  apply cover hf (fun x => ⟨baseColor m x % 2,by omega⟩)
    (rect f (m-1) (0+m) ∪ rect f (m-1+m) 0)
  · exact (union_le _ _).trans_eq (by rw [rect_card,rect_card]; rfl)
  intro x y h hc
  obtain ⟨j,hj⟩ := he
  simp only [mem_union,rect,mem_product,fiber,mem_filter,mem_univ,true_and]
  simp only [LadderStep,Next,Fin.ext_iff,baseColor] at h hc
  split_ifs at hc <;> omega

lemma internal {f : V → Fin (2*m)} (hf : Valid G f) (he : Even m)
    (i : ℕ) (hi : i+1 < m) : Covered G true (cost (A f) (B f) i) := by
  let bit (x : ℕ) := if x ≤ i ∨ (m ≤ x ∧ x ≤ i+m) then 1 else 0
  apply cover hf (fun x => ⟨(baseColor m x + bit x) % 2,by omega⟩)
    (rect f i (i+1) ∪ rect f (i+m) (i+1+m))
  · exact (union_le _ _).trans_eq (by rw [rect_card,rect_card]; rfl)
  intro x y h hc
  obtain ⟨j,hj⟩ := he
  simp only [mem_union,rect,mem_product,fiber,mem_filter,mem_univ,true_and]
  simp only [LadderStep,Next,Fin.ext_iff,baseColor,bit] at h hc
  split_ifs at hc <;> omega

lemma repaired {f : V → Fin (2*m)} (hf : Valid G f) (he : Even m) (hm : 4 ≤ m) :
    Covered G true (fixedCost m (A f) (B f)) := by
  let bit (x : ℕ) := if x = m ∨ x = m-1+m then 1 else 0
  let P := rect f 0 (0+m)
  let Q := rect f (m-1) (m-1+m)
  let S := rect f (0+m) (1+m)
  let T := rect f (m-2+m) (m-1+m)
  apply cover hf (fun x => ⟨(baseColor m x + bit x) % 2,by omega⟩) (P ∪ Q ∪ S ∪ T)
  · apply (union_le _ _).trans
    have h1 := union_le P Q
    have h2 := union_le (P ∪ Q) S
    unfold P Q S T fixedCost B at *
    rw [rect_card,rect_card] at h1
    rw [rect_card] at h2 ⊢
    linarith
  intro x y h hc
  obtain ⟨j,hj⟩ := he
  simp only [mem_union,P,Q,S,T,rect,mem_product,fiber,mem_filter,mem_univ,true_and]
  simp only [LadderStep,Next,Fin.ext_iff,baseColor,bit] at h hc
  split_ifs at hc <;> omega

/-- A sharp bipartization bound for arbitrary subgraphs of blow-ups
of the Möbius ladder on 2m vertices. -/
theorem sharp (hm : 4 ≤ m) (he : Even m) {f : V → Fin (2*m)} (hf : Valid G f) :
    Covered G true (((Fintype.card V:ℝ)/(m+1:ℝ))^2) := by
  obtain ⟨g,hg,hl,hr⟩ := orient hm hf
  let D := (Fintype.card V:ℝ)/(m+1:ℝ)
  by_cases hw : A g (m-1)*B g 0+B g (m-1)*A g 0 ≤ D^2
  · exact (wrap hg he).weaken hw
  by_cases hi : ∃ i, i+1 < m ∧ cost (A g) (B g) i ≤ D^2
  · obtain ⟨i,h,hh⟩ := hi
    exact (internal hg he i h).weaken hh
  push Not at hi hw
  apply (repaired hg he hm).weaken
  refine weights (A:=A g) (B:=B g) hm he (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) ?_ hl hr hi hw
  rw [total]
  rw [mul_div_cancel₀ _ (by positivity)]

end MasterThesis.Layers.Ladder
