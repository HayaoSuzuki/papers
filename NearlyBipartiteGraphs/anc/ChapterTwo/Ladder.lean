module
public import ChapterTwo.AngleCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers
open SimpleGraph Finset
open scoped Classical

variable {m : ℕ} [NeZero m] {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The cyclic order of m columns with a fixed two-coloring. Only the
last-to-first boundary may join two vertices of the same color. -/
def Along (i j : Fin m) (a b : Fin 2) : Prop :=
  (i = j ∧ a ≠ b) ∨ (i.val + 1 = j.val ∧ a ≠ b) ∨ (i.val + 1 = m ∧ j.val = 0 ∧ a = b)

lemma successor (i : Fin m) :
    (i+1 : Fin m).val = if i.val+1 = m then 0 else i.val+1 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Fin.val_add_one]
    simp [Fin.ext_iff]

def turn (i j : Fin m) (b : Fin 2) : Fin 2 := if j.val ≤ i.val then 1-b else b

lemma seam {i j k : Fin m} {a b : Fin 2} (h : Along j k a b)
    (he : turn i j a = turn i k b) : j = i ∧ k = i+1 := by
  have neg (c : Fin 2) : (1-c:Fin 2) ≠ c := by fin_cases c <;> decide
  simp only [Fin.ext_iff,successor]
  unfold turn at he
  unfold Along at h
  split_ifs at he ⊢ <;> try rw [sub_right_inj] at he
  all_goals have ha := neg a
  all_goals have hb := neg b
  all_goals grind

theorem column_cut (f : V → Fin m) (b : V → Fin 2)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y) (b x) (b y) ∨ Along (f y) (f x) (b y) (b x)) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  let S (i : Fin m) := univ.filter (fun x => f x = i)
  let w (i : Fin m) : ℝ := #(S i)
  have hs : ∑ i, w i = (Fintype.card V:ℝ) := by
    unfold w S
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    simp
  have ht : ∑ i : Fin m, w (i+1) = (Fintype.card V:ℝ) :=
    (Equiv.sum_comp (Equiv.addRight 1) w).trans hs
  have sum : ∑ i, (w i + w (i+1)) ≤ ∑ _ : Fin m, 2*((Fintype.card V:ℝ)/m) := by
    rw [sum_add_distrib,hs,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
    linarith
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty sum
  refine ⟨fun x => turn i (f x) (b x),S i ×ˢ S (i+1),?_,?_⟩
  · rw [card_product,Nat.cast_mul]
    have hw (j) : 0 ≤ w j := Nat.cast_nonneg _
    change w i * w (i+1) ≤ _
    nlinarith [sq_nonneg (w i - w (i+1)),pow_le_pow_left₀ (add_nonneg (hw i) (hw (i+1))) hi 2]
  · intro x y e he
    simp only [mem_product,S,mem_filter,mem_univ,true_and,↓reduceIte]
    exact (hf x y e).imp (fun h => seam h he) (fun h => seam h he.symm)

def Next (m i j : ℕ) : Prop := i+1 = j ∨ (i+1 = m ∧ j = 0)

theorem cycle_cut (ho : Odd m) (f : V → Fin m)
    (hf : ∀ x y, G.Adj x y → Next m (f x).val (f y).val ∨ Next m (f y).val (f x).val) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  let bit (i : Fin m) : Fin 2 := ⟨i.val%2,by omega⟩
  have aux (i j : Fin m) (h : Next m i.val j.val) : Along i j (bit i) (bit j) := by
    obtain ⟨t,ht⟩ := ho
    simp only [Along,bit,ne_eq,Fin.ext_iff]
    unfold Next at h
    omega
  exact column_cut f (fun x => bit (f x)) (fun x y e => (hf x y e).imp (aux _ _) (aux _ _))

def LadderStep (m i j : ℕ) : Prop := Next (2*m) i j ∨ i+m = j

end MasterThesis.Layers
