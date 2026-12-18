module
public import ChapterTwo.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Cubic
open SimpleGraph Finset Real Filter
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma disjoint_count (hg : Subcubic G) (σ : G.edgeFinset → Fin 2) (c : V → Fin 2)
    (hc : ∀ d, #(faults G.edgeFinset σ c) ≤ #(faults G.edgeFinset σ d)) :
    2 * #(faults G.edgeFinset σ c) ≤ Fintype.card V := by
  let F := faults G.edgeFinset σ c
  have h : ∑ x : V, #(F.filter fun e => x ∈ e.val) ≤ ∑ _ : V, 1 :=
    sum_le_sum fun x _ => matching σ hg c hc x
  simp only [card_filter] at h
  rw [sum_comm,sum_const,card_univ,smul_eq_mul,mul_one] at h
  have pair (e : G.edgeFinset) : ∑ x : V, (if x ∈ e.val then 1 else 0 : ℕ) = 2 := by
    have eq : (univ.filter fun x => x ∈ e.val) = {e.val.out.1,e.val.out.2} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      conv_lhs => rw [← Sym2.mk_fst_out_snd_out e.val]
      exact Sym2.mem_iff'
    rw [← card_filter,eq,card_pair (endpoints e)]
  simp_rw [pair] at h
  rw [sum_const,smul_eq_mul,mul_comm] at h
  exact h

omit [Fintype V] in
lemma label_add (c d : V → Fin 2) (e : Sym2 V) :
    label (c+d) e = label c e + label d e := by
  have aux : ∀ a b x y : Fin 2, (if a+x = b+y then (0:Fin 2) else 1) =
      (if a=b then 0 else 1) + (if x=y then 0 else 1) := by decide
  exact aux _ _ _ _

/-- Switch the signs so that at most |V|/2 paths need an extra vertex. -/
lemma switch_signs (hg : Subcubic G) {σ : G.edgeFinset → Fin 2} {r : ℝ}
    (hr : Resistant G.edgeFinset σ r) (p : Fin 2) :
    ∃ τ : G.edgeFinset → Fin 2, Resistant G.edgeFinset τ r ∧
      2 * #(univ.filter fun e => τ e ≠ p) ≤ Fintype.card V := by
  let ρ (e : G.edgeFinset) := σ e + p
  obtain ⟨c,_,hc⟩ := exists_min_image univ
    (fun c => #(faults G.edgeFinset ρ c)) univ_nonempty
  let τ (e : G.edgeFinset) := σ e + label c e.val
  refine ⟨τ,?_,?_⟩
  · intro d
    have eq : faults G.edgeFinset τ d = faults G.edgeFinset σ (c+d) := by
      unfold faults
      apply filter_congr
      intro e _
      rw [label_add]
      exact (show ∀ a b x : Fin 2, (b ≠ x+a) ↔ (a+b ≠ x) by decide) _ _ _
    rw [eq]
    exact hr _
  · have eq : (univ.filter fun e => τ e ≠ p) = faults G.edgeFinset ρ c := by
      unfold faults
      apply filter_congr
      intro e _
      exact (show ∀ a b x : Fin 2, (x+a ≠ b) ↔ (a ≠ x+b) by decide) _ _ _
    rw [eq]
    exact disjoint_count hg ρ c fun d => hc d (mem_univ _)

end MasterThesis.LowerBound.Cubic
