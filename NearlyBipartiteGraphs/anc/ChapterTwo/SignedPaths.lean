module
public import ChapterTwo.Signing
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Cubic
open SimpleGraph Finset Real Filter
open scoped Classical

open Chain
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}

omit [Nonempty V] in
lemma Thin.small {k : ℕ} (hg : Thin G k) :
    ∀ F ⊆ G.edgeFinset, ¬ (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic → k ≤ #F := by
  intro F hF hn
  by_contra! lt
  apply hn
  apply hg
  · intro x y h
    exact mem_edgeFinset.mp (hF ((fromEdgeSet_adj _).mp h).1)
  · apply lt_of_le_of_lt _ lt
    apply card_le_card
    intro e he
    rw [mem_edgeFinset,edgeSet_fromEdgeSet] at he
    exact he.1

lemma transfer (hg : Subcubic G) {σ : G.edgeFinset → Fin 2} {r : ℝ}
    (hr : Resistant G.edgeFinset σ r) (d : G.edgeFinset → ℕ)
    (hd : ∀ e, (d e + 1) % 2 = (σ e).val) (z : ℕ) :
    Hard (net G.edgeFinset d z) r := by
  intro S c hc
  let B := S.toRight.toLeft.image Sigma.fst
  let f : V → Fin 2 := fun x => c (.inl x)
  have cover : ∀ e ∈ faults G.edgeFinset σ f, e ∈ B ∨ ∃ v ∈ S.toLeft, v ∈ e.val := by
    intro e he
    by_contra! bad
    obtain ⟨p,len,mem⟩ := route (proper G) e d z
    have clean : ∀ x ∈ p.support, x ∉ S := by
      intro x hx hS
      rcases mem x hx with rfl | rfl | ⟨i,rfl⟩
      · exact bad.2 _ (mem_toLeft.mpr hS) (Sym2.out_fst_mem _)
      · exact bad.2 _ (mem_toLeft.mpr hS) (Sym2.out_snd_mem _)
      · exact bad.1 (mem_image.mpr ⟨⟨e,i⟩,mem_toLeft.mpr (mem_toRight.mpr hS),rfl⟩)
    have h := pathParity S c hc p clean
    rw [len,hd] at h
    apply (mem_filter.mp he).2
    unfold label f
    split <;> omega
  obtain ⟨g,hg'⟩ := restore hg σ S.toLeft B f cover
  have hb : #B ≤ #S.toRight := card_image_le.trans card_toLeft_le
  refine (hr g).trans (Nat.cast_le.mpr (hg'.trans ?_))
  rw [add_comm]
  exact (Nat.add_le_add_left hb _).trans_eq card_toLeft_add_card_toRight

/-- Each prescribed parity occurs among two consecutive lengths.
All paths have at most l internal vertices. -/
theorem realize {k l n : ℕ} {r ε : ℝ} (hg : Subcubic G) (hk : Thin G k)
    {σ : G.edgeFinset → Fin 2} (hr : Resistant G.edgeFinset σ r)
    (hl : 0 < l) (hlen : ε*n ≤ (k:ℝ)*l)
    (hfit : Fintype.card V + #G.edgeFinset * l ≤ n) : Witness n (ε*n) r := by
  have choice (e : G.edgeFinset) : ∃ i : ℕ, l ≤ i+1 ∧ i ≤ l ∧ (i+1)%2 = (σ e).val := by
    by_cases h : l%2 = (σ e).val
    · exact ⟨l-1,by omega⟩
    · exact ⟨l,by omega⟩
  choose d hmin hmax hmod using choice
  have fit : Fintype.card V + ∑ e, d e ≤ n := by
    have hh := sum_le_sum (s:=univ) (fun e _ => hmax e)
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at hh
    exact (Nat.add_le_add_left hh _).trans hfit
  let z := n - (Fintype.card V + ∑ e, d e)
  refine ⟨Space G.edgeFinset d z,inferInstance,net G.edgeFinset d z,?_,?_,transfer hg hr d hmod z⟩
  · simp only [Space,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,z]
    omega
  · intro v p hp
    exact hlen.trans (long_of (proper G) hk.small d z l hmin v p hp)

end MasterThesis.LowerBound.Cubic
