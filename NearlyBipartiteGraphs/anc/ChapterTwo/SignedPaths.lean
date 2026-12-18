module
public import ChapterTwo.Switching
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

/-- Switching before subdivision bounds the total order by 3|V|l/2. -/
theorem realize {k l n : ℕ} {r ε : ℝ} (hg : Subcubic G) (hk : Thin G k)
    {σ : G.edgeFinset → Fin 2} (hr : Resistant G.edgeFinset σ r)
    (hl : 0 < l) (hlen : ε*n ≤ (k:ℝ)*l)
    (hfit : 3 * Fintype.card V * l ≤ 2*n) : Witness n (ε*n) r := by
  let p : Fin 2 := ⟨l%2,by omega⟩
  obtain ⟨τ,hτ,hle⟩ := switch_signs hg hr p
  let d (e : G.edgeFinset) := (l-1) + if τ e ≠ p then 1 else 0
  have hmin (e) : l ≤ d e + 1 := by unfold d; omega
  have hmod (e) : (d e + 1)%2 = (τ e).val := by
    unfold d
    split
    · rename_i hx
      have : (τ e).val ≠ l%2 := fun he => hx (Fin.ext he)
      omega
    · have : (τ e).val = l%2 := by
        change (τ e).val = p.val
        rw [show τ e = p by tauto]
      omega
  have hedges : 2 * #G.edgeFinset ≤ 3*Fintype.card V := by
    have h := sum_le_sum (s:=univ) (fun v _ => hg v)
    rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,smul_eq_mul] at h
    omega
  have fit : Fintype.card V + ∑ e, d e ≤ n := by
    unfold d
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,← card_filter]
    have h := Nat.mul_le_mul_right (l-1) hedges
    have eq : 3 * Fintype.card V * l = 3 * Fintype.card V * (l-1) + 3 * Fintype.card V := by
      conv_lhs => rw [show l = l-1+1 by omega, mul_add, mul_one]
    rw [mul_assoc 2] at h
    omega
  let z := n - (Fintype.card V + ∑ e, d e)
  refine ⟨Space G.edgeFinset d z,inferInstance,net G.edgeFinset d z,?_,?_,transfer hg hτ d hmod z⟩
  · simp only [Space,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,z]
    omega
  · intro v p hp
    exact hlen.trans (long_of (proper G) hk.small d z l hmin v p hp)

end MasterThesis.LowerBound.Cubic
