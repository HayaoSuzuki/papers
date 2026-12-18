module
public import ChapterTwo.Section2_3.RandomGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound
open SimpleGraph Finset Real
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def Hard (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∀ (S : Finset V) (c : V → Fin 2),
    (∀ a b, G.Adj a b → a ∉ S → b ∉ S → c a ≠ c b) → r ≤ #S

def LongCycles (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∀ v : V, ∀ p : G.Walk v v, p.IsCycle → r ≤ p.length

def Sparse (E : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∀ i < k, ∀ S ∈ codes V i, ¬ S ⊆ E

lemma Sparse.long {E : Finset (Sym2 V)} {k : ℕ} (h : Sparse E k) :
    LongCycles (fromEdgeSet (E : Set (Sym2 V))) k := by
  intro v p hp
  suffices k ≤ p.length by exact_mod_cast this
  by_contra! hl
  apply h _ hl _ (cycle_code hp)
  intro e he
  exact (edgeSet_fromEdgeSet _ ▸ p.edges_subset_edgeSet (List.mem_toFinset.mp he) :
    e ∈ (↑E : Set (Sym2 V)) \ Sym2.diagSet).1

lemma color_bound (m : ℕ) (x : Sym2 V → Bool)
    (ha : countEvents (univ.powersetCard m) pairs false x = ∅)
    (R : Finset V) (c : V → Fin 2)
    (hc : ∀ a b, s(a,b) ∈ present x → a ∉ R → b ∉ R → c a ≠ c b) :
    Fintype.card V ≤ #R + 2*m := by
  let B (i : Fin 2) := univ.filter fun a => a ∉ R ∧ c a = i
  have hb (i : Fin 2) : #(B i) ≤ m := by
    by_contra! hu
    obtain ⟨T,ht,he⟩ := exists_subset_card_eq hu.le
    have h : T ∈ countEvents (univ.powersetCard m) pairs false x := by
      refine mem_count.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,?_⟩
      rintro e he'
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨aT,bT,ne⟩ := mem_pairs.mp he'
        obtain ⟨aR,ai⟩ := (mem_filter.mp (ht aT)).2
        obtain ⟨bR,bi⟩ := (mem_filter.mp (ht bT)).2
        by_contra! h
        exact hc a b (mem_count.mpr ⟨mem_pairs.mpr ⟨mem_univ _,mem_univ _,ne⟩,
          by simp_all⟩) aR bR (ai.trans bi.symm)
    simp [ha] at h
  have h : univ ⊆ R ∪ (B 0 ∪ B 1) := by
    intro a _
    by_cases h : a ∈ R
    · exact mem_union_left _ h
    have : c a = 0 ∨ c a = 1 := by omega
    simp [B,h,this]
  rw [← card_univ]
  have hh := card_le_card h
  have := card_union_le R (B 0 ∪ B 1)
  have := card_union_le (B 0) (B 1)
  have := hb 0
  have := hb 1
  omega

/-- Lemma 2.8. Keep the destroyed vertices as isolates so the vertex
type is unchanged. They are charged once in the coloring bound. -/
theorem lemma_2_8 (m k : ℕ) (hm : 4 ≤ m) (he : expected m ≤ 1/1000)
    (hv : Fintype.card V = 3*m) :
    ∃ E : Finset (Sym2 V), E ⊆ pairs univ ∧ (#E : ℝ) ≤ 18.05*m ∧
      Sparse E k ∧ LongCycles (fromEdgeSet (E : Set (Sym2 V))) k ∧
      Hard (fromEdgeSet (E : Set (Sym2 V))) ((m:ℝ)-100*12^k) := by
  obtain ⟨x,ha,hd,hc⟩ := sample m k hm he hv
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let pick (F : Finset (Sym2 V)) := if h : F.Nonempty then h.choose.out.1 else Classical.arbitrary V
  let R := (range k).biUnion fun i => (bad x i).image pick
  have hr : (#R : ℝ) ≤ 100*12^k := by
    refine le_trans ?_ hc
    have h : #R ≤ ∑ i ∈ range k, #(bad x i) :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    exact_mod_cast h
  let E := (present x).filter fun e => ∀ a ∈ e, a ∉ R
  have sub : E ⊆ present x := filter_subset _ _
  have hs : Sparse E k := by
    intro i hi F hf hfe
    have hb : F ∈ bad x i := by
      refine mem_count.mpr ⟨hf,?_⟩
      intro e he'
      exact (mem_count.mp (sub (hfe he'))).2 e (mem_singleton_self _)
    have hn := (mem_filter.mp hf).2.2
    have hu : pick F ∈ R := mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image_of_mem _ hb⟩
    rw [show pick F = hn.choose.out.1 by simp [pick,hn]] at hu
    exact (mem_filter.mp (hfe hn.choose_spec)).2 _ (Sym2.out_fst_mem _) hu
  refine ⟨E,sub.trans (fun _ h => (mem_count.mp h).1), (Nat.cast_le.mpr (card_le_card sub)).trans hd,
    hs,hs.long,?_⟩
  intro S c hcol
  have h := color_bound m x ha (R ∪ S) c (by
    intro a b hab h₁ h₂
    simp only [mem_union, not_or] at h₁ h₂
    have ne := (mem_pairs.mp (mem_count.mp hab).1).2.2
    exact hcol a b ((fromEdgeSet_adj _).mpr ⟨mem_filter.mpr ⟨hab,
      Sym2.forall_mem_pair.mpr ⟨h₁.1,h₂.1⟩⟩,ne⟩) h₁.2 h₂.2)
  have h' : m ≤ #R + #S := by have := card_union_le R S; omega
  have hh : (m:ℝ) ≤ #R + (#S:ℝ) := by exact_mod_cast h'
  linarith

end MasterThesis.LowerBound
