module
public import ChapterTwo.Sampling
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Fixed
open SimpleGraph Finset Real Filter
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Assignment (V : Type) := Σ _ : Finset V, Finset V

def assignments (V : Type) [Fintype V] (r : ℕ) : Finset (Assignment V) :=
  (univ.powersetCard r).sigma fun T => T.powerset

def forbidden (a : Assignment V) := pairs a.2 ∪ pairs (a.1 \ a.2)

omit [DecidableEq V] in
lemma count_assignments (r : ℕ) :
    #(assignments V r) = (Fintype.card V).choose r * 2^r := by
  rw [assignments,card_sigma]
  refine (sum_congr rfl (g := fun _ => 2^r) ?_).trans ?_
  · intro T h
    rw [card_powerset,(mem_powersetCard.mp h).2]
  · simp

lemma forbidden_bound {r : ℕ} {a : Assignment V} (ha : a ∈ assignments V r) :
    (#(pairs univ \ forbidden a) : ℝ) ≤
      ((Fintype.card V).choose 2 : ℝ) - ((r:ℝ)^2/4 - r/2) := by
  obtain ⟨ht,hs⟩ := mem_sigma.mp ha
  have sub := mem_powerset.mp hs
  have sz := card_sdiff_add_card_eq_card sub
  rw [(mem_powersetCard.mp ht).2] at sz
  have hsz : (#(a.1 \ a.2) : ℝ) + #a.2 = r := by exact_mod_cast sz
  have hd : Disjoint (pairs a.2) (pairs (a.1 \ a.2)) := by
    apply Finset.disjoint_left.mpr
    intro e h h'
    induction e using Sym2.ind with
    | _ x y => exact (mem_sdiff.mp (mem_pairs.mp h').1).2 (mem_pairs.mp h).1
  have hu (T : Finset V) : pairs T ⊆ pairs univ := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact mem_pairs.mpr ⟨mem_univ _,mem_univ _,(mem_pairs.mp he).2.2⟩
  have h : forbidden a ⊆ pairs univ := union_subset (hu _) (hu _)
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),forbidden,card_union_of_disjoint hd]
  simp only [pairs,Sym2.card_image_offDiag,card_univ,Nat.cast_add,Nat.cast_choose_two]
  rw [← hsz]
  nlinarith [sq_nonneg ((#(a.1 \ a.2) : ℝ) - #a.2)]

lemma no_assignment {r : ℕ} {E : Finset (Sym2 V)}
    (h : ∀ a ∈ assignments V r, ¬ Disjoint E (forbidden a))
    (S : Finset V) (c : V → Fin 2)
    (hc : ∀ x y, s(x,y) ∈ E → x ∉ S → y ∉ S → c x ≠ c y) :
    Fintype.card V ≤ #S + r := by
  by_contra! hl
  have hr : r ≤ #(univ \ S) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨T,ht,sz⟩ := exists_subset_card_eq hr
  let A := T.filter fun x => c x = 0
  apply h ⟨T,A⟩ (mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,
    mem_powerset.mpr (filter_subset _ _)⟩)
  apply Finset.disjoint_left.mpr
  intro e he hf
  induction e using Sym2.ind with
  | _ x y =>
    have hn (z) (hz : z ∈ T) := (mem_sdiff.mp (ht hz)).2
    rcases mem_union.mp hf with ha|hb
    · obtain ⟨hx,hy,_⟩ := mem_pairs.mp ha
      obtain ⟨tx,cx⟩ := mem_filter.mp hx
      obtain ⟨ty,cy⟩ := mem_filter.mp hy
      exact hc x y he (hn x tx) (hn y ty) (cx.trans cy.symm)
    · obtain ⟨hx,hy,_⟩ := mem_pairs.mp hb
      obtain ⟨tx,ax⟩ := mem_sdiff.mp hx
      obtain ⟨ty,ay⟩ := mem_sdiff.mp hy
      have cx : c x ≠ 0 := fun h => ax (mem_filter.mpr ⟨tx,h⟩)
      have cy : c y ≠ 0 := fun h => ay (mem_filter.mpr ⟨ty,h⟩)
      exact hc x y he (hn x tx) (hn y ty) (by omega)

def short (E : Finset (Sym2 V)) (i : ℕ) := (codes V i).filter fun S => S ⊆ E

lemma trim [Nonempty V] {r k : ℕ} {E : Finset (Sym2 V)} (hu : E ⊆ pairs univ)
    (ha : ∀ a ∈ assignments V r, ¬ Disjoint E (forbidden a))
    {C : ℝ} (hc : ∑ i ∈ range k, (#(short E i) : ℝ) ≤ C) :
    ∃ F ⊆ E, Sparse F k ∧ Hard (fromEdgeSet (F : Set (Sym2 V)))
      ((Fintype.card V:ℝ) - r - C) := by
  let pick (F : Finset (Sym2 V)) := if h : F.Nonempty then h.choose.out.1 else Classical.arbitrary V
  let R := (range k).biUnion fun i => (short E i).image pick
  have hr : (#R : ℝ) ≤ C := by
    refine le_trans ?_ hc
    have h : #R ≤ ∑ i ∈ range k, #(short E i) :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    exact_mod_cast h
  let F := E.filter fun e => ∀ a ∈ e, a ∉ R
  have sub : F ⊆ E := filter_subset _ _
  refine ⟨F,sub,?_,?_⟩
  · intro i hi S hs hsf
    have hb : S ∈ short E i := mem_filter.mpr ⟨hs,hsf.trans sub⟩
    have hn := (mem_filter.mp hs).2.2
    have hp : pick S ∈ R := mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image_of_mem _ hb⟩
    rw [show pick S = hn.choose.out.1 by simp [pick,hn]] at hp
    exact (mem_filter.mp (hsf hn.choose_spec)).2 _ (Sym2.out_fst_mem _) hp
  · intro S c hcol
    have h := no_assignment ha (R ∪ S) c (by
      intro a b hab h₁ h₂
      simp only [mem_union, not_or] at h₁ h₂
      have ne := (mem_pairs.mp (hu hab)).2.2
      exact hcol a b ((fromEdgeSet_adj _).mpr ⟨mem_filter.mpr ⟨hab,
        Sym2.forall_mem_pair.mpr ⟨h₁.1,h₂.1⟩⟩,ne⟩) h₁.2 h₂.2)
    have hh : (Fintype.card V : ℝ) ≤ #R + (#S:ℝ) + r := by
      exact_mod_cast h.trans (Nat.add_le_add_right (card_union_le R S) r)
    linarith

end MasterThesis.LowerBound.Fixed
