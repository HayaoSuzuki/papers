module
public import ChapterTwo.CyclePatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k m n : ℕ} {C : ℤ → V}

def fringe (G : SimpleGraph V) (A : Finset V) := Aᶜ.filter (Contact G A)

def surcharge (G : SimpleGraph V) (A : Finset V) (n : ℕ) :=
  2*(2*#A + #(fringe G A) - n)

def selected (G : SimpleGraph V) (A : Finset V) (m n : ℕ) :=
  (fringe G A).filter fun x =>
    m^2 * #(row G Aᶜ x) + surcharge G A n < m^2 * #(row G A x)

def score (G : SimpleGraph V) (A : Finset V) (m n : ℕ) :=
  ∑ x ∈ fringe G A, min (m^2 * #(row G A x)) (m^2 * #(row G Aᶜ x) + surcharge G A n)

lemma selected_side (G : SimpleGraph V) (C : ℤ → V) (m n : ℕ) :
    let A := band G C m 1
    Side G m C (↑(A ∪ selected G A m n) : Set V) := by
  intro A
  refine ⟨fun x hx => mem_union_left _ hx,?_⟩
  intro x hx out
  have hx' := (mem_union.mp hx).resolve_left out
  exact (mem_filter.mp (mem_filter.mp hx').1).2

lemma score_cut (G : SimpleGraph V) (A : Finset V) (m n : ℕ) :
    let U := selected G A m n
    ∃ r : ℕ, Cut G (↑(A ∪ U) : Set V) r ∧ m^2*r + surcharge G A n * #U ≤ score G A m n := by
  intro U
  let B := fringe G A
  let P (x : V) := if x ∈ U then (row G Aᶜ x).image (fun y => (x,y))
    else (row G A x).image (fun y => (y,x))
  let F := B.biUnion P
  refine ⟨#F,⟨F,le_rfl,?_⟩,?_⟩
  · intro x y e hx hy
    change x ∈ A ∪ U at hx
    change y ∉ A ∪ U at hy
    have ya : y ∉ A := fun h => hy (mem_union_left _ h)
    have yu : y ∉ U := fun h => hy (mem_union_right _ h)
    rcases mem_union.mp hx with xa|xu
    · have yb : y ∈ B := mem_filter.mpr ⟨mem_compl.mpr ya,⟨x,xa,e.symm⟩⟩
      apply mem_biUnion.mpr
      refine ⟨y,yb,?_⟩
      rw [show P y = _ from ite_eq_right yu]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xa,e.symm⟩,rfl⟩
    apply mem_biUnion.mpr
    refine ⟨x,(mem_filter.mp xu).1,?_⟩
    rw [show P x = _ from ite_eq_left xu]
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_compl.mpr ya,e⟩,rfl⟩
  have fee : surcharge G A n * #U = ∑ x ∈ B, if x ∈ U then surcharge G A n else 0 := by
    have filt : B.filter (fun x => x ∈ U) = U := by
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hx => (mem_filter.mp hx).1)
    rw [← sum_filter,filt,sum_const,smul_eq_mul,mul_comm]
  rw [fee]
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_biUnion_le (s:=B) (t:=P))) _)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have sel : x ∈ U ↔ m^2 * #(row G Aᶜ x) + surcharge G A n < m^2 * #(row G A x) :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hx,h⟩⟩
  by_cases h : x ∈ U
  · simp only [P,ite_eq_left h,min_eq_right (sel.mp h).le]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ card_image_le) _
  have le := not_lt.mp (mt sel.mpr h)
  simp only [P,ite_eq_right h,min_eq_left le,add_zero]
  exact Nat.mul_le_mul_left _ card_image_le

lemma selected_cut (G : SimpleGraph V) (A : Finset V)
    (hn : Fintype.card V ≤ n) (le : score G A m n ≤ 2*#A*(n-#A)) :
    let S : Set V := ↑(A ∪ selected G A m n)
    ∃ r, Cut G S r ∧ (m:ℝ)^2*r ≤ 2*(Fintype.card ↥S:ℝ)*(n-Fintype.card ↥S) := by
  intro S
  let U := selected G A m n
  obtain ⟨r,cut,paid⟩ := score_cut G A m n
  have dis : Disjoint A U := by
    exact disjoint_left.mpr fun x ha hu => mem_compl.mp
      (mem_filter.mp (mem_filter.mp hu).1).1 ha
  have size : Fintype.card ↥S = #A + #U := by
    exact (Fintype.card_coe (A ∪ U)).trans (card_union_of_disjoint dis)
  have bound : #U ≤ #(fringe G A) := card_le_card (filter_subset _ _)
  have offset : 2*(2*#A+#U) ≤ surcharge G A n + 2*n := by unfold surcharge; omega
  have side : #A ≤ n := (card_le_univ _).trans hn
  have eq := Nat.sub_add_cancel side
  have num : m^2*r + 2*(#A+#U)*(#A+#U) ≤ 2*(#A+#U)*n := by
    linarith only [paid.trans le,Nat.mul_le_mul_left (#U) offset,
      congrArg (fun z => 2*#A*z) eq]
  refine ⟨r,cut,?_⟩
  rw [size,mul_sub,le_sub_iff_add_le]
  exact_mod_cast num

theorem forced_score (h : Circuit G (2*k+1) C) (hg : OddGirthAtLeast G (2*k+1))
    (hm : 41 ≤ 2*k+1) (he : Expands G k n) (hn : Fintype.card V ≤ n)
    (few : 10*(2*k+1)*leftOver G C (2*k+1) 1 ≤ 13*Fintype.card V) :
    let A := band G C (2*k+1) 1
    2*#A*(n-#A) < score G A (2*k+1) n := by
  intro A
  by_contra! le
  obtain ⟨r,cut,lim⟩ := selected_cut G A hn le
  apply (forced_cut h hg hm he few (selected_side G C _ _) cut).not_ge
  convert lim using 1
  congr 5 <;> apply Subsingleton.elim

theorem local_split (hm : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : DenseInput k)
    (test : ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W), (H ↪g G) →
      (∃ v, (6*k-1)*H.degree v ≤ 4*Fintype.card W) →
      (∃ v, ¬Fast H v k (Fintype.card V)) ∨
      ∃ D : ℤ → W, Circuit H (2*k+1) D ∧
        10*(2*k+1)*leftOver H D (2*k+1) 1 ≤ 13*Fintype.card W ∧
        let A := band H D (2*k+1) 1
        score H A (2*k+1) (Fintype.card V) ≤ 2*#A*(Fintype.card V-#A)) : Sharp G k := by
  by_contra bad
  unfold Sharp budget at bad
  rw [div_pow,sq (Fintype.card V:ℝ)] at bad
  obtain ⟨W,i,H,ne,⟨e⟩,hh,fail,he⟩ := linear_witness hg le_rfl bad
  by_cases small : ∃ v, (6*k-1)*H.degree v ≤ 4*Fintype.card W
  · rcases test H e small with ⟨v,no⟩|⟨D,h,few,le⟩
    · exact no (expand_fast he hh v)
    exact (forced_score h hh hm he (Fintype.card_le_of_injective e e.injective) few).not_ge le
  push Not at small
  obtain ⟨f,valid⟩ := hd H hh small
  exact fail (mapped (by omega) valid)

end MasterThesis.Layers.Bridge.Rim
