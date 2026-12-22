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

omit [Fintype V] in
def volume (G : SimpleGraph V) (U : Finset V) := ∑ x ∈ U, #(row G U x)

def extra (G : SimpleGraph V) (A U : Finset V) (m n : ℕ) :=
  ∑ x ∈ U, (m^2 * #(row G Aᶜ x) + surcharge G A n - m^2 * #(row G A x))

lemma extra_selected (G : SimpleGraph V) (A : Finset V) (m n : ℕ) :
    extra G A (selected G A m n) m n = 0 := by
  apply sum_eq_zero
  exact fun _ hx => Nat.sub_eq_zero_of_le (mem_filter.mp hx).2.le

lemma grouped_cut (G : SimpleGraph V) (A U : Finset V) (m n : ℕ)
    (start : selected G A m n ⊆ U) (stop : U ⊆ fringe G A) :
    ∃ r : ℕ, Cut G (↑(A ∪ U) : Set V) r ∧
      m^2*r + surcharge G A n * #U + m^2*volume G U ≤ score G A m n + extra G A U m n := by
  let B := fringe G A
  let P (x : V) := if x ∈ U then (row G (Aᶜ \ U) x).image (fun y => (x,y))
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
    refine ⟨x,stop xu,?_⟩
    rw [show P x = _ from ite_eq_left xu]
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr ya,yu⟩,e⟩,rfl⟩
  have filt : B.filter (fun x => x ∈ U) = U := by
    ext x
    rw [mem_filter]
    exact and_iff_right_of_imp (fun hx => stop hx)
  have fee : surcharge G A n * #U = ∑ x ∈ U, surcharge G A n := by
    rw [sum_const,smul_eq_mul,mul_comm]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (card_biUnion_le (s:=B) (t:=P))) _) _)
  rw [fee,volume,score,extra,mul_sum,mul_sum]
  conv_lhs =>
    arg 1; arg 2; rw [← filt,sum_filter]
  conv_lhs =>
    arg 2; rw [← filt,sum_filter]
  conv_rhs =>
    arg 2; rw [← filt,sum_filter]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases h : x ∈ U
  · simp only [P,ite_eq_left h]
    have eq : row G (Aᶜ \ U) x = row G Aᶜ x \ row G U x := by
      ext y
      simp only [row,mem_filter,mem_sdiff]
      tauto
    have sub : row G U x ⊆ row G Aᶜ x := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp (stop (mem_filter.mp hy).1)).1,(mem_filter.mp hy).2⟩
    have ct : #((row G (Aᶜ \ U) x).image (fun y => (x,y))) + #(row G U x) ≤ #(row G Aᶜ x) := by
      apply (Nat.add_le_add_right card_image_le _).trans
      rw [eq,card_sdiff_add_card_eq_card sub]
    have := Nat.mul_le_mul_left (m^2) ct
    rw [mul_add] at this
    rw [filt]
    omega
  have le : m^2 * #(row G A x) ≤ m^2 * #(row G Aᶜ x) + surcharge G A n :=
    not_lt.mp fun lt => h (start (mem_filter.mpr ⟨hx,lt⟩))
  simp only [P,ite_eq_right h,min_eq_left le,add_zero]
  exact Nat.mul_le_mul_left _ card_image_le

lemma score_cut (G : SimpleGraph V) (A : Finset V) (m n : ℕ) :
    let U := selected G A m n
    ∃ r : ℕ, Cut G (↑(A ∪ U) : Set V) r ∧ m^2*r + surcharge G A n * #U ≤ score G A m n := by
  intro U
  obtain ⟨r,cut,paid⟩ := grouped_cut G A U m n (Subset.rfl) (filter_subset _ _)
  rw [extra_selected,add_zero] at paid
  exact ⟨r,cut,by omega⟩

def saved (G : SimpleGraph V) (A U : Finset V) (n : ℕ) :=
  (surcharge G A n + 2*n - 2*(2*#A+#U))*#U

def Affordable (G : SimpleGraph V) (A U : Finset V) (m n : ℕ) :=
  score G A m n + extra G A U m n ≤ 2*#A*(n-#A) + saved G A U n + m^2*volume G U

lemma affordable_cut (G : SimpleGraph V) (A U : Finset V) (m n : ℕ)
    (hn : Fintype.card V ≤ n) (start : selected G A m n ⊆ U) (stop : U ⊆ fringe G A)
    (le : Affordable G A U m n) :
    let S : Set V := ↑(A ∪ U)
    ∃ r, Cut G S r ∧ (m:ℝ)^2*r ≤ 2*(Fintype.card ↥S:ℝ)*(n-Fintype.card ↥S) := by
  intro S
  obtain ⟨r,cut,paid⟩ := grouped_cut G A U m n start stop
  have dis : Disjoint A U := by
    exact disjoint_left.mpr fun x ha hu => mem_compl.mp
      (mem_filter.mp (stop hu)).1 ha
  have size : Fintype.card ↥S = #A + #U := by
    exact (Fintype.card_coe (A ∪ U)).trans (card_union_of_disjoint dis)
  have bound : #U ≤ #(fringe G A) := card_le_card stop
  have offset : 2*(2*#A+#U) ≤ surcharge G A n + 2*n := by unfold surcharge; omega
  have refund : saved G A U n + 2*(2*#A+#U)*#U = (surcharge G A n + 2*n)*#U := by
    unfold saved
    rw [← add_mul,Nat.sub_add_cancel offset]
  have side : #A ≤ n := (card_le_univ _).trans hn
  have eq := Nat.sub_add_cancel side
  have num : m^2*r + 2*(#A+#U)*(#A+#U) ≤ 2*(#A+#U)*n := by
    linarith only [paid.trans le,refund,
      congrArg (fun z => 2*#A*z) eq]
  refine ⟨r,cut,?_⟩
  rw [size,mul_sub,le_sub_iff_add_le]
  exact_mod_cast num

lemma selected_cut (G : SimpleGraph V) (A : Finset V)
    (hn : Fintype.card V ≤ n) (le : score G A m n ≤ 2*#A*(n-#A)) :
    let S : Set V := ↑(A ∪ selected G A m n)
    ∃ r, Cut G S r ∧ (m:ℝ)^2*r ≤ 2*(Fintype.card ↥S:ℝ)*(n-Fintype.card ↥S) := by
  apply affordable_cut G A _ m n hn Subset.rfl (filter_subset _ _)
  unfold Affordable
  rw [extra_selected]
  omega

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
