module
public import ChapterTwo.Cubic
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

/-- A sign specifies equal (0) or different (1) endpoint colors. -/
def label (c : V → Fin 2) (e : Sym2 V) : Fin 2 :=
  if c e.out.1 = c e.out.2 then 0 else 1

def faults (E : Finset (Sym2 V)) (σ : E → Fin 2) (c : V → Fin 2) :=
  univ.filter fun e : E => label c e.val ≠ σ e

def Resistant (E : Finset (Sym2 V)) (σ : E → Fin 2) (r : ℝ) :=
  ∀ c : V → Fin 2, r ≤ (#(faults E σ c) : ℝ)

omit [Fintype V] in
lemma weight_base (k : ℕ) (E : Finset (Sym2 V)) (c : V → Fin 2) :
    ∑ σ : E → Fin 2, k^(#E - #(faults E σ c)) = (k+1)^#E := by
  let f (e : E) (x : Fin 2) : ℕ := if label c e.val ≠ x then 1 else k
  have hs (e : E) : ∑ x, f e x = (k+1) := by
    rw [Fin.sum_univ_two]
    have : label c e.val = 0 ∨ label c e.val = 1 := by omega
    rcases this with h|h <;> simp [f,h,add_comm]
  calc
    _ = ∑ σ : E → Fin 2, ∏ e, f e (σ e) := by
      refine sum_congr rfl fun σ _ => ?_
      have h := card_filter_add_card_filter_not (s:=(univ : Finset E))
        (fun e => label c e.val ≠ σ e)
      rw [card_univ,Fintype.card_coe] at h
      unfold f faults
      rw [prod_ite,prod_const_one,one_mul,prod_const]
      congr 1
      omega
    _ = _ := by rw [← Fintype.prod_sum f]; simp [hs]

omit [Fintype V] in
lemma weight (E : Finset (Sym2 V)) (c : V → Fin 2) :
    ∑ σ : E → Fin 2, (15:ℕ)^(#E - #(faults E σ c)) = 16^#E :=
  weight_base 15 E c

set_option exponentiation.threshold 7500 in
theorem signing (E : Finset (Sym2 V)) (m : ℕ) (hm : 0 < m)
    (hv : Fintype.card V = 5000*m) (he : #E ≤ 7500*m) :
    ∃ σ : E → Fin 2, ∀ c : V → Fin 2, #E ≤ #(faults E σ c) + 7039*m := by
  have bound : (2:ℕ)^(5000*m)*8^#E < 15^(7039*m) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 8) he)) ?_
    rw [pow_mul,pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) hm.ne'
  let Z (σ : E → Fin 2) := ∑ c : V → Fin 2, (15:ℕ)^(#E - #(faults E σ c))
  have sumZ : ∑ σ, Z σ = 2^(5000*m)*16^#E := by
    unfold Z
    rw [sum_comm]
    simp [weight,hv]
  by_contra! bad
  have h : ∑ _ : E → Fin 2, (15:ℕ)^(7039*m) ≤ ∑ σ, Z σ := by
    refine sum_le_sum fun σ _ => ?_
    obtain ⟨c,hc⟩ := bad σ
    refine le_trans ?_ (single_le_sum (s:=univ)
      (f:=fun c => (15:ℕ)^(#E - #(faults E σ c))) (fun _ _ => Nat.zero_le _) (mem_univ c))
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [sumZ,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    smul_eq_mul,show 16 = 8*2 by decide,mul_pow,← mul_assoc,mul_comm (2^#E)] at h
  exact (Nat.mul_lt_mul_of_pos_right bound (by positivity : 0 < 2^#E)).not_ge h

omit [Fintype V] in
lemma chooseColor {E : Finset (Sym2 V)} (h : Chain.Proper E)
    (σ : E → Fin 2) (c : V → Fin 2) (x : V) (hs : #(univ.filter fun e : E => x ∈ e.val) ≤ 3) :
    ∃ c' : V → Fin 2, (∀ y, y ≠ x → c' y = c y) ∧
      #((faults E σ c').filter fun e => x ∈ e.val) ≤ 1 := by
  let set (b : Fin 2) (y : V) := if y = x then b else c y
  let A (b : Fin 2) := (faults E σ (set b)).filter fun e => x ∈ e.val
  have hd : Disjoint (A 0) (A 1) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    have h₀ := (mem_filter.mp (mem_filter.mp he).1).2
    have h₁ := (mem_filter.mp (mem_filter.mp hf).1).2
    have hx := (mem_filter.mp he).2
    have ne : e.val.out.1 ≠ e.val.out.2 := by
      intro eq
      apply h e
      conv => arg 1; rw [← Sym2.mk_fst_out_snd_out e.val]
      exact eq
    rw [← Sym2.mk_fst_out_snd_out e.val] at hx
    simp only [label,set] at h₀ h₁
    rcases Sym2.mem_iff'.mp hx with rfl|rfl
    · simp only [ite_true,ite_eq_right ne.symm] at h₀ h₁
      split at h₀ <;> split at h₁ <;> omega
    · simp only [ite_true,ite_eq_right ne] at h₀ h₁
      split at h₀ <;> split at h₁ <;> omega
  have sub : A 0 ∪ A 1 ⊆ univ.filter fun e : E => x ∈ e.val := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp he).elim
      (fun he => (mem_filter.mp he).2) (fun he => (mem_filter.mp he).2)⟩
  have hb := (card_le_card sub).trans hs
  rw [card_union_of_disjoint hd] at hb
  obtain ⟨b,hb⟩ : ∃ b, #(A b) ≤ 1 := by
    by_cases h0 : #(A 0) ≤ 1
    · exact ⟨0,h0⟩
    · exact ⟨1,by omega⟩
  exact ⟨set b,fun y hy => by simp [set,hy],hb⟩

lemma incident (hg : Subcubic G) (x : V) :
    #(univ.filter fun e : G.edgeFinset => x ∈ e.val) ≤ 3 := by
  apply le_trans _ (hg x)
  rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter]
  apply card_le_card_of_injOn Subtype.val
  · intro a ha
    exact mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq

lemma proper (G : SimpleGraph V) : Chain.Proper G.edgeFinset :=
  fun e => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp e.property)

/-- Original vertices in T can be restored one by one. Each restoration
costs at most one additional fault, even with arbitrary edge signs. -/
lemma restore (hg : Subcubic G) (σ : G.edgeFinset → Fin 2)
    (T : Finset V) (B : Finset G.edgeFinset) (c : V → Fin 2)
    (hc : ∀ e ∈ faults G.edgeFinset σ c, e ∈ B ∨ ∃ v ∈ T, v ∈ e.val) :
    ∃ f, #(faults G.edgeFinset σ f) ≤ #B + #T := by
  induction T using Finset.induction_on generalizing B c with
  | empty =>
    refine ⟨c,?_⟩
    simp only [notMem_empty,false_and,exists_false,or_false] at hc
    simpa using card_le_card (show faults G.edgeFinset σ c ⊆ B from fun e he => hc e he)
  | @insert x T hx ih =>
    obtain ⟨c',eq,le⟩ := chooseColor (proper G) σ c x (incident hg x)
    let A := (faults G.edgeFinset σ c').filter fun e => x ∈ e.val
    have step : ∀ e ∈ faults G.edgeFinset σ c', e ∈ B ∪ A ∨ ∃ v ∈ T, v ∈ e.val := by
      intro e he
      by_cases h : x ∈ e.val
      · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨he,h⟩))
      have h₁ : e.val.out.1 ≠ x := fun hh => h (hh ▸ Sym2.out_fst_mem e.val)
      have h₂ : e.val.out.2 ≠ x := fun hh => h (hh ▸ Sym2.out_snd_mem e.val)
      have hf : e ∈ faults G.edgeFinset σ c := by
        have hh := (mem_filter.mp he).2
        unfold label at hh
        rw [eq _ h₁,eq _ h₂] at hh
        exact mem_filter.mpr ⟨mem_univ _,hh⟩
      rcases hc e hf with hb | ⟨v,hv,hve⟩
      · exact Or.inl (mem_union_left _ hb)
      rcases mem_insert.mp hv with rfl|ht
      · exact (h hve).elim
      exact Or.inr ⟨v,ht,hve⟩
    obtain ⟨f,hf⟩ := ih (B ∪ A) c' step
    refine ⟨f,?_⟩
    rw [card_insert_of_notMem hx]
    have := card_union_le B A
    change #A ≤ 1 at le
    omega

end MasterThesis.LowerBound.Cubic
