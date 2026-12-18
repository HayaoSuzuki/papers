module
import Mathlib.Tactic.LinearCombination
public import ChapterTwo.Section2_2.«2_4»
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.Layers
open SimpleGraph Finset Real Filter
open scoped Classical

universe u

/-- The loss n² - y² accounts for removing a ball of order n-y. -/
lemma angular_product (n y u v : ℝ) :
    (n*cos (u-v) - y)*(y - n*cos (u+v)) ≤ (n^2-y^2)*sin v^2 := by
  have h : (n^2-y^2)*sin v^2 - (n*cos (u-v) - y)*(y - n*cos (u+v)) =
      (n*cos u - y*cos v)^2 := by
    rw [cos_sub,cos_add]
    linear_combination (-(n^2 * sin v^2)) * sin_sq_add_cos_sq u -
      (y^2 - n^2 * cos u^2) * sin_sq_add_cos_sq v
  linarith only [h,sq_nonneg (n*cos u - y*cos v)]

lemma angle_layer (b : ℕ → ℝ) {n : ℝ} (hn : 0 < n) {t : ℕ} (ht : 0 < t)
    (mono : Monotone b) (h0 : b 0 = 0) (hmax : ∀ i, b i ≤ n) :
    ∃ i < t, (b (i+1)-b i)*(b (i+2)-b (i+1)) ≤
      (n^2-(n-b (i+1))^2) * (π/(2*t))^2 := by
  let θ (i : ℕ) := arccos ((n-b i)/n)
  have hp (i : ℕ) : 0 ≤ b i := h0 ▸ mono (Nat.zero_le i)
  have hm : Monotone θ := fun _ _ h => arccos_le_arccos
    (div_le_div_of_nonneg_right (sub_le_sub_left (mono h) _) hn.le)
  have hu (i : ℕ) : θ i ≤ π/2 :=
    arccos_le_pi_div_two.mpr (div_nonneg (sub_nonneg.mpr (hmax i)) hn.le)
  have hc (i : ℕ) : n*cos (θ i) = n-b i := by
    unfold θ
    rw [
        cos_arccos ((le_div_iff₀ hn).mpr (by linarith [hmax i]))
          ((div_le_iff₀ hn).mpr (by linarith [hp i]))]
    field_simp
  let f (i : ℕ) := θ (i+1) + θ i
  have hsum : ∑ i ∈ range t, (f (i+1)-f i) ≤ π := by
    rw [sum_range_sub]
    unfold f
    linarith [hu t,hu (t+1),show 0 ≤ θ 0 from arccos_nonneg _,
      show 0 ≤ θ 1 from arccos_nonneg _]
  have ex : ∃ i < t, f (i+1)-f i ≤ π/t := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty (show (range t).Nonempty from ⟨0,mem_range.mpr ht⟩)
      (fun i hi => h i (mem_range.mp hi))
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)] at hh
    exact hsum.not_gt hh
  obtain ⟨i,hi,h⟩ := ex
  let u := (θ (i+2)+θ i)/2
  let v := (θ (i+2)-θ i)/2
  have hv : v ≤ π/(2*t) := by
    rw [mul_comm (2:ℝ),← div_div]
    unfold v
    unfold f at h
    linarith
  have hv' : 0 ≤ v := div_nonneg (sub_nonneg.mpr (hm (by omega))) (by norm_num)
  have ha := angular_product n (n-b (i+1)) u v
  rw [show u-v = θ i by unfold u v; ring,show u+v = θ (i+2) by unfold u v; ring,
    hc,hc,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left] at ha
  refine ⟨i,hi,ha.trans (mul_le_mul_of_nonneg_left
    (sin_sq_le_sq.trans (pow_le_pow_left₀ hv' hv 2)) ?_)⟩
  exact sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr (hmax _))
    (sub_le_self _ (hp _)) _)

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
lemma flip (S : Set V) (s : (G.induce S).Coloring (Fin 2)) (c : ↥(Sᶜ : Set V) → Fin 2)
    (F : Finset (V × V))
    (hc : ∀ a b, G.Adj a b → a ∈ S → b ∉ S → (a,b) ∈ F) :
    ∃ (f : V → Fin 2) (T : Finset (V × V)), 2*#T ≤ #F ∧
      (∀ a b, G.Adj a b → a ∈ S → b ∈ S → f a ≠ f b) ∧
      (∀ a b, G.Adj a b → a ∈ S → b ∉ S → f a = f b → (a,b) ∈ T) ∧
      ∀ a b : ↥(Sᶜ : Set V), f a.val = f b.val → c a = c b := by
  let g (a : V) := if ha : a ∈ S then s ⟨a,ha⟩ else c ⟨a,ha⟩
  let P (p : V × V) := g p.1 = g p.2
  have count := card_filter_add_card_filter_not (s:=F) P
  by_cases small : 2 * #(F.filter P) ≤ #F
  · refine ⟨g,F.filter P,small,?_,?_,?_⟩
    · intro a b h ha hb
      simp only [g,dite_eq_left ha,dite_eq_left hb]
      exact s.valid (induce_adj.mpr h)
    · intro a b h ha hb he
      exact mem_filter.mpr ⟨hc a b h ha hb,he⟩
    · intro a b he
      simpa only [g,dite_eq_right (show a.val ∉ S from a.property),
        dite_eq_right (show b.val ∉ S from b.property)] using he
  · let f (a : V) := if a ∈ S then g a else (1:Fin 2) - g a
    refine ⟨f,F.filter (fun p => ¬ P p),by omega,?_,?_,?_⟩
    · intro a b h ha hb
      simp only [f,g,ite_eq_left ha,ite_eq_left hb,dite_eq_left ha,dite_eq_left hb]
      exact s.valid (induce_adj.mpr h)
    · intro a b h ha hb he
      refine mem_filter.mpr ⟨hc a b h ha hb,?_⟩
      simp only [f,ite_eq_left ha,ite_eq_right hb] at he
      change g a ≠ g b
      intro h'
      rw [h'] at he
      have : g b = 0 ∨ g b = 1 := by omega
      rcases this with h0|h0 <;> simp [h0] at he
    · intro a b he
      have ha : a.val ∉ S := a.property
      have hb : b.val ∉ S := b.property
      simpa [f,g,ha,hb] using he

/-- Compare the cut cost with the decrease in the square of the remaining order. -/
theorem quadratic_cut {t : ℕ} (hg : OddGirthAtLeast G (2*t+1)) (ht : 0 < t) :
    Covered G true (((Fintype.card V:ℝ)^2 * (π/(2*t))^2)/2) := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    subst n
    cases isEmpty_or_nonempty V with
    | inl h => exact ⟨fun _ => 0,∅,by simp,fun a => isEmptyElim a⟩
    | inr h =>
      obtain ⟨v⟩ := h
      have : Nonempty V := ⟨v⟩
      have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      obtain ⟨i,hi,hcut⟩ := angle_layer (size G v) hp ht (size_mono v) (size_zero v)
        (fun _ => Nat.cast_le.mpr (card_le_univ _))
      rw [size_step,size_step,ball_card] at hcut
      let S := distanceBall G v i
      have hv : v ∈ S := ⟨Reachable.refl _,by simp⟩
      have lt : Fintype.card ↥(Sᶜ : Set V) < Fintype.card V :=
        Fintype.card_subtype_lt (x:=v) (by exact not_not.mpr hv)
      have gs : OddGirthAtLeast (G.induce Sᶜ) (2*t+1) := by
        intro a w hc ho
        let e : SimpleGraph.Embedding (G.induce Sᶜ) G := SimpleGraph.Embedding.induce _
        have hlen := Walk.length_map e.toHom w
        exact hlen ▸ hg _ (w.map e.toHom) (hc.map e.injective) (by rwa [hlen])
      obtain ⟨c,D,hD,hc⟩ := ih _ lt gs rfl
      obtain ⟨s⟩ := inside hg hi v
      obtain ⟨F,hF,hcross⟩ := costCut (G:=G) true v i
      obtain ⟨f,T,hT,hinside,hout,hrest⟩ := flip (G:=G) S s c F hcross
      let lift : (↥(Sᶜ : Set V) × ↥(Sᶜ : Set V)) → V × V := fun p => (p.1.val,p.2.val)
      refine ⟨f,T ∪ D.image lift,?_,?_⟩
      · have h1 := (card_union_le T (D.image lift)).trans (Nat.add_le_add_left card_image_le _)
        apply le_trans (Nat.cast_le.mpr h1)
        rw [Nat.cast_add]
        have hco : (Fintype.card ↥(Sᶜ : Set V) : ℝ) = Fintype.card V - (Fintype.card ↥S:ℝ) := by
          have hh : Fintype.card ↥(Sᶜ : Set V) = Fintype.card V - Fintype.card ↥S :=
            Fintype.card_subtype_compl (fun a => a ∈ S)
          rw [hh,Nat.cast_sub (Fintype.card_subtype_le _)]
        rw [hco] at hD
        have ht' : 2*(#T:ℝ) ≤ #F := by exact_mod_cast hT
        have hh := hF.trans hcut
        unfold S at hD
        linarith only [ht',hh,hD]
      intro a b e he
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · exact (hinside a b e ha hb he).elim
      · exact Or.inl (mem_union_left _ (hout a b e ha hb he))
      · exact Or.inr (mem_union_left _ (hout b a e.symm hb ha he.symm))
      · rcases hc ⟨a,ha⟩ ⟨b,hb⟩ (induce_adj.mpr e) (hrest ⟨a,ha⟩ ⟨b,hb⟩ he) with h|h
        · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))
        · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))

theorem all_orders {ε : ℝ} (hp : 0 < ε)
    (hc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → Odd w.length →
      ε * Fintype.card V ≤ (w.length : ℝ)) :
    Covered G true (9*π^2/(8*ε^2)) := by
  let t := max 1 ⌈(ε * Fintype.card V - 1)/2⌉₊
  have ht : 0 < t := by unfold t; omega
  have hg : OddGirthAtLeast G (2*t+1) := by
    intro v w hw ho
    have h := hc v w hw ho
    obtain ⟨k,hk⟩ := ho
    have h3 := hw.three_le_length
    rw [hk] at h
    push_cast at h
    have hki : t ≤ k := max_le (by omega) (Nat.ceil_le.mpr (by linarith))
    omega
  apply (quadratic_cut hg ht).weaken
  have hl : (ε * Fintype.card V - 1)/2 ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h : (Fintype.card V:ℝ)/t ≤ 3/ε := by
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith [show (1:ℝ) ≤ t by exact_mod_cast ht]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : (0:ℝ) ≤ π^2/8) using 1 <;> ring

end MasterThesis.Layers
