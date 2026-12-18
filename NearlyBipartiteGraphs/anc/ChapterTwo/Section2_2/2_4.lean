module
public import ChapterTwo.Section2_2.«2_7»
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Layers
open Real Finset SimpleGraph

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
open scoped Classical

/-- A two-coloring with a cover of its monochromatic edges. In vertex mode
the second coordinate of each pair is unused. In edge mode pairs may
include nonedges, which can simply be discarded. -/
def Covered (G : SimpleGraph V) (edge : Bool) (cost : ℝ) : Prop :=
  ∃ (c : V → Fin 2) (F : Finset (V × V)), (#F : ℝ) ≤ cost ∧
    ∀ a b, G.Adj a b → c a = c b →
      (a, if edge then b else a) ∈ F ∨ (b, if edge then a else b) ∈ F

lemma costCut (edge : Bool) (v : V) (i : ℕ) :
    ∃ F : Finset (V × V),
      (#F : ℝ) ≤ (#(layer G v i) : ℝ) * (if edge then (#(layer G v (i+1)) : ℝ) else 1) ∧
      ∀ a b, G.Adj a b → a ∈ distanceBall G v i → b ∉ distanceBall G v i →
        (a, if edge then b else a) ∈ F := by
  cases edge
  · refine ⟨(layer G v i).image (fun a => (a,a)), ?_, ?_⟩
    · simp only [Bool.false_eq_true,↓reduceIte,mul_one]
      exact Nat.cast_le.mpr card_image_le
    · intro a b e ha hb
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha.1,(boundaryEdge ha hb e).1⟩,rfl⟩
  · refine ⟨layer G v i ×ˢ layer G v (i+1),by simp,?_⟩
    intro a b e ha hb
    obtain ⟨u,w⟩ := boundaryEdge ha hb e
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha.1,u⟩,
      mem_filter.mpr ⟨mem_univ _,ha.1.trans e.reachable,w⟩⟩

lemma ball_card (v : V) (i : ℕ) :
    size G v (i+1) = (Fintype.card ↥(distanceBall G v i) : ℝ) := by
  have he : innerSet G v (i+1) = univ.filter (fun a => a ∈ distanceBall G v i) := by
    ext a
    simp only [innerSet,mem_filter,mem_univ,true_and,Nat.lt_succ_iff]
    rfl
  rw [size,he,← Fintype.card_subtype]

theorem peelingSum (edge : Bool) (t N : ℕ)
    (C : ∀ {W : Type u} [Fintype W], SimpleGraph W → W → ℝ)
    (mono : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (S : Set W) [Fintype S] (v : S),
      C (H.induce S) v ≤ C H v.val)
    (cut : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W), Fintype.card W ≤ N →
      ∀ v : W, ∃ i < t, (#(layer H v i) : ℝ) *
        (if edge then (#(layer H v (i+1)) : ℝ) else 1) ≤
          ∑ x : ↥(distanceBall H v i), C H x.val)
    (hg : OddGirthAtLeast G (2*t+1)) (hV : Fintype.card V ≤ N) :
    Covered G edge (∑ x, C G x) := by
  generalize hn : Fintype.card V = n at *
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    cases isEmpty_or_nonempty V with
    | inl h =>
      subst n
      exact ⟨fun _ => 0, ∅, by simp, fun a => isEmptyElim a⟩
    | inr h =>
      obtain ⟨v⟩ := h
      subst n
      obtain ⟨i,hi,hcost⟩ := cut G hV v
      obtain ⟨F,hF,hcross⟩ := costCut (G:=G) edge v i
      let S := distanceBall G v i
      have hv : v ∈ S := ⟨Reachable.refl _,by simp⟩
      have lt : Fintype.card ↥(Sᶜ : Set V) < Fintype.card V :=
        Fintype.card_subtype_lt (x:=v) (by exact not_not.mpr hv)
      have gs : OddGirthAtLeast (G.induce Sᶜ) (2*t+1) := by
        intro a w hc ho
        let e : SimpleGraph.Embedding (G.induce Sᶜ) G := SimpleGraph.Embedding.induce _
        have hlen := Walk.length_map e.toHom w
        exact hlen ▸ hg _ (w.map e.toHom) (hc.map e.injective) (by rwa [hlen])
      obtain ⟨c,D,hD,hc⟩ := ih _ lt gs rfl (lt.le.trans hV)
      obtain ⟨s⟩ := inside hg hi v
      let f (a : V) := if ha : a ∈ S then s ⟨a,ha⟩ else c ⟨a,ha⟩
      let lift : (↥(Sᶜ : Set V) × ↥(Sᶜ : Set V)) → V × V := fun p => (p.1.val,p.2.val)
      refine ⟨f,F ∪ D.image lift,?_,?_⟩
      · have h1 := (card_union_le F (D.image lift)).trans (Nat.add_le_add_left card_image_le _)
        apply le_trans (Nat.cast_le.mpr h1)
        rw [Nat.cast_add]
        have h2 := hF.trans hcost
        have h3 : (#D : ℝ) ≤ ∑ x : ↥(Sᶜ : Set V), C G x.val :=
          hD.trans (sum_le_sum fun x _ => mono G Sᶜ x)
        exact (add_le_add h2 h3).trans_eq
          (Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ S) (C G))
      intro a b e he
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp only [f,dite_eq_left ha,dite_eq_left hb] at he
        exact (s.valid (induce_adj.mpr e) he).elim
      · exact Or.inl (mem_union_left _ (hcross a b e ha hb))
      · exact Or.inr (mem_union_left _ (hcross b a e.symm hb ha))
      · simp only [f,dite_eq_right ha,dite_eq_right hb] at he
        rcases hc ⟨a,ha⟩ ⟨b,hb⟩ (induce_adj.mpr e) he with h|h
        · left; apply mem_union_right; apply mem_image.mpr
          exact ⟨_,h,by cases edge <;> rfl⟩
        · right; apply mem_union_right; apply mem_image.mpr
          exact ⟨_,h,by cases edge <;> rfl⟩

theorem peeling (edge : Bool) (t : ℕ) (N : ℕ) (C : ℝ)
    (cut : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W), Fintype.card W ≤ N →
      ∀ v : W, ∃ i < t, (#(layer H v i) : ℝ) *
        (if edge then (#(layer H v (i+1)) : ℝ) else 1) ≤ C * size H v (i+1))
    (hg : OddGirthAtLeast G (2*t+1)) (hV : Fintype.card V ≤ N) :
    Covered G edge (C * Fintype.card V) := by
  rw [show C * (Fintype.card V:ℝ) = ∑ _ : V, C by simp [mul_comm]]
  refine peelingSum edge t N (fun _ _ => C) (fun _ _ _ _ => le_rfl) ?_ hg hV
  intro W inst H hW v
  obtain ⟨i,hi,hh⟩ := cut H hW v
  refine ⟨i,hi,hh.trans_eq ?_⟩
  rw [ball_card,sum_const,card_univ,nsmul_eq_mul,mul_comm]

/-- Finite form of Theorem 2.4. The two choices of radius are independent. -/
theorem vertex_bound {t j : ℕ} (hg : OddGirthAtLeast G (2*t+1))
    (hj : 0 < j) (ht : j < t) (hn : j ≤ Fintype.card V) :
    Covered G false (log (Fintype.card V / (j:ℝ)) / (t-j:ℝ) * Fintype.card V) := by
  refine peeling false t (Fintype.card V) _ ?_ hg le_rfl
  intro W inst H hW v
  simpa using vertexCut (G:=H) hj ht v hn hW

theorem edge_bound {t : ℕ} (hg : OddGirthAtLeast G (2*t+1)) (ht : 0 < t) :
    Covered G true (4 * Fintype.card V / (t:ℝ)^2 * Fintype.card V) := by
  refine peeling true t (Fintype.card V) _ ?_ hg le_rfl
  intro W inst H hW v
  obtain ⟨i,hi,h⟩ := edgeCut (G:=H) ht v
  refine ⟨i,hi,h.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hW) (by norm_num)) (by positivity))
      (by unfold size; positivity)

omit [Fintype V] in
lemma Covered.weaken {e : Bool} {a b : ℝ} (h : Covered G e a) (hab : a ≤ b) :
    Covered G e b := by
  obtain ⟨c,F,hF,hc⟩ := h
  exact ⟨c,F,hF.trans hab,hc⟩

theorem edge_epsilon {t : ℕ} {ε : ℝ} (hg : OddGirthAtLeast G (2*t+1)) (ht : 0 < t)
    (hp : 0 < ε) (he : ε * Fintype.card V ≤ 2*(t:ℝ)+1) :
    Covered G true (36 / ε^2) := by
  apply (edge_bound hg ht).weaken
  have h : ε * Fintype.card V ≤ 3*(t:ℝ) := by
    linarith [show (1:ℝ) ≤ t by exact_mod_cast ht]
  have hh := pow_le_pow_left₀ (by positivity) h 2
  field_simp
  nlinarith

theorem vertex_epsilon {t : ℕ} {ε η K : ℝ} (hg : OddGirthAtLeast G (2*t+1))
    (hp : 0 < ε) (hu : ε ≤ 1) (he : ε * Fintype.card V ≤ 2*(t:ℝ)+1)
    (ha : 0 < η) (hb : η < 1/2) (hk : 2/η ≤ K) (hk' : 3/η ≤ log K) :
    Covered G false (log (K/ε) / ((1/2 - η)*ε)) := by
  let n : ℝ := Fintype.card V
  have nn : 0 ≤ n := by unfold n; positivity
  have kp : 0 < K := lt_of_lt_of_le (by positivity) hk
  have L : 3/η ≤ log (K/ε) :=
    hk'.trans (log_le_log kp (le_div_self kp.le hp hu))
  have dp : 0 < (1/2-η)*ε := mul_pos (by linarith) hp
  by_cases small : ε*n ≤ 3/η
  · refine ⟨fun _ => 0,univ.image (fun x : V => (x,x)),?_,fun a _ _ _ => Or.inl ?_⟩
    · apply le_trans (Nat.cast_le.mpr card_image_le)
      rw [card_univ,le_div_iff₀ dp]
      exact le_trans (by nlinarith [mul_nonneg ha.le (mul_nonneg hp.le nn)] :
        n * ((1/2-η)*ε) ≤ ε*n) (small.trans L)
    · exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have hn : 0 < n := by
    by_contra! h
    exact small ((mul_nonpos_of_nonneg_of_nonpos hp.le h).trans (by positivity))
  let j := ⌈η * (ε*n) / 2⌉₊
  have hj : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have jl : η * (ε*n)/2 ≤ j := Nat.le_ceil _
  have ju : (j:ℝ) < η * (ε*n)/2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have jn : j ≤ Fintype.card V := by
    apply Nat.ceil_le.mpr
    change _ ≤ n
    nlinarith [mul_le_mul_of_nonneg_right hu hn.le,
      mul_le_mul_of_nonneg_right hb.le (mul_pos hp hn).le]
  have ts : n * ((1/2-η)*ε) ≤ (t:ℝ)-j := by
    have hh := (div_lt_iff₀ ha).mp (lt_of_not_ge small)
    change ε*n ≤ _ at he
    linarith
  have jt : (j:ℝ) < t := by linarith [mul_pos hn dp]
  have q : log (n / j) ≤ log (K / ε) := by
    apply log_le_log (by positivity)
    apply le_trans _ (div_le_div_of_nonneg_right hk hp.le)
    field_simp
    linarith
  apply (vertex_bound hg hj (by exact_mod_cast jt) jn).weaken
  change log (n / j) / ((t:ℝ)-j) * n ≤ _
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) dp, mul_assoc]
  exact mul_le_mul q ts (mul_pos hn dp).le (le_trans (by positivity) L)

/-- Uniform upper bounds. K depends only on δ. The hypothesis uses the
actual cycle lengths, so it also covers graphs with no odd cycle. -/
theorem theorem_2_4 (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 1 < K ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (ε : ℝ),
    0 < ε → ε ≤ 1 →
    (∀ v : V, ∀ w : G.Walk v v, w.IsCycle → Odd w.length →
      ε * Fintype.card V ≤ (w.length : ℝ)) →
    Covered G false ((2+δ)/ε * log (K/ε)) ∧ Covered G true (36/ε^2) := by
  let η := δ/(2*(2+δ))
  have ha : 0 < η := by unfold η; positivity
  have hb : η < 1/2 := (div_lt_iff₀ (by positivity : 0 < 2*(2+δ))).mpr (by linarith)
  let K := max (2/η) (exp (3/η))
  have hk : 2/η ≤ K := le_max_left _ _
  have hk' : 3/η ≤ log K := by
    simpa using log_le_log (exp_pos (3/η)) (le_max_right (2/η) _)
  refine ⟨K,lt_of_lt_of_le ((one_lt_div ha).mpr (by linarith)) hk,?_⟩
  intro W inst H ε hp hu hc
  let t := max 1 ⌈(ε * Fintype.card W - 1)/2⌉₊
  have ht : 0 < t := by unfold t; omega
  have he : ε * Fintype.card W ≤ 2*(t:ℝ)+1 := by
    have hl : (ε * Fintype.card W - 1)/2 ≤ t :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith
  have hg : OddGirthAtLeast H (2*t+1) := by
    intro v w hw ho
    have h := hc v w hw ho
    obtain ⟨k,hk⟩ := ho
    have h3 := hw.three_le_length
    rw [hk] at h
    push_cast at h
    have hki : t ≤ k := max_le (by omega) (Nat.ceil_le.mpr (by linarith))
    omega
  refine ⟨?_,edge_epsilon hg ht hp he⟩
  have hh : 1/2-η = 1/(2+δ) := by unfold η; field_simp; ring
  convert vertex_epsilon hg hp hu he ha hb hk hk' using 1
  rw [hh]
  field_simp

end MasterThesis.Layers
