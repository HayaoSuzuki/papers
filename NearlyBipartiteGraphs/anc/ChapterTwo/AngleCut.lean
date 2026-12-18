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

/-- Looking only at even starting indices gains a half step at
the far end. The second alternative allows a monochromatic exterior. -/
lemma angular_gap (θ : ℕ → ℝ) {t : ℕ} (ht : 0 < t) (h0 : 0 ≤ θ 0)
    (hu : ∀ i, θ i ≤ π/2) (d : ℝ) (hd : 2*((t:ℝ)+1)*d = π) :
    (∃ i < t, θ (i+2)-θ i ≤ 2*d) ∨ π/2 - d ≤ θ t := by
  by_cases h : ∃ i < t, θ (i+2)-θ i ≤ 2*d
  · exact Or.inl h
  push Not at h
  have grow (r : ℕ) (hr : 2*r ≤ t+1) (hp : 0 < r) : (2*r:ℝ)*d < θ (2*r) := by
    induction r with
    | zero => omega
    | succ r ih =>
      have hs := h (2*r) (by omega)
      rw [Nat.mul_succ,Nat.cast_succ]
      by_cases hv : r = 0
      · subst r
        simp only [Nat.cast_zero,mul_zero] at *
        linarith
      · linarith [ih (by omega) (by omega)]
  right
  rcases Nat.even_or_odd t with ⟨m,hm⟩|⟨m,hm⟩
  · have hh : t = 2*m := by omega
    rw [hh] at hd ⊢
    push_cast at hd
    linarith [grow m (by omega) (by omega)]
  · have hh : t+1 = 2*(m+1) := by omega
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,hh] at hd
    push_cast at hd
    have hs := grow (m+1) (by omega) (by omega)
    push_cast at hs
    linarith [hu (2*(m+1))]

def angle (t : ℕ) := π/(2*((t:ℝ)+1))

lemma angle_pos (t : ℕ) : 0 < angle t := by unfold angle; positivity

lemma angle_upper (t : ℕ) : angle t ≤ π/2 := by
  unfold angle
  exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) t])

lemma angle_layer (b : ℕ → ℝ) {n : ℝ} (hn : 0 < n) {t : ℕ} (ht : 0 < t)
    (mono : Monotone b) (h0 : b 0 = 0) (hmax : ∀ i, b i ≤ n) :
    (∃ i < t, (b (i+1)-b i)*(b (i+2)-b (i+1)) ≤
      (n^2-(n-b (i+1))^2) * sin (angle t)^2) ∨ n-b t ≤ n*sin (angle t) := by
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
  have hd : 2*((t:ℝ)+1)*angle t = π := by
    unfold angle
    field_simp
  rcases angular_gap θ ht (arccos_nonneg _) hu _ hd with ⟨i,hi,h⟩|h
  · left
    let u := (θ (i+2)+θ i)/2
    let v := (θ (i+2)-θ i)/2
    have hv : v ≤ angle t := by unfold v; linarith
    have hv' : 0 ≤ v := div_nonneg (sub_nonneg.mpr (hm (by omega))) (by norm_num)
    have ha := angular_product n (n-b (i+1)) u v
    rw [show u-v = θ i by unfold u v; ring,show u+v = θ (i+2) by unfold u v; ring,
      hc,hc,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left] at ha
    refine ⟨i,hi,ha.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hv' (by linarith [angle_upper t,pi_pos]))
        (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (angle_upper t) hv) 2) ?_)⟩
    exact sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr (hmax _))
      (sub_le_self _ (hp _)) _)
  · right
    rw [← hc t,← cos_pi_div_two_sub]
    exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
      (by linarith [angle_upper t]) (by linarith [hu t,pi_pos]) h) hn.le

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
lemma flip_parts (S : Set V) (s : ↥S → Fin 2) (c : ↥(Sᶜ : Set V) → Fin 2)
    (F : Finset (V × V))
    (hc : ∀ a b, G.Adj a b → a ∈ S → b ∉ S → (a,b) ∈ F) :
    ∃ (f : V → Fin 2) (T : Finset (V × V)), 2*#T ≤ #F ∧
      (∀ a b : ↥S, f a.val = f b.val → s a = s b) ∧
      (∀ a b, G.Adj a b → a ∈ S → b ∉ S → f a = f b → (a,b) ∈ T) ∧
      ∀ a b : ↥(Sᶜ : Set V), f a.val = f b.val → c a = c b := by
  let g (a : V) := if ha : a ∈ S then s ⟨a,ha⟩ else c ⟨a,ha⟩
  let P (p : V × V) := g p.1 = g p.2
  have count := card_filter_add_card_filter_not (s:=F) P
  by_cases small : 2 * #(F.filter P) ≤ #F
  · refine ⟨g,F.filter P,small,?_,?_,?_⟩
    · intro a b he
      simpa [g,a.property,b.property] using he
    · intro a b h ha hb he
      exact mem_filter.mpr ⟨hc a b h ha hb,he⟩
    · intro a b he
      simpa only [g,dite_eq_right (show a.val ∉ S from a.property),
        dite_eq_right (show b.val ∉ S from b.property)] using he
  · let f (a : V) := if a ∈ S then g a else (1:Fin 2) - g a
    refine ⟨f,F.filter (fun p => ¬ P p),by omega,?_,?_,?_⟩
    · intro a b he
      simpa [f,g,a.property,b.property] using he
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

omit [Fintype V] in
lemma flip (S : Set V) (s : (G.induce S).Coloring (Fin 2)) (c : ↥(Sᶜ : Set V) → Fin 2)
    (F : Finset (V × V))
    (hc : ∀ a b, G.Adj a b → a ∈ S → b ∉ S → (a,b) ∈ F) :
    ∃ (f : V → Fin 2) (T : Finset (V × V)), 2*#T ≤ #F ∧
      (∀ a b, G.Adj a b → a ∈ S → b ∈ S → f a ≠ f b) ∧
      (∀ a b, G.Adj a b → a ∈ S → b ∉ S → f a = f b → (a,b) ∈ T) ∧
      ∀ a b : ↥(Sᶜ : Set V), f a.val = f b.val → c a = c b := by
  obtain ⟨f,T,ht,hs,hout,hr⟩ := flip_parts (G:=G) S s c F hc
  exact ⟨f,T,ht,fun a b e ha hb he =>
    s.valid (induce_adj.mpr e) (hs ⟨a,ha⟩ ⟨b,hb⟩ he),hout,hr⟩

lemma outside_pairs (S : Finset V) :
    ∃ F : Finset (V × V), 2*#F ≤ #S*#S ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a,b) ∈ F ∨ (b,a) ∈ F := by
  let f := Fintype.equivFin V
  let F := (S ×ˢ S).filter (fun p => f p.1 < f p.2)
  refine ⟨F,?_,?_⟩
  · have hd : Disjoint F (F.image Prod.swap) := by
      rw [Finset.disjoint_left]
      rintro x hx hy
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      exact lt_asymm (mem_filter.mp hy').2 (mem_filter.mp hx).2
    have sub : F ∪ F.image Prod.swap ⊆ S ×ˢ S := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact mem_product.mpr (mem_product.mp (mem_filter.mp hy).1).symm
    have h := card_le_card sub
    rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,card_product] at h
    omega
  · intro a ha b hb he
    rcases lt_or_gt_of_ne (f.injective.ne he) with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,h⟩)

/-- Distance parity inside the ball and the same color on the entire exterior. -/
lemma terminal {t : ℕ} (hg : OddGirthAtLeast G (2*t+1)) (v : V) :
    Covered G true (((Fintype.card V:ℝ) - size G v t)^2/2) := by
  let S := innerSet G v t
  let c (a : V) : Fin 2 := if a ∈ S then ⟨G.dist v a % 2,by omega⟩ else ⟨t%2,by omega⟩
  have proper (a b : V) (e : G.Adj a b) (ha : a ∈ S) : c a ≠ c b := by
    intro he
    have h1 := (mem_filter.mp ha).2
    have h2 := e.reachable.dist_triangle_right v
    rw [dist_eq_one_iff_adj.mpr e] at h2
    have he' := congrArg Fin.val he
    by_cases hb : b ∈ S
    · simp only [c,ite_eq_left ha,ite_eq_left hb] at he'
      have h3 := (mem_filter.mp hb).2
      obtain ⟨p,hp⟩ := h1.1.exists_walk_length_eq_dist
      obtain ⟨q,hq⟩ := h3.1.exists_walk_length_eq_dist
      let w := (p.concat e).append q.reverse
      have hw : w.length = G.dist v a + 1 + G.dist v b := by
        simp only [w,Walk.length_append,Walk.length_concat,Walk.length_reverse,hp,hq]
      obtain ⟨z,r,hr,ho,le⟩ := oddCycleOfClosedWalk w (by rw [Nat.odd_iff]; omega)
      have := hg z r hr ho
      omega
    · simp only [c,ite_eq_left ha,ite_eq_right hb] at he'
      have h3 : t ≤ G.dist v b := by
        by_contra! lt
        exact hb (mem_filter.mpr ⟨mem_univ _,h1.1.trans e.reachable,lt⟩)
      omega
  obtain ⟨F,hF,hcover⟩ := outside_pairs Sᶜ
  refine ⟨c,F,?_,?_⟩
  · have h : 2*(#F:ℝ) ≤ (#(Sᶜ):ℝ)^2 := by rw [sq]; exact_mod_cast hF
    rw [card_compl,Nat.cast_sub (card_le_univ _)] at h
    change _ ≤ ((Fintype.card V:ℝ) - (#S:ℝ))^2/2
    linarith
  · intro a b e he
    exact hcover a (mem_compl.mpr fun ha => proper a b e ha he)
      b (mem_compl.mpr fun hb => proper b a e.symm hb he.symm) e.ne

/-- Peel an arbitrary bipartite set, or finish directly on the remaining graph. -/
theorem quadratic_peel {g : ℕ} (hg : OddGirthAtLeast G g) (r : ℝ)
    (choose : ∀ {W : Type u} [Fintype W] [Nonempty W] (H : SimpleGraph W),
      OddGirthAtLeast H g →
      Covered H true (((Fintype.card W:ℝ)^2 * r)/2) ∨
      ∃ S : Set W, S.Nonempty ∧ (H.induce S).IsBipartite ∧
        ∃ F : Finset (W × W),
          (#F:ℝ) ≤ ((Fintype.card W:ℝ)^2 - (Fintype.card ↥(Sᶜ : Set W):ℝ)^2) * r ∧
          ∀ x y, H.Adj x y → x ∈ S → y ∉ S → (x,y) ∈ F) :
    Covered G true (((Fintype.card V:ℝ)^2 * r)/2) := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    subst n
    cases isEmpty_or_nonempty V with
    | inl h => exact ⟨fun _ => 0,∅,by simp,fun a => isEmptyElim a⟩
    | inr h =>
      rcases choose G hg with done|⟨S,⟨v,hv⟩,⟨s⟩,F,hF,hcross⟩
      · exact done
      have lt : Fintype.card ↥(Sᶜ : Set V) < Fintype.card V :=
        Fintype.card_subtype_lt (x:=v) (by exact not_not.mpr hv)
      have gs : OddGirthAtLeast (G.induce Sᶜ) g := by
        intro a w hc ho
        let e : SimpleGraph.Embedding (G.induce Sᶜ) G := SimpleGraph.Embedding.induce _
        have hlen := Walk.length_map e.toHom w
        exact hlen ▸ hg _ (w.map e.toHom) (hc.map e.injective) (by rwa [hlen])
      obtain ⟨c,D,hD,hc⟩ := ih _ lt gs rfl
      obtain ⟨f,T,hT,hinside,hout,hrest⟩ := flip (G:=G) S s c F hcross
      let lift : (↥(Sᶜ : Set V) × ↥(Sᶜ : Set V)) → V × V := fun p => (p.1.val,p.2.val)
      refine ⟨f,T ∪ D.image lift,?_,?_⟩
      · have h1 := (card_union_le T (D.image lift)).trans (Nat.add_le_add_left card_image_le _)
        apply le_trans (Nat.cast_le.mpr h1)
        rw [Nat.cast_add]
        have ht' : 2*(#T:ℝ) ≤ #F := by exact_mod_cast hT
        linarith only [ht',hF,hD]
      intro a b e he
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · exact (hinside a b e ha hb he).elim
      · exact Or.inl (mem_union_left _ (hout a b e ha hb he))
      · exact Or.inr (mem_union_left _ (hout b a e.symm hb ha he.symm))
      · rcases hc ⟨a,ha⟩ ⟨b,hb⟩ (induce_adj.mpr e) (hrest ⟨a,ha⟩ ⟨b,hb⟩ he) with h|h
        · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))
        · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))

/-- Compare the cut cost with the decrease in the square of the remaining order. -/
theorem quadratic_cut {t : ℕ} (hg : OddGirthAtLeast G (2*t+1)) (ht : 0 < t) :
    Covered G true (((Fintype.card V:ℝ)^2 * sin (angle t)^2)/2) := by
  apply quadratic_peel hg
  intro W inst h H hg
  obtain ⟨v⟩ := h
  have : Nonempty W := ⟨v⟩
  have hp : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rcases angle_layer (size H v) hp ht (size_mono v) (size_zero v)
    (fun _ => Nat.cast_le.mpr (card_le_univ _)) with ⟨i,hi,hcut⟩ | small
  case inr =>
    left
    apply (terminal hg v).weaken
    rw [← mul_pow]
    have hh : size H v t ≤ (Fintype.card W:ℝ) := Nat.cast_le.mpr (card_le_univ _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hh) small 2)
      (by norm_num)
  rw [size_step,size_step,ball_card] at hcut
  let S := distanceBall H v i
  have hv : v ∈ S := ⟨Reachable.refl _,by simp⟩
  right
  obtain ⟨F,hF,hcross⟩ := costCut (G:=H) true v i
  refine ⟨S,⟨v,hv⟩,inside hg hi v,F,?_,hcross⟩
  have hco : (Fintype.card ↥(Sᶜ : Set W) : ℝ) = Fintype.card W - (Fintype.card ↥S:ℝ) := by
    have hh : Fintype.card ↥(Sᶜ : Set W) = Fintype.card W - Fintype.card ↥S :=
      Fintype.card_subtype_compl (fun a => a ∈ S)
    rw [hh,Nat.cast_sub (Fintype.card_subtype_le _)]
  rw [hco]
  exact hF.trans hcut

lemma relaxed_cut {t : ℕ} (hg : OddGirthAtLeast G (2*t+1)) (ht : 0 < t) :
    Covered G true (π^2/8 * ((Fintype.card V:ℝ)/(t+1:ℝ))^2) := by
  apply (quadratic_cut hg ht).weaken
  have hs : sin (angle t)^2 ≤ (angle t)^2 := sin_sq_le_sq
  convert div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (sq_nonneg (Fintype.card V:ℝ))) (by norm_num : (0:ℝ) ≤ 2)
    using 1
  unfold angle
  field_simp
  ring

theorem all_orders {ε : ℝ} (hp : 0 < ε)
    (hc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → Odd w.length →
      ε * Fintype.card V ≤ (w.length : ℝ)) :
    Covered G true (π^2/(2*ε^2)) := by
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
  apply (relaxed_cut hg ht).weaken
  have hl : (ε * Fintype.card V - 1)/2 ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h : (Fintype.card V:ℝ)/(t+1:ℝ) ≤ 2/ε := by
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : (0:ℝ) ≤ π^2/8) using 1
  ring

/-- Vertex and edge bounds valid at every order. -/
theorem uniform_bounds (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 1 < K ∧ ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (ε : ℝ),
    0 < ε → ε ≤ 1 →
    (∀ v : W, ∀ w : H.Walk v v, w.IsCycle → Odd w.length →
      ε * Fintype.card W ≤ (w.length : ℝ)) →
    Covered H false ((2+δ)/ε * log (K/ε)) ∧ Covered H true (π^2/(2*ε^2)) := by
  obtain ⟨K,hK,h⟩ := theorem_2_4.{u} δ hd
  refine ⟨K,hK,?_⟩
  intro W inst H ε hp hu hc
  exact ⟨(h W H ε hp hu hc).1, all_orders hp hc⟩

end MasterThesis.Layers
