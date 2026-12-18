module
public import ChapterTwo.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset Real
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {k n : ℕ}

lemma log_gap {x y g : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hg : 0 < g)
    (h : 8*(x+y) ≤ g*(y-x)) : 16/g ≤ log y - log x := by
  have hy := hx.trans_le hxy
  have ha := le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hx.le)
  rw [show 1+(y-x)/x = y/x by field_simp; ring,log_div hy.ne' hx.ne'] at ha
  refine le_trans ?_ ha
  have hp : 0 < (y-x)/x+2 := by linarith [div_nonneg (sub_nonneg.mpr hxy) hx.le]
  rw [div_le_div_iff₀ hg hp]
  field_simp
  linarith

def exceptional (G : SimpleGraph V) (k n : ℕ) :=
  univ.filter fun v => n < 4*(2*k+1)*G.degree v

lemma quiet {v : V} (hb : Fast G v k n) (hn : 0 < n)
    {i : ℕ} (hi : 0 < i) (hk : i < k)
    (hs : i ∉ (exceptional G k n).image (G.dist v)) :
    16/((2*k+1:ℕ):ℝ) ≤ log (size G v (i+1)) - log (size G v i) := by
  have hd : 4*((2*k+1:ℕ):ℝ)*volume G v i ≤ (n:ℝ)*#(layer G v i) := by
    unfold volume
    rw [mul_sum,mul_comm (n:ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    have h : 4*(2*k+1)*G.degree x ≤ n := by
      by_contra! bad
      exact hs (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,bad⟩,(mem_filter.mp hx).2.2⟩)
    exact_mod_cast h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have h := hb j (by omega)
  have h' := hb (j+1) hk
  have hv := mul_le_mul_of_nonneg_left (incident G v j) (sq_nonneg ((2*k+1:ℕ):ℝ))
  have hx := lt_of_le_of_lt (size_nonneg _ _ _) (step hb j (by omega)).1
  refine log_gap hx (size_mono _ (by omega)) (by positivity) ?_
  rw [← size_step] at hd
  have hu := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (2*k+1))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hn)
  linarith only [h,h',hv,hu]

def radii (G : SimpleGraph V) (v : V) (k n : ℕ) :=
  (Ico (2*((2*k+1+15)/16)) k) ∩ (exceptional G k n).image (G.dist v)

lemma log_window {v : V} (hb : Fast G v k n) (hn : Fintype.card V ≤ n)
    {j : ℕ} (hj : 2*j ≤ k) (hwidth : 2*k+1 ≤ 16*j) :
    0 < size G v (2*j) ∧ ∀ i, 2*j ≤ i → log (size G v i) - log (size G v (2*j)) < 4.88 := by
  have : Nonempty V := ⟨v⟩
  have hp : 0 < n := Fintype.card_pos.trans_le hn
  let g : ℝ := ↑(2*k+1:ℕ)
  have hg : 0 < g := by unfold g; positivity
  have low : (n:ℝ)/128 ≤ size G v (2*j) := by
    apply le_trans _ (seed hp hb j hj)
    have h : g ≤ 16*(j:ℝ) := by
      unfold g
      exact_mod_cast hwidth
    change _ ≤ 2*(n:ℝ)/g^2 * _
    field_simp
    nlinarith [pow_le_pow_left₀ hg.le h 2]
  have hpos : 0 < size G v (2*j) := lt_of_lt_of_le (by positivity) low
  have cap (i : ℕ) (hi : 2*j ≤ i) :
      log (size G v i) - log (size G v (2*j)) < 4.88 := by
    have upper : size G v i ≤ (n:ℝ) := (size_le G v i).trans (Nat.cast_le.mpr hn)
    have bound : log 128 < 4.88 := by
      rw [show (128:ℝ) = 2^7 by norm_num,log_pow]
      norm_num
      linarith [log_two_lt_d9]
    have hi' := hpos.trans_le (size_mono v hi)
    rw [← log_div hi'.ne' hpos.ne']
    exact lt_of_le_of_lt (log_le_log (by positivity) ((div_le_iff₀ hpos).mpr (by linarith))) bound
  exact ⟨hpos,cap⟩

lemma many_radii {v : V} (hk : 41 ≤ 2*k+1) (hb : Fast G v k n)
    (hn : Fintype.card V ≤ n) :
    7*(2*k+1) < 100*#(radii G v k n) + 250 := by
  let j := (2*k+1+15)/16
  have hj : 2*j ≤ k := by unfold j; omega
  have : Nonempty V := ⟨v⟩
  have hp : 0 < n := Fintype.card_pos.trans_le hn
  let g : ℝ := ↑(2*k+1:ℕ)
  have hg : 0 < g := by unfold g; positivity
  obtain ⟨hpos,cap⟩ := log_window hb hn hj (by unfold j; omega)
  let f (i : ℕ) := log (size G v i)
  let E := (exceptional G k n).image (G.dist v)
  let L := Ico (2*j) k \ E
  have total : (#L:ℝ)*(16/g) ≤ f k - f (2*j) := by
    rw [← sum_Ico_sub f hj,← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ i ∈ L, (f (i+1)-f i))
    · apply sum_le_sum
      intro i hi
      obtain ⟨hi,hl⟩ := mem_sdiff.mp hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      unfold j at h1
      exact quiet hb hp (by omega) h2 hl
    · apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro i hi _
      have le := size_mono (G:=G) v (mem_Ico.mp hi).1
      exact sub_nonneg.mpr (log_le_log (hpos.trans_le le) (size_mono v (by omega)))
  have lt : (#L:ℝ)*(16/g) < 4.88 := total.trans_lt (cap k hj)
  rw [← mul_div_assoc,div_lt_iff₀ hg] at lt
  have hl : 200*#L < 61*(2*k+1) := by
    have h : 200*(#L:ℝ) < 61*g := by linarith
    unfold g at h
    exact_mod_cast h
  have hc : #(Ico (2*j) k) ≤ #L + #(radii G v k n) := by
    have h : Ico (2*j) k ⊆ L ∪ radii G v k n := by
      intro x hx
      by_cases he : x ∈ E
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,he⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
    exact (card_le_card h).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hc
  unfold j at hc
  omega

def linearCost (k n m : ℕ) := (n:ℝ)*m/((2*k+1:ℕ):ℝ)^2

lemma peel_by (hg : OddGirthAtLeast G (2*k+1)) (hn : Fintype.card V ≤ n)
    (test : ∀ {X : Type} [Fintype X] [Nonempty X] (J : SimpleGraph X), (J ↪g G) →
      Fintype.card X ≤ n → (∃ v, ¬Fast J v k n) ∨ Sharp J k) :
    Covered G true (linearCost k n (Fintype.card V)) := by
  generalize he : Fintype.card V = m
  induction m using Nat.strong_induction_on generalizing V with
  | ind m ih =>
    subst m
    cases isEmpty_or_nonempty V with
    | inl h =>
      exact ⟨fun _ => 0,∅,by simp [linearCost],fun a => isEmptyElim a⟩
    | inr h =>
      rcases test G .refl hn with few|done
      case inr =>
        apply Covered.weaken done
        unfold budget linearCost
        rw [div_pow,sq (Fintype.card V:ℝ)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)) (sq_nonneg _)
      obtain ⟨v,hf⟩ := few
      unfold Fast at hf
      push Not at hf
      obtain ⟨i,hi,hc⟩ := hf
      let S := distanceBall G v i
      let H := G.induce Sᶜ
      let e : H ↪g G := .induce _
      have lt := smaller (show S.Nonempty from ⟨v,⟨.rfl,by simp⟩⟩)
      have hh : OddGirthAtLeast H (2*k+1) := by
        intro x w hw ho
        have hl := Walk.length_map e.toHom w
        exact hl ▸ hg _ (w.map e.toHom) (hw.map e.injective) (by rwa [hl])
      have rest := ih _ lt hh (lt.le.trans hn) (fun J f => test J (f.trans e)) rfl
      apply (attach (inside hg hi v) (ball_cut G v i) rest).weaken
      unfold linearCost S
      rw [order_compl,← ball_card]
      field_simp
      linarith only [hc]

/-- Keep the original order n in the degree threshold throughout the recursion. -/
lemma linear_peel (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hn : Fintype.card V ≤ n)
    (test : ∀ {X : Type} [Fintype X] (J : SimpleGraph X), (J ↪g G) →
      (∃ v, 100*#(radii J v k n) + 250 ≤ 7*(2*k+1)) ∨ Sharp J k) :
    Covered G true (linearCost k n (Fintype.card V)) := by
  apply peel_by hg hn
  intro X i h J e le
  rcases test J e with ⟨v,few⟩|done
  · exact Or.inl ⟨v,fun hb => (many_radii hk hb le).not_ge few⟩
  · exact Or.inr done

lemma inherited (e : H ↪g G) (k n : ℕ) :
    #(exceptional H k n) ≤ #(exceptional G k n) := by
  have h : (exceptional H k n).image e ⊆ exceptional G k n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hd : H.degree x ≤ G.degree (e x) := by
      rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
      have sub : (H.neighborFinset x).image e ⊆ G.neighborFinset (e x) := by
        intro z hz
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
        exact (mem_neighborFinset _ _ _).mpr (e.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hw))
      simpa [card_image_of_injective _ e.injective] using card_le_card sub
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_le (Nat.mul_le_mul_left _ hd)⟩
  simpa [card_image_of_injective _ e.injective] using card_le_card h

theorem sparse (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hs : 100*#(exceptional G k (Fintype.card V)) + 250 ≤ 7*(2*k+1)) :
    Sharp G k := by
  have h := linear_peel hk hg le_rfl (by
    intro X i H e
    cases isEmpty_or_nonempty X with
    | inl h => exact Or.inr ⟨fun _ => 0,∅,by simp [budget],fun a => isEmptyElim a⟩
    | inr h =>
      obtain ⟨v⟩ := h
      have lr : #(radii H v k (Fintype.card V)) ≤ #(exceptional G k (Fintype.card V)) :=
        (card_le_card inter_subset_right).trans (card_image_le.trans (inherited e k _))
      exact Or.inl ⟨v,by omega⟩)
  unfold Sharp budget
  rw [div_pow,sq (Fintype.card V:ℝ)]
  exact h

end MasterThesis.Layers.Bridge
