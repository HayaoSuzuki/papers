module
public import ChapterTwo.Sparse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset Real
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {k n d : ℕ}

omit [Fintype V] in
def Degenerate (G : SimpleGraph V) (d : ℕ) :=
  ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, #(row G S x) ≤ d

omit [Fintype V] [Fintype W] in
lemma restrict_degree (hd : Degenerate G d) (e : H ↪g G) : Degenerate H d := by
  intro S hs
  obtain ⟨y,hy,le⟩ := hd _ (hs.image e)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  refine ⟨x,hx,le_trans ?_ le⟩
  have sub : (row H S x).image e ⊆ row G (S.image e) (e x) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hw).1,
      e.map_adj_iff.mpr (mem_filter.mp hw).2⟩
  simpa [card_image_of_injective _ e.injective] using card_le_card sub

omit [Fintype V] in
lemma rectangle (hd : Degenerate G d) (A B : Finset V) (dis : Disjoint A B)
    (F : Finset (V × V)) (prop : ∀ p ∈ F, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) :
    #F ≤ d*(#A+#B) := by
  suffices h : ∀ S : Finset V, ∀ T ⊆ F, (∀ p ∈ T, p.1 ∈ S ∧ p.2 ∈ S) → #T ≤ d*#S by
    rw [← card_union_of_disjoint dis]
    exact h _ _ (Subset.refl _) fun p hp =>
      ⟨mem_union_left _ (prop p hp).1,mem_union_right _ (prop p hp).2.1⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro T ht ends
    rcases S.eq_empty_or_nonempty with rfl|hne
    · have he : T = ∅ := eq_empty_of_forall_notMem fun p hp => notMem_empty _ (ends p hp).1
      simp [he]
    obtain ⟨x,hx,le⟩ := hd S hne
    let U := T.filter fun p => p.1 ≠ x ∧ p.2 ≠ x
    have hU : #U ≤ d*#(S.erase x) :=
      ih _ (erase_ssubset hx) U ((filter_subset _ _).trans ht) (by
        intro p hp
        obtain ⟨h0,h1,h2⟩ := mem_filter.mp hp
        exact ⟨mem_erase.mpr ⟨h1,(ends p h0).1⟩,mem_erase.mpr ⟨h2,(ends p h0).2⟩⟩)
    let f (y : V) := if x ∈ A then (x,y) else (y,x)
    have sub : T ⊆ U ∪ (row G S x).image f := by
      rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb,e⟩ := prop _ (ht hp)
      obtain ⟨sa,sb⟩ := ends _ hp
      by_cases h : a = x
      · subst a
        exact mem_union_right _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨sb,e⟩,ite_eq_left ha⟩)
      by_cases h' : b = x
      · subst b
        have hn : x ∉ A := fun h => Finset.disjoint_left.mp dis h hb
        exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨sa,e.symm⟩,ite_eq_right hn⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hp,h,h'⟩)
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add hU (card_image_le.trans le)))
    exact h.trans_eq (by rw [← Nat.mul_succ,Nat.succ_eq_add_one,card_erase_add_one hx])

lemma cross_bound (hd : Degenerate G d) (v : V) (i : ℕ) :
    (#(crossing G v i):ℝ) ≤ d*(size G v (i+2)-size G v i) := by
  have h : #(crossing G v i) ≤ d*(#(layer G v i)+#(layer G v (i+1))) := by
    apply rectangle hd
    · rw [Finset.disjoint_left]
      intro x hx hy
      have := (mem_filter.mp hx).2.2
      have := (mem_filter.mp hy).2.2
      omega
    · intro p hp
      exact ⟨(mem_product.mp (mem_filter.mp hp).1).1,(mem_product.mp (mem_filter.mp hp).1).2,
        (mem_filter.mp hp).2⟩
  have eq : size G v (i+2)-size G v i =
      (#(layer G v i):ℝ)+#(layer G v (i+1)) := by rw [← size_step,← size_step]; ring
  rw [eq]
  exact_mod_cast h

def thinPair (G : SimpleGraph V) (v : V) (k n i : ℕ) :=
  40*((2*k+1:ℕ):ℝ)^2*#(crossing G v i) ≤
    (3*((2*k+1:ℕ):ℝ)-60)*n*(size G v (i+2)-size G v i)

lemma slow_pair (hk : 41 ≤ 2*k+1) (hn : 0 < n)
    {v : V} (hb : Fast G v k n) {i : ℕ} (hi : i < k) (hx : 0 < size G v i)
    (hd : thinPair G v k n i) :
    80/(3*((2*k+1:ℕ):ℝ)-20) ≤ log (size G v (i+2)) - log (size G v i) := by
  let g : ℝ := ↑(2*k+1:ℕ)
  have hg : 41 ≤ g := by unfold g; exact_mod_cast hk
  have hl := size_mono (G:=G) v (show i ≤ i+2 by omega)
  have h1 := hb i hi
  unfold thinPair at hd
  have h3 := mul_le_mul_of_nonneg_left (size_mono (G:=G) v (show i ≤ i+1 by omega))
    (Nat.cast_nonneg (α:=ℝ) n)
  have hc : 8*(size G v i + size G v (i+2)) ≤
      ((3*g-20)/5)*(size G v (i+2) - size G v i) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hn)
    unfold g at *
    linarith only [h1,hd,h3]
  convert log_gap hx hl (by linarith : 0 < (3*g-20)/5) hc using 1
  rw [div_div_eq_mul_div]
  unfold g
  ring

lemma peel_at (hk : 41 ≤ 2*k+1) (hn : Fintype.card V ≤ n) (v : V)
    (hd : ∀ i ∈ Ico (2*((2*k+1+15)/16)) k, thinPair G v k n i) :
    ¬Fast G v k n := by
  intro hb
  let j := (2*k+1+15)/16
  have hj : 2*j ≤ k := by unfold j; omega
  have : Nonempty V := ⟨v⟩
  have hp : 0 < n := Fintype.card_pos.trans_le hn
  let g : ℝ := ↑(2*k+1:ℕ)
  obtain ⟨hpos,cap⟩ := log_window hb hn hj (by unfold j; omega)
  have hg' : 41 ≤ g := by unfold g; exact_mod_cast hk
  let f (i : ℕ) := log (size G v i) + log (size G v (i+1))
  have total : ((k:ℝ)-2*j)*(80/(3*g-20)) ≤ f k - f (2*j) := by
    rw [← sum_Ico_sub f hj,show (k:ℝ)-2*j = ↑(#(Ico (2*j) k)) by
      rw [Nat.card_Ico,Nat.cast_sub hj]; push_cast; rfl,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    have h := slow_pair hk hp hb (mem_Ico.mp hi).2
      (hpos.trans_le (size_mono v (mem_Ico.mp hi).1)) (hd i hi)
    unfold f g
    linarith
  have high : f k - f (2*j) < 10 := by
    unfold f
    have h := log_le_log hpos (size_mono (G:=G) v (show 2*j ≤ 2*j+1 by omega))
    linarith [cap k hj,cap (k+1) (by omega)]
  have length : 3*g ≤ 8*(k:ℝ)-16*j+20 := by
    have h : 3*g + 16*j ≤ 8*(k:ℝ)+20 := by
      unfold g
      exact_mod_cast (show 3*(2*k+1) + 16*j ≤ 8*k+20 by unfold j; omega)
    linarith
  have lt := total.trans_lt high
  rw [← mul_div_assoc,div_lt_iff₀ (by linarith)] at lt
  linarith

theorem dense_pair (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hc : Critical G k) (v : V) :
    ∃ i ∈ Ico (2*((2*k+1+15)/16)) k, ¬thinPair G v k (Fintype.card V) i := by
  by_contra! bad
  exact peel_at hk le_rfl v bad (fast (hard_balls hc hg v))

lemma can_peel (hk : 41 ≤ 2*k+1) (hn : Fintype.card V ≤ n) (hd : Degenerate G d)
    (hcost : 40*(2*k+1)^2*d + 60*n ≤ 3*(2*k+1)*n) (v : V) :
    ¬Fast G v k n := by
  apply peel_at hk hn
  intro i _
  unfold thinPair
  let g : ℝ := ↑(2*k+1:ℕ)
  have h : 40*g^2*d + 60*(n:ℝ) ≤ 3*g*n := by unfold g; exact_mod_cast hcost
  have hl := size_mono (G:=G) v (show i ≤ i+2 by omega)
  have h2 := mul_le_mul_of_nonneg_left (cross_bound hd v i) (sq_nonneg g)
  have ht := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hl)
  unfold g at *
  linarith only [h2,ht]

theorem degenerate (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : Degenerate G d)
    (hcost : 40*(2*k+1)^2*d + 60*Fintype.card V ≤ 3*(2*k+1)*Fintype.card V) :
    Sharp G k := by
  unfold Sharp budget
  rw [div_pow,sq (Fintype.card V:ℝ)]
  apply peel_by hg le_rfl
  intro X i h J e le
  obtain ⟨v⟩ := h
  exact Or.inl ⟨v,can_peel hk le (restrict_degree hd e) hcost v⟩

theorem mixed (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : DenseInput k)
    (low : ∀ {X : Type} [Fintype X] (J : SimpleGraph X), (J ↪g G) →
      (∃ v, (6*k-1)*J.degree v ≤ 4*Fintype.card X) →
      (∃ w, 100*#(radii J w k (Fintype.card V)) + 250 ≤ 7*(2*k+1)) ∨
      ∃ d, Degenerate J d ∧ 40*(2*k+1)^2*d + 60*Fintype.card V ≤ 3*(2*k+1)*Fintype.card V) :
    Sharp G k := by
  unfold Sharp budget
  rw [div_pow,sq (Fintype.card V:ℝ)]
  apply peel_by hg le_rfl
  intro X i h J e le
  by_cases small : ∃ v, (6*k-1)*J.degree v ≤ 4*Fintype.card X
  · rcases low J e small with ⟨v,hv⟩|⟨d,hdeg,hcost⟩
    · exact Or.inl ⟨v,fun hb => (many_radii hk hb le).not_ge hv⟩
    obtain ⟨v⟩ := h
    exact Or.inl ⟨v,can_peel hk le hdeg hcost v⟩
  push Not at small
  have hh : OddGirthAtLeast J (2*k+1) := by
    intro x w hw ho
    have hl := Walk.length_map e.toHom w
    exact hl ▸ hg _ (w.map e.toHom) (hw.map e.injective) (by rwa [hl])
  obtain ⟨f,hf⟩ := hd J hh small
  exact Or.inr (mapped (by omega) hf)

end MasterThesis.Layers.Bridge
