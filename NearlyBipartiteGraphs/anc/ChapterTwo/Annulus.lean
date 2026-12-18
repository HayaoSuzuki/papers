module
public import ChapterTwo.Degenerate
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
  {k n d h r : ℕ}

omit [Fintype V] in
def CoreSet (G : SimpleGraph V) (d : ℕ) (S : Finset V) :=
  S.Nonempty ∧ ∀ x ∈ S, d < #(row G S x)

omit [Fintype V] in
/-- Disjoint vertex sets, each inducing minimum degree strictly above d. -/
def Packs (G : SimpleGraph V) (d : ℕ) : ℕ → Finset V → Prop
  | 0, _ => True
  | h+1, U => ∃ S ⊆ U, CoreSet G d S ∧ Packs G d h (U \ S)

omit [Fintype V] [Fintype W] in
lemma pack_map (e : H ↪g G) {U : Finset W} {R : Finset V}
    (hp : Packs H d h U) (he : ∀ x ∈ U, e x ∈ R) : Packs G d h R := by
  induction h generalizing U R with
  | zero => trivial
  | succ h ih =>
    obtain ⟨S,sub,⟨hne,hd⟩,rest⟩ := hp
    refine ⟨S.image e, image_subset_iff.mpr (fun x hx => he _ (sub hx)), ⟨hne.image _,?_⟩,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hrow : (row H S x).image e ⊆ row G (S.image e) (e x) := by
        intro z hz
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hw).1,
          e.map_adj_iff.mpr (mem_filter.mp hw).2⟩
      apply (hd x hx).trans_le
      simpa [card_image_of_injective _ e.injective] using card_le_card hrow
    · apply ih rest
      intro x hx
      refine mem_sdiff.mpr ⟨he _ (mem_sdiff.mp hx).1,?_⟩
      intro hy
      obtain ⟨y,hy,eq⟩ := mem_image.mp hy
      exact (mem_sdiff.mp hx).2 (e.injective eq ▸ hy)

def annulus (G : SimpleGraph V) (v : V) (r t : ℕ) :=
  innerSet G v (r+t+1) \ innerSet G v r

lemma cumulative (v : V) (r t : ℕ)
    (hd : ¬∃ S ⊆ annulus G v r t, CoreSet G d S) :
    ∑ i ∈ range t, (#(crossing G v (r+i)):ℝ) ≤
      d*(size G v (r+t+1) - size G v r) := by
  let F := (range t).biUnion fun i => crossing G v (r+i)
  have ends (p : V × V) (hp : p ∈ F) :
      G.dist v p.1 < G.dist v p.2 ∧ p.1 ∈ annulus G v r t ∧ p.2 ∈ annulus G v r t := by
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hp
    have hi' := mem_range.mp hi
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hh).1
    obtain ⟨ha,ea⟩ := (mem_filter.mp a).2
    obtain ⟨hb,eb⟩ := (mem_filter.mp b).2
    simp only [annulus,innerSet,mem_sdiff,mem_filter,mem_univ,ha,hb,ea,eb,true_and]
    omega
  have le : #F ≤ d*#(annulus G v r t) := by
    apply count_once F (G:=G) _ _ _ _ (fun p hp => (ends p hp).2)
    · intro p hp
      obtain ⟨i,_,hh⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hh).2
    · exact fun a b h h' => (ends _ h).1.not_ge (ends _ h').1.le
    · intro S hs hn
      by_contra! bad
      exact hd ⟨S,hs,hn,bad⟩
  have dis : Set.PairwiseDisjoint (↑(range t) : Set ℕ) (fun i => crossing G v (r+i)) := by
    intro i _ j _ ne
    rw [Function.onFun,Finset.disjoint_left]
    intro p hi hj
    have hi' : G.dist v p.1 = r+i := (mem_filter.mp (mem_product.mp (mem_filter.mp hi).1).1).2.2
    have hj' : G.dist v p.1 = r+j := (mem_filter.mp (mem_product.mp (mem_filter.mp hj).1).1).2.2
    omega
  have sub : innerSet G v r ⊆ innerSet G v (r+t+1) := by
    intro x hx
    obtain ⟨a,b,c⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,b,by omega⟩
  have hR : (#(annulus G v r t):ℝ) = size G v (r+t+1) - size G v r := by
    rw [annulus,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    rfl
  unfold F at le
  rw [card_biUnion dis] at le
  rw [← hR]
  exact_mod_cast le

lemma grow_prefix {v : V} {a : ℝ} (ha : 0 < a)
    (hd : a*((2*k+1:ℕ):ℝ)^2*d ≤ 2*(n:ℝ))
    (hn : 0 < n) (hb : Fast G v k n) (t : ℕ) (ht : r+t ≤ k)
    (thin : ∀ u ≤ t, ¬∃ S ⊆ annulus G v r u, CoreSet G d S) :
    size G v r * (1+a)^t ≤ size G v (r+t+1) := by
  let T (u : ℕ) := size G v r + a*∑ i ∈ range u, size G v (r+i+1)
  have cap (u : ℕ) (hu : u ≤ t) : T u ≤ size G v (r+u+1) := by
    by_cases hz : u = 0
    · simpa [T,hz] using size_mono (G:=G) v (show r ≤ r+1 by omega)
    have cost : 2*(n:ℝ)*(∑ i ∈ range u, size G v (r+i+1)) <
        ((2*k+1:ℕ):ℝ)^2 * (∑ i ∈ range u, (#(crossing G v (r+i)):ℝ)) := by
      rw [mul_sum,mul_sum]
      exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hz) fun i hi =>
        hb (r+i) (by have := mem_range.mp hi; omega)
    have lim := mul_le_mul_of_nonneg_left (cumulative v r u (thin u hu))
      (sq_nonneg ((2*k+1:ℕ):ℝ))
    have bd := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr
      (size_mono (G:=G) v (show r ≤ r+u+1 by omega)))
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hn)
    unfold T
    linarith only [mul_lt_mul_of_pos_left (cost.trans_le lim) ha,bd]
  suffices h : ∀ u ≤ t, size G v r * (1+a)^u ≤ T u from (h t le_rfl).trans (cap t le_rfl)
  intro u
  induction u with
  | zero => simp [T]
  | succ u ih =>
    intro hu
    have low := ih (by omega)
    have le := mul_le_mul_of_nonneg_left (low.trans (cap u (by omega))) ha.le
    unfold T at *
    rw [sum_range_succ,pow_succ]
    linarith only [low,le]

lemma pack_forced {v : V} {a : ℝ} (ha : 0 < a)
    (hd : a*((2*k+1:ℕ):ℝ)^2*d ≤ 2*(n:ℝ))
    (hn : 0 < n) (hb : Fast G v k n) (hr : r ≤ k+1) (hp : 0 < size G v r)
    (short : log (size G v (k+1)) - log (size G v r) <
      ((k:ℝ)-r-2*h)*log (1+a)) {U : Finset V}
    (sub : innerSet G v (k+1) \ innerSet G v r ⊆ U) : Packs G d (h+1) U := by
  induction h using Nat.strong_induction_on generalizing r U with
  | ind h ih =>
    have hl := log_pos (show 1 < 1+a by linarith)
    have le := log_le_log hp (size_mono (G:=G) v hr)
    have hr' : r < k := by
      by_contra! hh
      have hx : (k:ℝ) ≤ r := by exact_mod_cast hh
      exact (not_le.mpr short) (le_trans (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [Nat.cast_nonneg (α:=ℝ) h]) hl.le) (sub_nonneg.mpr le))
    have growth (t : ℕ) (ht : r+t ≤ k)
        (thin : ∀ u ≤ t, ¬∃ S ⊆ annulus G v r u, CoreSet G d S) :
        (t:ℝ)*log (1+a) ≤ log (size G v (r+t+1)) - log (size G v r) := by
      have hh := log_le_log (by positivity) (grow_prefix ha hd hn hb t ht thin)
      rw [log_mul hp.ne' (by positivity),log_pow] at hh
      linarith only [hh]
    have bad : ∃ t, r+t ≤ k ∧ ∃ S ⊆ annulus G v r t, CoreSet G d S := by
      by_contra! good
      have lb := growth (k-r) (by omega) (by
        intro u hu
        rintro ⟨S,hs,hc⟩
        exact good u (by omega) S hs hc)
      rw [Nat.add_sub_of_le hr'.le,Nat.cast_sub hr'.le] at lb
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) hl.le]
    let t := Nat.find bad
    obtain ⟨ht,S,hs,hc⟩ := Nat.find_spec bad
    change r+t ≤ k at ht
    change S ⊆ annulus G v r t at hs
    have incl : S ⊆ U := by
      intro x hx
      obtain ⟨hin,hout⟩ := mem_sdiff.mp (hs hx)
      obtain ⟨a,b,c⟩ := mem_filter.mp hin
      exact sub (mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,b,by omega⟩,hout⟩)
    refine ⟨S,incl,hc,?_⟩
    cases h with
    | zero => trivial
    | succ h =>
      have lb : ((t:ℝ)-1)*log (1+a) ≤ log (size G v (r+t+1)) - log (size G v r) := by
        by_cases ht' : t = 0
        · rw [ht',Nat.cast_zero,zero_sub]
          exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hl.le)
            (sub_nonneg.mpr (log_le_log hp (size_mono v (by omega))))
        have g := growth (t-1) (by omega) (by
          intro u hu hu'
          exact Nat.find_min bad (show u < t by omega) ⟨by omega,hu'⟩)
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at g
        exact g.trans (sub_le_sub (log_le_log
          (hp.trans_le (size_mono v (by omega))) (size_mono v (by omega))) le_rfl)
      apply ih h (by omega) (r:=r+t+1) (by omega) (hp.trans_le (size_mono v (by omega)))
      · push_cast at short ⊢
        linarith only [lb,short]
      · intro x hx
        obtain ⟨hin,hout⟩ := mem_sdiff.mp hx
        refine mem_sdiff.mpr ⟨sub (mem_sdiff.mpr ⟨hin,?_⟩),fun h => hout (mem_sdiff.mp (hs h)).1⟩
        intro hy
        obtain ⟨a,b,c⟩ := mem_filter.mp hy
        exact hout (mem_filter.mpr ⟨a,b,by omega⟩)

def allowance (k n d h : ℕ) :=
  5*(2*k+1)^2*d + (5+4*((2*k+1+15)/16)+4*h)*n ≤ 2*k*n

lemma rate (hn : 0 < n) (hc : allowance k n d h) :
    ∃ a : ℝ, 0 < a ∧ a*((2*k+1:ℕ):ℝ)^2*d ≤ 2*(n:ℝ) ∧
      5 ≤ ((k:ℝ)-↑(2*((2*k+1+15)/16):ℕ)-2*h)*log (1+a) := by
  let j := (2*k+1+15)/16
  let L := (k:ℝ)-↑(2*j:ℕ)-2*h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 5*((2*k+1:ℕ):ℝ)^2*d ≤ (2*L-5)*n := by
    have h' : 5*((2*k+1:ℕ):ℝ)^2*d + (5+4*(j:ℝ)+4*h)*n ≤ 2*(k:ℝ)*n := by
      unfold allowance at hc
      unfold j
      exact_mod_cast hc
    unfold L
    push_cast at *
    linarith only [h']
  have hp : 0 < 2*L-5 := by
    have h0 : 0 ≤ 2*L-5 := nonneg_of_mul_nonneg_left (le_trans (by positivity) hd) hn'
    have ne : 2*L-5 ≠ 0 := by
      intro he
      have he' : 2*(k:ℝ) = 4*(j:ℝ)+4*h+5 := by
        unfold L at he
        push_cast at he
        linarith
      have : 2*k = 4*j+4*h+5 := by exact_mod_cast he'
      omega
    exact lt_of_le_of_ne h0 (Ne.symm ne)
  refine ⟨10/(2*L-5),by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [hd]
  · change 5 ≤ L*log (1+10/(2*L-5))
    have ha : 0 < 10/(2*L-5) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_log_one_add_of_nonneg ha.le)
      (show 0 ≤ L by linarith))
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
    field_simp
    linarith

lemma packed_shells (hk : 41 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    (hc : allowance k n d h) {v : V} (hb : Fast G v k n) :
    Packs G d (h+1) (innerSet G v (k+1) \ innerSet G v (2*((2*k+1+15)/16))) := by
  let j := (2*k+1+15)/16
  have hj : 2*j ≤ k := by unfold j; omega
  have : Nonempty V := ⟨v⟩
  have hp : 0 < n := Fintype.card_pos.trans_le hn
  obtain ⟨a,ha,hd,hl⟩ := rate hp hc
  obtain ⟨pos,cap⟩ := log_window hb hn hj (by unfold j; omega)
  exact pack_forced ha hd hp hb (by omega : 2*j ≤ k+1) pos
    ((cap (k+1) (by omega)).trans_le (le_trans (by norm_num) hl)) (Subset.refl _)

theorem critical_packs (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hc : Critical G k) (cost : allowance k (Fintype.card V) d h) (v : V) :
    Packs G d (h+1) (innerSet G v (k+1) \ innerSet G v (2*((2*k+1+15)/16))) :=
  packed_shells hk le_rfl cost (fast (hard_balls hc hg v))

lemma can_peel (hk : 41 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    (cost : allowance k n d h) (no : ¬Packs G d (h+1) univ) (v : V) :
    ¬Fast G v k n := by
  intro hb
  exact no (pack_map .refl (packed_shells hk hn cost hb) fun _ _ => mem_univ _)

theorem packing_bound (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (cost : allowance k (Fintype.card V) d h) (no : ¬Packs G d (h+1) univ) :
    Sharp G k := by
  unfold Sharp budget
  rw [div_pow,sq (Fintype.card V:ℝ)]
  apply peel_by hg le_rfl
  intro X i h J e le
  obtain ⟨v⟩ := h
  exact Or.inl ⟨v,can_peel hk le cost (fun hp =>
    no (pack_map e hp fun _ _ => mem_univ _)) v⟩

theorem degenerate (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : Degenerate G d)
    (cost : allowance k (Fintype.card V) d 0) : Sharp G k := by
  apply packing_bound hk hg cost
  rintro ⟨S,_,⟨hne,large⟩,_⟩
  obtain ⟨x,hx,small⟩ := hd S hne
  exact (large x hx).not_ge small

theorem eighth (hk : 81 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hd : Degenerate G d) (bound : 8*(2*k+1)*d ≤ Fintype.card V) : Sharp G k := by
  apply degenerate (by omega) hg hd
  have room : 5*(2*k+1) + 8*(5+4*((2*k+1+15)/16)) ≤ 8*(2*k) := by omega
  unfold allowance
  linarith only [Nat.mul_le_mul_right (Fintype.card V) room, Nat.mul_le_mul_left (2*k+1) bound]

omit [Fintype V] in
lemma hit_packing {U X : Finset V} (hp : Packs G d h U)
    (hit : ∀ S : Finset V, CoreSet G d S → (S ∩ X).Nonempty) : h ≤ #(U ∩ X) := by
  induction h generalizing U with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    obtain ⟨S,sub,hs,rest⟩ := hp
    obtain ⟨x,hx⟩ := hit S hs
    obtain ⟨xs,xx⟩ := mem_inter.mp hx
    have lt : (U \ S) ∩ X ⊂ U ∩ X := by
      refine ⟨fun _ h => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩,?_⟩
      intro bad
      exact (mem_sdiff.mp (mem_inter.mp (bad (mem_inter.mpr ⟨sub xs,xx⟩))).1).2 xs
    exact (ih rest).trans_lt (card_lt_card lt)

theorem after_deletion (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (cost : allowance k (Fintype.card V) d h) (X : Finset V) (few : #X ≤ h)
    (hd : ∀ S : Finset V, Disjoint S X → S.Nonempty → ∃ x ∈ S, #(row G S x) ≤ d) :
    Sharp G k := by
  apply packing_bound hk hg cost
  intro hp
  have hit (S : Finset V) (hs : CoreSet G d S) : (S ∩ X).Nonempty := by
    by_contra hh
    obtain ⟨x,hx,le⟩ := hd S (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hh)) hs.1
    exact (hs.2 x hx).not_ge le
  have bad := (hit_packing hp hit).trans ((card_le_card inter_subset_right).trans few)
  omega

theorem mixed (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1)) (hd : DenseInput k)
    (low : ∀ {X : Type} [Fintype X] (J : SimpleGraph X), (J ↪g G) →
      (∃ v, (6*k-1)*J.degree v ≤ 4*Fintype.card X) →
      (∃ w, 100*#(radii J w k (Fintype.card V)) + 250 ≤ 7*(2*k+1)) ∨
      ∃ d h, allowance k (Fintype.card V) d h ∧ ¬Packs J d (h+1) univ) :
    Sharp G k := by
  unfold Sharp budget
  rw [div_pow,sq (Fintype.card V:ℝ)]
  apply peel_by hg le_rfl
  intro X i h J e le
  by_cases small : ∃ v, (6*k-1)*J.degree v ≤ 4*Fintype.card X
  · rcases low J e small with ⟨v,hv⟩|⟨d,m,hcost,no⟩
    · exact Or.inl ⟨v,fun hb => (many_radii hk hb le).not_ge hv⟩
    obtain ⟨v⟩ := h
    exact Or.inl ⟨v,can_peel hk le hcost no v⟩
  push Not at small
  have hh : OddGirthAtLeast J (2*k+1) := by
    intro x w hw ho
    have hl := Walk.length_map e.toHom w
    exact hl ▸ hg _ (w.map e.toHom) (hw.map e.injective) (by rwa [hl])
  obtain ⟨f,hf⟩ := hd J hh small
  exact Or.inr (mapped (by omega) hf)

end MasterThesis.Layers.Bridge
