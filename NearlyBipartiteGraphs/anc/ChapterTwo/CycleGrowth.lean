module
public import ChapterTwo.BicliqueCuts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset Real
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {k n : ℕ}

def rooted (G : SimpleGraph V) (B : Finset V) : ℝ := ∑ y ∈ B, (fourAt G y:ℝ)

lemma penalty {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (c : ℕ) :
    (c:ℝ) ≤ 1 + R/(2*b) + b/(2*R)*(↑(c*(c-1)):ℝ) := by
  cases c with
  | zero => simp; positivity
  | succ c =>
    rw [Nat.succ_sub_one]
    push_cast
    field_simp
    linarith only [sq_nonneg (b*c-R),show 0 ≤ b^2*c by positivity]

lemma point_bound (G : SimpleGraph V) (A B : Finset V) {R : ℝ} (hR : 0 < R)
    (y : V) (hy : y ∈ B) :
    (∑ z ∈ B, #(row G A y ∩ row G A z):ℕ) ≤
      (#A:ℝ) + #B + R/2 + (#B:ℝ)/(2*R)*fourAt G y := by
  have hb : (0:ℝ) < #B := by exact_mod_cast card_pos.mpr ⟨y,hy⟩
  have bound (z : V) (_ : z ∈ B.erase y) :
      (#(row G A y ∩ row G A z):ℝ) ≤
      1+R/(2*#B) + (#B:ℝ)/(2*R)*(↑(common G y z * (common G y z - 1)):ℝ) := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (penalty hR hb (common G y z))
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (mem_filter.mp a).2,
      (mem_neighborFinset _ _ _).mpr (mem_filter.mp b).2⟩
  have le := sum_le_sum bound
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at le
  have c : (#(B.erase y):ℝ)*(1+R/(2*#B)) ≤ #B + R/2 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (erase_subset y B))) (by positivity))
    field_simp
    linarith
  have f : ∑ z ∈ B.erase y, (↑(common G y z * (common G y z - 1)):ℝ) ≤ fourAt G y := by
    unfold fourAt
    rw [Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_univ _)) fun _ _ _ =>
      by positivity
  have d : (#(row G A y):ℝ) ≤ #A := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  rw [Nat.cast_sum,← add_sum_erase _ _ hy,inter_self]
  linarith only [le,c,d,mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (#B:ℝ)/(2*R))]

lemma rectangle_energy (G : SimpleGraph V) (A B : Finset V) {R : ℝ} (hR : 0 < R) :
    ((∑ x ∈ A, #(row G B x):ℕ):ℝ)^2 ≤
      (#A:ℝ)*#B*(#A+#B+R/2+rooted G B/(2*R)) := by
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) (fun x => #(row G B x))
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  rw [walks_two] at cs
  have h := sum_le_sum (point_bound G A B hR)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← rooted] at h
  rw [← Nat.cast_pow]
  apply (Nat.cast_le.mpr cs).trans
  rw [Nat.cast_mul,Nat.cast_sum]
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

lemma price {b z B c e f : ℝ} (hb : 0 < b) (hz : b < z) (hB : z ≤ B)
    (hc : 0 < c) (hf : 0 ≤ f) (cost : c*z < e)
    (upper : e^2 ≤ (z-b)*(B-z)*f) :
    c^2*(4/(log B-log b)^2-1) ≤ f := by
  have h := hz.trans_le hB
  have p := hb.trans hz
  have q := hb.trans h
  have gap : 2*(B-b)/(B+b) ≤ log B-log b := by
    have le := le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr h.le) hb.le)
    rw [show 1+(B-b)/b = B/b by field_simp; ring,log_div q.ne' hb.ne'] at le
    apply le_trans _ le
    have hh : 0 < (B-b)/b+2 := by linarith [div_nonneg (sub_nonneg.mpr h.le) hb.le]
    field_simp
    linarith
  have hd := sub_pos.mpr h
  have h1 : 4*b*B*(z-b)*(B-z) ≤ z^2*(B-b)^2 := by
    linarith only [sq_nonneg (z*(B+b)-2*b*B)]
  have h2 := (pow_le_pow_left₀ (by positivity) cost.le 2).trans upper
  have h3 : 4*b*B*c^2 ≤ f*(B-b)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h1 hf,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*b*B by positivity)]
  have gx : 0 < 2*(B-b)/(B+b) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ gx.le gap 2)) le_rfl) (sq_nonneg c))
  field_simp
  linarith only [h3]

lemma tangent {t : ℝ} (ht : 0 < t) : 48/729 - (32/19683)*t ≤ 16/t^2 := by
  field_simp
  linarith only [mul_nonneg (sq_nonneg (t-27)) (show 0 ≤ 2*t+27 by positivity)]

lemma linear_price {g n L F s : ℝ} (hg : 221 ≤ g) (hn : 0 < n) (hl : 0 < L)
    (h : (2*n/g^2)^2*(4/L^2-1) ≤ s + (n/g)^2/50/2 + F/(2*((n/g)^2/50))) :
    0.05575*(n/g)^2 ≤ s + 25*F/(n/g)^2 + 0.001626*(n/g)^2*g*L := by
  have gp : 0 < g := by linarith
  have le : 4/g^2 ≤ 48/729 - (0.05575+0.01) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hq := tangent (mul_pos gp hl)
  have he : (2*n/g^2)^2*(4/L^2-1) =
      (n/g)^2*(16/(g*L)^2 - 4/g^2) := by field_simp; ring
  rw [he,show F/(2*((n/g)^2/50)) = 25*F/(n/g)^2 by ring] at h
  have bound : 0.05575+0.01-0.001626*g*L ≤ 16/(g*L)^2 - 4/g^2 := by
    linarith only [hq,le,mul_pos gp hl]
  linarith only [h,mul_le_mul_of_nonneg_left bound (sq_nonneg (n/g))]

lemma layer_price (hk : 221 ≤ 2*k+1) (hn : 0 < n) {v : V} (hb : Fast G v k n)
    (i : ℕ) (hi : i < k) (hp : 0 < size G v i) :
    let g := ((2*k+1:ℕ):ℝ)
    let a := ((n:ℝ)/g)^2
    0.05575*a ≤ size G v (i+2)-size G v i + 25*rooted G (layer G v i)/a +
      0.001626*a*g*(log (size G v (i+2))-log (size G v i)) := by
  intro g a
  have ha : 0 < a := by unfold a g; positivity
  have hg : 221 ≤ g := by unfold g; exact_mod_cast hk
  have hpos : 0 < g := by linarith
  have hz := (step hb i hi).1
  have hB := size_mono (G:=G) v (show i+1 ≤ i+2 by omega)
  apply linear_price hg (by positivity) (sub_pos.mpr (log_lt_log hp (hz.trans_le hB)))
  have cost : 2*(n:ℝ)/g^2 * size G v (i+1) < #(crossing G v i) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm (#(crossing G v i):ℝ)]
    exact hb i hi
  apply price hp hz hB (by positivity) _ cost
  · have h := rectangle_energy G (layer G v (i+1)) (layer G v i)
      (show 0 < a/50 by positivity)
    rw [← swap_rows _ (layer G v i),← rows,← size_step,← size_step] at h
    rw [mul_comm (size G v (i+2)-size G v (i+1)) (size G v (i+1)-size G v i),
      sub_add_sub_cancel] at h
    exact h
  · have h : 0 ≤ rooted G (layer G v i) := by unfold rooted; positivity
    have : 0 ≤ size G v (i+2) - size G v i := sub_nonneg.mpr (hz.le.trans hB)
    positivity

lemma rooted_sum (G : SimpleGraph V) (v : V) (j k : ℕ)
    (hj : j = 2*((2*k+1+15)/16)) :
    ∑ i ∈ Ico j k, rooted G (layer G v i) ≤ (outerFours G v k:ℝ) := by
  have dis : Set.PairwiseDisjoint (↑(Ico j k) : Set ℕ) (layer G v) := by
    intro i _ l _ ne
    rw [Function.onFun,Finset.disjoint_left]
    intro x hx hy
    exact ne ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2)
  have sub : (Ico j k).biUnion (layer G v) ⊆ outer G v k := by
    intro x hx
    obtain ⟨i,hi,hl⟩ := mem_biUnion.mp hx
    obtain ⟨reach,eq⟩ := (mem_filter.mp hl).2
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    simp only [outer,innerSet,mem_sdiff,mem_filter,mem_univ,reach,eq,true_and]
    omega
  unfold rooted outerFours
  rw [← sum_biUnion dis,Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity

lemma price_sum (hk : 221 ≤ 2*k+1) (hn : Fintype.card V ≤ n) {v : V} (hb : Fast G v k n) :
    let g := ((2*k+1:ℕ):ℝ)
    let a := ((n:ℝ)/g)^2
    0.05575*a*(0.363*g) ≤ 2*n + 25*outerFours G v k/a + 0.001626*a*g*9.76 := by
  intro g a
  let j := 2*((2*k+1+15)/16)
  have hj : j ≤ k := by unfold j; omega
  have : Nonempty V := ⟨v⟩
  have hp : 0 < n := Fintype.card_pos.trans_le hn
  have ha : 0 < a := by unfold a g; positivity
  have gp : 0 < g := by unfold g; positivity
  obtain ⟨pos,cap⟩ := log_window hb hn hj (by omega)
  let b := size G v
  let f (i : ℕ) := b i+b (i+1)
  let l (i : ℕ) := log (b i)+log (b (i+1))
  have point (i : ℕ) (hi : i ∈ Ico j k) : 0.05575*a ≤ f (i+1)-f i +
      (25/a)*rooted G (layer G v i) + (0.001626*a*g)*(l (i+1)-l i) := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have h := layer_price hk hp hb i h2 (pos.trans_le (size_mono v h1))
    change 0.05575*a ≤ b (i+2)-b i + 25*rooted G (layer G v i)/a +
      0.001626*a*g*(log (b (i+2))-log (b i)) at h
    unfold f l
    rw [div_mul_eq_mul_div]
    linarith only [h]
  have total := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_Ico_sub f hj,sum_Ico_sub l hj] at total
  have len : 0.363*g ≤ (#(Ico j k):ℝ) := by
    have h : 363*g ≤ 1000*(#(Ico j k):ℝ) := by
      rw [Nat.card_Ico]
      unfold g
      exact_mod_cast (show 363*(2*k+1) ≤ 1000*(k-j) by unfold j; omega)
    linarith
  have volume : f k - f j ≤ 2*(n:ℝ) := by
    unfold f b
    linarith only [size_le G v k,size_le G v (k+1),Nat.cast_le (α:=ℝ) |>.mpr hn,
      size_nonneg G v j,size_nonneg G v (j+1)]
  have logs : l k - l j ≤ 9.76 := by
    have h := log_le_log pos (size_mono (G:=G) v (show j ≤ j+1 by omega))
    change log (b j) ≤ log (b (j+1)) at h
    have h1 : log (b k) - log (b j) < 4.88 := cap k hj
    have h2 : log (b (k+1)) - log (b j) < 4.88 := cap (k+1) (by omega)
    unfold l
    linarith only [h,h1,h2]
  have cycles := mul_le_mul_of_nonneg_left (rooted_sum G v j k rfl) (show 0 ≤ 25/a by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at cycles
  rw [div_mul_eq_mul_div] at total
  linarith only [total,volume,cycles,mul_le_mul_of_nonneg_right len
    (show 0 ≤ 0.05575*a by positivity),mul_le_mul_of_nonneg_left logs
    (show 0 ≤ 0.001626*a*g by positivity)]

lemma price_limit {g n F : ℝ} (hg : 0 < g) (hn : 4000*g ≤ n)
    (price : 0.05575*(n/g)^2*(0.363*g) ≤
      2*n + 25*F/(n/g)^2 + 0.001626*(n/g)^2*g*9.76) :
    n^4 < 6500*g^3*F := by
  have hp : 0 < n := by linarith
  field_simp at price
  linarith only [price,mul_le_mul_of_nonneg_left hn (show 0 ≤ n^3 by positivity),
    show 0 < n^4 by positivity]

theorem far_fours (hk : 221 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    (hs : 4000*(2*k+1) ≤ n) {v : V} (hb : Fast G v k n) :
    n^4 < 6500*(2*k+1)^3*outerFours G v k := by
  have bound : 4000*((2*k+1:ℕ):ℝ) ≤ n := by exact_mod_cast hs
  have h := price_limit (by positivity) bound (price_sum hk hn hb)
  exact_mod_cast h

lemma fours_map (e : H ↪g G) : orderedFours H ≤ orderedFours G := by
  have point (x : W) : fourAt H x ≤ fourAt G (e x) := by
    have sub : (univ.erase x).image e ⊆ univ.erase (e x) := by
      intro y hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨e.injective.ne (mem_erase.mp hw).1,mem_univ _⟩
    unfold fourAt
    apply le_trans _ (sum_le_sum_of_subset sub)
    rw [sum_image e.injective.injOn]
    exact sum_le_sum fun y _ => Nat.mul_le_mul (common_map e x y)
      (Nat.sub_le_sub_right (common_map e x y) _)
  unfold orderedFours
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (univ.image e)))
  rw [sum_image e.injective.injOn]
  exact sum_le_sum fun x _ => point x

theorem cycle_bound (hk : 221 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hn : 4000*(2*k+1) ≤ Fintype.card V)
    (lim : 6500*(2*k+1)^3*orderedFours G ≤ (Fintype.card V)^4) : Sharp G k := by
  unfold Sharp budget
  rw [div_pow,sq (Fintype.card V:ℝ)]
  apply peel_by hg le_rfl
  intro W i ne H e le
  obtain ⟨v⟩ := ne
  refine Or.inl ⟨v,fun fast => ?_⟩
  have sub : outerFours H v k ≤ orderedFours H := sum_le_sum_of_subset (subset_univ _)
  exact (far_fours hk le hn fast).not_ge
    ((Nat.mul_le_mul_left _ (sub.trans (fours_map e))).trans lim)

theorem unit_fours {ε : ℝ} (hp : 0 < ε) (hx : 221 ≤ ε * Fintype.card V)
    (hg : LowerBound.OddLong G (ε * Fintype.card V))
    (he : 4040*ε ≤ 1) (small : 6700*ε^3*orderedFours G ≤ Fintype.card V) :
    Covered G true (1/ε^2) := by
  let n := Fintype.card V
  let t := ⌈(ε*n-1)/2⌉₊
  let g := 2*t+1
  have ge : ε*n ≤ g := by
    unfold g
    push_cast
    linarith [show (ε*n-1)/2 ≤ t from Nat.le_ceil _]
  have h0 : 221 ≤ ε*n := hx
  have ht : 221 ≤ 2*t+1 := by exact_mod_cast h0.trans ge
  have le : (g:ℝ) ≤ 1.01*ε*n := by
    have hh : (t:ℝ) < (ε*n-1)/2+1 := Nat.ceil_lt_add_one (by linarith)
    unfold g
    push_cast
    linarith
  have odd : OddGirthAtLeast G (2*t+1) := by
    intro v w hw ho
    have h := hg v w hw ho
    obtain ⟨k,hk⟩ := ho
    rw [hk] at h
    push_cast at h
    have hki : t ≤ k := Nat.ceil_le.mpr (by unfold n; linarith)
    omega
  have result : Sharp G t := by
    apply cycle_bound ht odd
    · have hs : 4000*(g:ℝ) ≤ n := by
        linarith only [le,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n)]
      exact_mod_cast hs
    have hs : 6500*(g:ℝ)^3*orderedFours G ≤ (n:ℝ)^4 := by
      have ha := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) le 3) (Nat.cast_nonneg (α:=ℝ) (orderedFours G))
      change 6700*ε^3*orderedFours G ≤ n at small
      have hb := mul_le_mul_of_nonneg_right small (show 0 ≤ (n:ℝ)^3 by positivity)
      linarith only [ha,hb,show 0 ≤ (n:ℝ)^4 by positivity]
    exact_mod_cast hs
  apply Covered.weaken result
  change ((n:ℝ)/g)^2 ≤ _
  rw [← one_pow 2,← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_iff₀ (by unfold g; positivity) hp).mpr (by linarith)) _

theorem distributed (hk : 221 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hs : 4000*(2*k+1) ≤ Fintype.card V) (bad : ¬Sharp G k) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧ Nonempty (H ↪g G) ∧
      OddGirthAtLeast H (2*k+1) ∧ ¬Sharp H k ∧ Expands H k (Fintype.card V) ∧
      (¬∃ f : W → Fin (2*(2*k)), Ladder.Valid H f) ∧
      (∀ v, Fast H v k (Fintype.card V) ∧
        7*(2*k+1) < 100*#(radii H v k (Fintype.card V)) + 250 ∧
        (∀ d h, allowance k (Fintype.card V) d h → Packs H d (h+1) (outer H v k)) ∧
        (Fintype.card V)^4 < 6500*(2*k+1)^3*outerFours H v k) ∧
      ∀ (J : SimpleGraph W) p μ a, Bicliques H J p →
        fits k (Fintype.card V) μ 0 (a*(μ+3)) p → TwoPacking J (μ+1) (a+1) univ := by
  obtain ⟨W,i,H,ne,⟨e⟩,odd,fail,exp,no,all⟩ := residual hk hg hs bad
  have le := Fintype.card_le_of_injective e e.injective
  refine ⟨W,i,H,ne,⟨e⟩,odd,fail,exp,no,?_,?_⟩
  · intro v
    obtain ⟨fast,many,pack,_⟩ := all v
    exact ⟨fast,many,pack,far_fours hk le hs fast⟩
  · obtain ⟨v⟩ := ne
    exact fun _ _ _ _ cover lim =>
      disjoint_two (by omega) le (all v).1 cover (.inl (by omega)) lim

end MasterThesis.Layers.Bridge
