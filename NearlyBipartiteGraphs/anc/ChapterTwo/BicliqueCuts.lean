module
public import ChapterTwo.LayerGrowth
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {k n μ r p : ℕ} {J : SimpleGraph V}

omit [Fintype V] in
/-- Every edge of G absent from J lies in one of p complete bipartite subgraphs of G. -/
def Bicliques (G J : SimpleGraph V) (p : ℕ) :=
  ∃ A B : Fin p → Set V,
    (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, G.Adj x y) ∧
    ∀ x y, G.Adj x y → ¬J.Adj x y →
      ∃ i, (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i)

omit [Fintype V] [Fintype W] in
lemma restrict_cover (e : H ↪g G) (h : Bicliques G J p) : Bicliques H (J.comap e) p := by
  obtain ⟨A,B,edges,cover⟩ := h
  refine ⟨fun i => e ⁻¹' A i,fun i => e ⁻¹' B i,?_,?_⟩
  · exact fun i x hx y hy => e.map_adj_iff.mp (edges i _ hx _ hy)
  exact fun x y a b => cover _ _ (e.map_adj_iff.mpr a) b

def skipped (G J : SimpleGraph V) (v : V) (u : ℕ) :=
  (range u).filter fun j => ∃ z ∈ crossing G v (2*j+2), ¬J.Adj z.1 z.2

lemma skipped_le (h : Bicliques G J p) (v : V) (u : ℕ) :
    #(skipped G J v u) ≤ p := by
  obtain ⟨A,B,edges,cover⟩ := h
  let T := skipped G J v u
  have label (j : ↥T) : ∃ i : Fin p, ∃ z ∈ crossing G v (2*j.val+2),
      (z.1 ∈ A i ∧ z.2 ∈ B i) ∨ (z.1 ∈ B i ∧ z.2 ∈ A i) := by
    have hh := j.property
    simp only [T,skipped,mem_filter] at hh
    obtain ⟨z,hz,ne⟩ := hh.2
    obtain ⟨i,hi⟩ := cover _ _ (mem_filter.mp hz).2 ne
    exact ⟨i,z,hz,hi⟩
  choose f z hz side using label
  have not_lt (i j : ↥T) (eq : f i = f j) : ¬i.val < j.val := by
    intro lt
    have a : G.dist v (z i).1 = 2*i.val+2 :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp (hz i)).1).1).2.2
    have b : G.dist v (z j).1 = 2*j.val+2 :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp (hz j)).1).1).2.2
    have c : G.dist v (z j).2 = 2*j.val+2+1 :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp (hz j)).1).2).2.2
    have near : G.Adj (z i).1 (z j).1 ∨ G.Adj (z i).1 (z j).2 := by
      have s := side i
      rw [eq] at s
      rcases s with ⟨x,_⟩|⟨x,_⟩ <;> rcases side j with ⟨y,w⟩|⟨y,w⟩
      · exact .inr (edges _ _ x _ w)
      · exact .inl (edges _ _ x _ y)
      · exact .inl (edges _ _ y _ x).symm
      · exact .inr (edges _ _ w _ x).symm
    rcases near with e|e <;>
      have le := e.reachable.dist_triangle_right v <;>
      rw [dist_eq_one_iff_adj.mpr e] at le <;> omega
  have inj : Function.Injective f := fun i j eq =>
    Subtype.ext (le_antisymm (le_of_not_gt (not_lt j i eq.symm)) (le_of_not_gt (not_lt i j eq)))
  simpa [T] using Fintype.card_le_of_injective f inj

lemma high_root (hk : 41 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    {v : V} (hb : Fast G v k n) : ∃ w, n < 4*(2*k+1)*G.degree w := by
  have le := many_radii hk hb hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(radii G v k n) by omega)
  obtain ⟨w,hw,_⟩ := mem_image.mp (mem_inter.mp hi).2
  exact ⟨w,(mem_filter.mp hw).2⟩

lemma start_growth (hk : 41 ≤ 2*k+1) (hn : 0 < n) {v : V} (hb : Fast G v k n)
    (start : 209 ≤ 2*k+1 ∨ n < 4*(2*k+1)*G.degree v) :
    factor n ↑(2*k+1:ℕ) * profile (7/6) ≤ size G v 2 := by
  let g := ((2*k+1:ℕ):ℝ)
  have hg : 41 ≤ g := by unfold g; exact_mod_cast hk
  have pos : 0 < g := by linarith
  rcases start with large|high
  · have hl : 209 ≤ g := by unfold g; exact_mod_cast large
    apply le_trans _ (seed hn hb 1 (by omega))
    change factor n g * profile (7/6) ≤ 2*(n:ℝ)/g^2 * (↑(1:ℕ):ℝ)^2
    rw [Nat.cast_one]
    unfold factor profile
    field_simp
    linarith
  have sub : G.neighborFinset v ⊆ innerSet G v 2 := by
    intro w hw
    have adj : G.Adj v w := by simpa only [mem_neighborFinset] using hw
    exact mem_filter.mpr ⟨mem_univ _,adj.reachable,by rw [dist_eq_one_iff_adj.mpr adj]; decide⟩
  have hd : (n:ℝ) < 4*g*G.degree v := by unfold g; exact_mod_cast high
  have le := card_le_card sub
  rw [card_neighborFinset_eq_degree] at le
  apply le_trans _ (Nat.cast_le.mpr le)
  change factor n g * profile (7/6) ≤ (G.degree v:ℝ)
  have sq : 1681 ≤ g^2 := by nlinarith
  unfold factor profile
  field_simp
  linarith only [hd,mul_le_mul_of_nonneg_right sq (show 0 ≤ g*G.degree v by positivity),
    show 0 ≤ g*G.degree v by positivity]

lemma accumulated (hk : 41 ≤ 2*k+1) (hn : 0 < n)
    (X : Finset V) (hc : SparsePairs (avoid J X) μ r) {v : V} (hb : Fast G v k n)
    (start : 209 ≤ 2*k+1 ∨ n < 4*(2*k+1)*G.degree v)
    (u : ℕ) (hu : 2*u < k) :
    let g := ((2*k+1:ℕ):ℝ)
    ∃ t : ℝ, 1 ≤ t ∧ 2*(n:ℝ)*(u+7/6:ℝ) ≤ 2*n*t +
      27*g*((μ+2*r+1:ℝ)*u + 4*mass G v X (2*u+2)) + 2*n*#(skipped G J v u) ∧
      factor n g * profile t ≤ size G v (2*u+2) := by
  intro g
  have hg : 41 ≤ g := by unfold g; exact_mod_cast hk
  have pos : 0 < g := by linarith
  induction u with
  | zero =>
    refine ⟨7/6,by norm_num,?_,start_growth hk hn hb start⟩
    rw [Nat.cast_zero,zero_add,mul_zero,zero_add]
    unfold mass
    linarith only [show (0:ℝ) ≤ 27*g*(4*#(X ∩ innerSet G v (2*0+2))) by positivity,
      show (0:ℝ) ≤ 2*n*#(skipped G J v 0) by positivity]
  | succ u ih =>
    obtain ⟨t,ht,le,low⟩ := ih (by omega)
    have sub : skipped G J v u ⊆ skipped G J v (u+1) :=
      by
        intro i hi
        simp only [skipped,mem_filter,mem_range] at hi ⊢
        exact ⟨by omega,hi.2⟩
    rw [Nat.mul_succ,Nat.cast_succ]
    by_cases good : ∀ z ∈ crossing G v (2*u+2), J.Adj z.1 z.2
    · obtain ⟨q,hq,wt,step⟩ := take_step hn X hc hb (by omega : 2*u+2 < k) ht good low
      refine ⟨t+q,by linarith,?_,step⟩
      change 2*(n:ℝ) ≤ 2*n*q + 27*g*(μ+2*r+1+4*(mass G v X (2*u+2+2)-mass G v X (2*u+2))) at wt
      linarith only [wt,le,mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card sub)) (Nat.cast_nonneg (α:=ℝ) n)]
    · refine ⟨t,ht,?_,low.trans (size_mono v (by omega))⟩
      have strict : skipped G J v u ⊂ skipped G J v (u+1) := by
        refine ⟨sub,fun bad => ?_⟩
        have hin : u ∈ skipped G J v (u+1) := by
          push Not at good
          simp only [skipped,mem_filter,mem_range]
          exact ⟨by omega,good⟩
        have hout := bad hin
        simp [skipped] at hout
      have inc : (#(skipped G J v u):ℝ)+1 ≤ #(skipped G J v (u+1)) := by
        exact_mod_cast (show #(skipped G J v u)+1 ≤ _ from card_lt_card strict)
      have mon := mass_mono G v X (show 2*u+2 ≤ 2*u+2+2 by omega)
      linarith only [le,mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg (α:=ℝ) n),
        mul_le_mul_of_nonneg_left mon pos.le,show 0 ≤ g*(μ+2*r+1:ℝ) by positivity]

lemma time_limit {n g u m x y t p z : ℝ} (hn : 0 < n) (hg : 0 < g)
    (hy : y ≤ x) (hz : z ≤ p) (span : g ≤ 4*u+5)
    (lim : 12*(54*g*m*u + 216*g*x + 4*n*p) ≤ n*(12*u+11))
    (wt : 2*n*(u+7/6) ≤ 2*n*t + 27*g*(m*u+4*y) + 2*n*z) :
    n < factor n g * profile t := by
  have ht : 3*g/16 ≤ t := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [mul_le_mul_of_nonneg_left hz hn.le,mul_le_mul_of_nonneg_left hy hg.le,
      lim,mul_le_mul_of_nonneg_left span hn.le,wt,hn]
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hq : (3*g/16)^3 < profile t := by
    unfold profile
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ht 3) (lt_add_of_pos_right _ hp)
  have hf : 0 < factor n g := by unfold factor; positivity
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hq hf)
  unfold factor
  field_simp
  norm_num

def fits (k n μ r x p : ℕ) :=
  let u := (k-1)/2
  12*(54*(2*k+1)*(μ+2*r+1)*u + 216*(2*k+1)*x + 4*n*p) ≤ n*(12*u+11)

lemma slow_root (hk : 41 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    (h : Bicliques G J p) (X : Finset V) (hc : SparsePairs (avoid J X) μ r)
    (lim : fits k n μ r #X p) (v : V)
    (start : 209 ≤ 2*k+1 ∨ n < 4*(2*k+1)*G.degree v) : ¬ Fast G v k n := by
  intro hb
  have : Nonempty V := ⟨v⟩
  have hp : 0 < n := Fintype.card_pos.trans_le hn
  let u := (k-1)/2
  obtain ⟨t,ht,wt,low⟩ := accumulated hk hp X hc hb start u (by unfold u; omega)
  have bound : mass G v X (2*u+2) ≤ #X := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have small : 12*(54*((2*k+1:ℕ):ℝ)*(μ+2*r+1)*u + 216*((2*k+1:ℕ):ℝ)*#X +
      4*(n:ℝ)*p) ≤ (n:ℝ)*(12*u+11) := by
    unfold fits at lim
    exact_mod_cast lim
  have l : ((2*k+1:ℕ):ℝ) ≤ 4*u+5 := by
    exact_mod_cast (show 2*k+1 ≤ 4*u+5 by unfold u; omega)
  have big := time_limit (by positivity) (by positivity) bound
    (Nat.cast_le.mpr (skipped_le h v u)) l small wt
  exact big.not_ge (low.trans ((size_le _ _ _).trans (Nat.cast_le.mpr hn)))

theorem biclique_bound (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (h : Bicliques G J p) (X : Finset V) (hc : SparsePairs (avoid J X) μ r)
    (lim : fits k (Fintype.card V) μ r #X p) : Sharp G k := by
  unfold Sharp budget
  rw [div_pow,sq (Fintype.card V:ℝ)]
  apply peel_by hg le_rfl
  intro W i ne H e hn
  let f : J.comap e ↪g J := ⟨e.toEmbedding,Iff.rfl⟩
  obtain ⟨Y,le,hY⟩ := avoid_map f X hc
  obtain ⟨v⟩ := ne
  by_cases fast : Fast H v k (Fintype.card V)
  case neg => exact Or.inl ⟨v,fast⟩
  obtain ⟨w,hw⟩ := high_root hk hn fast
  refine Or.inl ⟨w,slow_root hk hn (restrict_cover e h) Y hY ?_ w (.inr hw)⟩
  apply le_trans _ lim
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ le)) le_rfl

theorem robust_pairs (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (X : Finset V) (hc : SparsePairs (avoid G X) μ r)
    (lim : 54*(2*k+1)*(μ+2*r+1) + 900*#X ≤ Fintype.card V) : Sharp G k := by
  have h : Bicliques G G 0 :=
    ⟨fun _ => ∅,fun _ => ∅,fun i => Fin.elim0 i,fun _ _ e ne => (ne e).elim⟩
  apply biclique_bound hk hg h X hc
  unfold fits
  dsimp
  let u := (k-1)/2
  have wide : 12*(216*(2*k+1)) ≤ 900*(12*u+11) := by unfold u; omega
  unfold u at wide
  linarith only [Nat.mul_le_mul_right #X wide,Nat.mul_le_mul_right (12*((k-1)/2)+11) lim,
    Nat.zero_le (54*(2*k+1)*(μ+2*r+1))]

theorem robust_codegree (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (X : Finset V) (hc : CodegreeBound (avoid G X) μ)
    (lim : 54*(2*k+1)*(μ+1) + 900*#X ≤ Fintype.card V) : Sharp G k := by
  apply robust_pairs hk hg X (no_partners hc)
  simpa using lim

theorem unit_pairs {ε : ℝ} (hp : 0 < ε) (hx : 108 ≤ ε * Fintype.card V)
    (hg : LowerBound.OddLong G (ε * Fintype.card V))
    (X : Finset V) (hc : SparsePairs (avoid G X) μ r)
    (lim : 55*ε*Fintype.card V*(μ+2*r+1) + 900*#X ≤ Fintype.card V) :
    Covered G true (1/ε^2) := by
  let n := Fintype.card V
  let t := ⌈(ε*n-1)/2⌉₊
  let g := 2*t+1
  have ge : ε*n ≤ g := by
    unfold g
    push_cast
    linarith [show (ε*n-1)/2 ≤ t from Nat.le_ceil _]
  have h0 : 108 ≤ ε*n := hx
  have ht : 108 ≤ 2*t+1 := by exact_mod_cast h0.trans ge
  have le : 54*(g:ℝ) ≤ 55*ε*n := by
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
  have small : 54*(g:ℝ)*(μ+2*r+1) + 900*#X ≤ n :=
    (add_le_add (mul_le_mul_of_nonneg_right le (by positivity)) le_rfl).trans lim
  have result := robust_pairs (by omega) odd X hc (by exact_mod_cast small)
  apply Covered.weaken result
  change ((n:ℝ)/g)^2 ≤ _
  rw [← one_pow 2,← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_iff₀ (by unfold g; positivity) hp).mpr (by linarith)) _

omit [Fintype V] in
def CompleteTwo (G : SimpleGraph V) (t : ℕ) (S : Finset V) :=
  ∃ (x y : V) (T : Finset V), x ≠ y ∧ x ∉ T ∧ y ∉ T ∧ #T = t ∧
    (∀ z ∈ T, G.Adj x z ∧ G.Adj y z) ∧ S = insert x (insert y T)

omit [Fintype V] in
def TwoPacking (G : SimpleGraph V) (t : ℕ) : ℕ → Finset V → Prop
  | 0, _ => True
  | a+1, U => ∃ S ⊆ U, CompleteTwo G t S ∧ TwoPacking G t a (U \ S)

lemma extract_two {X : Finset V} (h : ¬CodegreeBound (avoid G X) μ) :
    ∃ S ⊆ univ \ X, CompleteTwo G (μ+1) S ∧ #S = μ+3 := by
  unfold CodegreeBound at h
  push Not at h
  obtain ⟨x,y,ne,big⟩ := h
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (show μ+1 ≤ _ from big)
  have link (z : V) (hz : z ∈ T) : (avoid G X).Adj x z ∧ (avoid G X).Adj y z := by
    simpa only [mem_inter,mem_neighborFinset] using sub hz
  have hx : x ∉ T := fun hx => (link x hx).1.ne rfl
  have hy : y ∉ T := fun hy => (link y hy).2.ne rfl
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #T by omega)
  refine ⟨insert x (insert y T),?_,⟨x,y,T,ne,hx,hy,card,fun z hz =>
    ⟨(link z hz).1.1,(link z hz).2.1⟩,rfl⟩,?_⟩
  · intro z hz
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|hz
    · exact (link a ha).1.2.1
    · exact (link a ha).2.2.1
    · exact (link z hz).1.2.2
  rw [card_insert_of_notMem (by simp [ne,hx]),card_insert_of_notMem hy,card]

lemma greedy_two {a : ℕ} (X : Finset V)
    (hit : ∀ Y : Finset V, #Y ≤ #X + a*(μ+3) → ¬CodegreeBound (avoid G Y) μ) :
    TwoPacking G (μ+1) (a+1) (univ \ X) := by
  induction a generalizing X with
  | zero =>
    obtain ⟨S,sub,copy,_⟩ := extract_two (hit X (by simp))
    exact ⟨S,sub,copy,True.intro⟩
  | succ a ih =>
    obtain ⟨S,sub,copy,card⟩ := extract_two (hit X (by omega))
    refine ⟨S,sub,copy,?_⟩
    rw [sdiff_sdiff_left]
    apply ih
    intro Y hy
    apply hit
    rw [Nat.succ_mul]
    have := card_union_le X S
    omega

theorem disjoint_two (hk : 41 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    {v : V} (hb : Fast G v k n) (h : Bicliques G J p) {a : ℕ}
    (start : 209 ≤ 2*k+1 ∨ n < 4*(2*k+1)*G.degree v)
    (lim : fits k n μ 0 (a*(μ+3)) p) : TwoPacking J (μ+1) (a+1) univ := by
  rw [← sdiff_empty (s:=univ)]
  apply greedy_two
  intro X hx hc
  rw [card_empty,zero_add] at hx
  apply slow_root hk hn h X (no_partners hc) _ v start hb
  apply le_trans _ lim
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hx)) le_rfl

theorem cycle_packing (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    {a : ℕ} (small : 108*(2*k+1) + 3600*a ≤ Fintype.card V)
    (few : ¬TwoPacking G 2 (a+1) univ) : Sharp G k := by
  by_contra bad
  apply few
  rw [← sdiff_empty (s:=univ)]
  apply greedy_two (μ:=1)
  intro X hx hc
  exact bad (robust_codegree hk hg X hc (by simp at hx; omega))

theorem covered_cycles (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hn : 216*(2*k+1) ≤ Fintype.card V) (h : Bicliques G J p)
    (few : 8*p ≤ (k-1)/2) (hc : CodegreeBound J 1) : Sharp G k := by
  have eq : avoid J ∅ = J := by ext; simp [avoid]
  apply biclique_bound hk hg h ∅ (μ:=1) (r:=0)
  · rw [eq]
    exact no_partners hc
  unfold fits
  rw [card_empty]
  dsimp only
  linarith only [Nat.mul_le_mul_right ((k-1)/2) hn,Nat.mul_le_mul_left (Fintype.card V) few,
    Nat.zero_le (Fintype.card V)]

theorem wide_packing (hk : 209 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    (hs : 4000*(2*k+1) ≤ n) {v : V} (hb : Fast G v k n)
    (h : Bicliques G J p) (few : 8*p ≤ (k-1)/2) :
    TwoPacking J (n/(216*(2*k+1))) ((2*k+1)/18+1) univ := by
  let g := 2*k+1
  let u := (k-1)/2
  let t := n/(216*g)
  let a := g/18
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by unfold g; omega)).mpr (by unfold g; omega)
  have scale : t*(216*g) ≤ n := (Nat.le_div_iff_mul_le (by unfold g; omega)).mp (le_refl t)
  have wide : 8*(216*g*(t+2)) ≤ 9*n := by
    unfold g at *
    linarith only [scale,hs]
  have span : 18*a ≤ 4*u+5 := by unfold a g u; omega
  have eq : t = t-1+1 := by omega
  change TwoPacking J t (a+1) univ
  rw [eq]
  apply disjoint_two (by omega) hn hb h (.inl hk)
  unfold fits
  dsimp only
  change 12*(54*g*(t-1+2*0+1)*u + 216*g*(a*(t-1+3)) + 4*n*p) ≤ n*(12*u+11)
  rw [show t-1+2*0+1 = t by omega,show t-1+3 = t+2 by omega]
  change 8*p ≤ u at few
  linarith only [Nat.mul_le_mul_right u scale,Nat.mul_le_mul_right a wide,
    Nat.mul_le_mul_left n span,Nat.mul_le_mul_left n few,Nat.zero_le n]

end MasterThesis.Layers.Bridge
