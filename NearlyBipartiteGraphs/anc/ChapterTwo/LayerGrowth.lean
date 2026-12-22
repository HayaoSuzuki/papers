module
public import ChapterTwo.FourCycles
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
  {k n μ r : ℕ}

/-- Partners of x in B with more than μ common neighbours in the ambient graph. -/
def partners (G : SimpleGraph V) (μ : ℕ) (B : Finset V) (x : V) :=
  (B.erase x).filter fun y => μ < common G x y

def SparsePairs (G : SimpleGraph V) (μ r : ℕ) :=
  ∀ B : Finset V, B.Nonempty → ∃ x ∈ B, #(partners G μ B x) ≤ r

lemma common_map (e : H ↪g G) (x y : W) : common H x y ≤ common G (e x) (e y) := by
  have sub : (H.neighborFinset x ∩ H.neighborFinset y).image e ⊆
      G.neighborFinset (e x) ∩ G.neighborFinset (e y) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    simpa only [mem_inter,mem_neighborFinset,e.map_adj_iff] using hw
  unfold common
  simpa only [card_image_of_injective _ e.injective] using card_le_card sub

lemma pairs_map (e : H ↪g G) (hc : SparsePairs G μ r) : SparsePairs H μ r := by
  intro B hb
  obtain ⟨z,hz,le⟩ := hc _ (hb.image e)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  refine ⟨x,hx,le_trans ?_ le⟩
  have sub : (partners H μ B x).image e ⊆ partners G μ (B.image e) (e x) := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨hw,gt⟩ := mem_filter.mp hw
    obtain ⟨ne,mem⟩ := mem_erase.mp hw
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨e.injective.ne ne,mem_image_of_mem _ mem⟩,
      gt.trans_le (common_map e x w)⟩
  simpa only [card_image_of_injective _ e.injective] using card_le_card sub

lemma no_partners (hc : CodegreeBound G μ) : SparsePairs G μ 0 := by
  intro B hb
  obtain ⟨x,hx⟩ := hb
  refine ⟨x,hx,?_⟩
  have he : partners G μ B x = ∅ := eq_empty_of_forall_notMem (by
    intro y hy
    obtain ⟨hy,gt⟩ := mem_filter.mp hy
    exact gt.not_ge (hc x y (mem_erase.mp hy).1.symm))
  simp [he]

omit [Fintype V] in
lemma rows (G : SimpleGraph V) (A B : Finset V) :
    #((A ×ˢ B).filter fun p => G.Adj p.1 p.2) = ∑ x ∈ A, #(row G B x) := by
  simp only [row,card_eq_sum_ones,sum_filter,sum_product]

omit [Fintype V] in
lemma swap_rows (G : SimpleGraph V) (A B : Finset V) :
    ∑ x ∈ A, #(row G B x) = ∑ y ∈ B, #(row G A y) := by
  simp only [row,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [adj_comm (u:=x) (v:=y)]

omit [Fintype V] in
lemma walks_two (G : SimpleGraph V) (A B : Finset V) :
    ∑ x ∈ A, #(row G B x)^2 = ∑ y ∈ B, ∑ z ∈ B, #(row G A y ∩ row G A z) := by
  have eq (x : V) : #(row G B x)^2 =
      ∑ y ∈ B, ∑ z ∈ B, if G.Adj y x ∧ G.Adj z x then 1 else 0 := by
    simp only [sq,row,card_eq_sum_ones,sum_filter,sum_mul,mul_sum]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    by_cases h : G.Adj x y <;> by_cases h' : G.Adj x z <;>
      simp [h,h',adj_comm (u:=y) (v:=x),adj_comm (u:=z) (v:=x)]
  rw [sum_congr rfl (fun x _ => eq x),sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have e : row G A y ∩ row G A z = A.filter fun x => G.Adj y x ∧ G.Adj z x := by
    ext
    simp [row,and_assoc,and_left_comm]
  rw [e,card_eq_sum_ones,sum_filter]

lemma vertex_pairs (A B : Finset V) (x : V) (h : #(partners G μ B x) ≤ r) :
    ∑ y ∈ B.erase x, #(row G A x ∩ row G A y) ≤ r * #(row G A x) + μ * #(B.erase x) := by
  have aux (y : V) (_ : y ∈ B.erase x) :
      #(row G A x ∩ row G A y) ≤ (if μ < common G x y then #(row G A x) else 0) + μ := by
    split
    · exact (card_le_card inter_subset_left).trans (Nat.le_add_right _ _)
    next he =>
      rw [zero_add]
      apply le_trans _ (le_of_not_gt he)
      apply card_le_card
      intro z hz
      obtain ⟨a,b⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (mem_filter.mp a).2,
        (mem_neighborFinset _ _ _).mpr (mem_filter.mp b).2⟩
  apply (sum_le_sum aux).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm _ μ]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) le_rfl

lemma pair_sum (hc : SparsePairs G μ r) (A B : Finset V) :
    ∑ x ∈ B, ∑ y ∈ B, #(row G A x ∩ row G A y) ≤
      #B*((2*r+1)*#A + μ*#B) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hb
    · simp
    obtain ⟨x,hx,h⟩ := hc B hb
    have low := ih _ (erase_ssubset hx)
    have small := vertex_pairs A B x h
    let T := B.erase x
    have eq : B = insert x T := (insert_erase hx).symm
    have ht : x ∉ T := notMem_erase _ _
    rw [eq,card_insert_of_notMem ht,sum_insert ht]
    simp_rw [sum_insert ht,inter_self,sum_add_distrib]
    have swap : ∑ y ∈ T, #(row G A y ∩ row G A x) =
        ∑ y ∈ T, #(row G A x ∩ row G A y) := sum_congr rfl fun _ _ => by rw [inter_comm]
    rw [swap]
    have hle : #(row G A x) ≤ #A := card_le_card (filter_subset _ _)
    unfold T
    linarith only [low,small,hle,Nat.mul_le_mul_left r hle,Nat.zero_le μ]

lemma rectangle_square (hc : SparsePairs G μ r) (A B : Finset V) :
    (∑ x ∈ A, #(row G B x))^2 ≤ #A * (#B * ((2*r+1)*#A + μ * #B)) := by
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) (fun x => #(row G B x))
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  rw [walks_two] at cs
  exact cs.trans (Nat.mul_le_mul_left _ (pair_sum hc A B))

omit [Fintype V] in
def avoid (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ X ∧ y ∉ X
  symm := by constructor; rintro _ _ ⟨h,hx,hy⟩; exact ⟨h.symm,hy,hx⟩
  loopless := by exact ⟨fun x h => h.1.ne rfl⟩

lemma avoid_map (e : H ↪g G) (X : Finset V) (hc : SparsePairs (avoid G X) μ r) :
    ∃ Y : Finset W, #Y ≤ #X ∧ SparsePairs (avoid H Y) μ r := by
  let Y := univ.filter fun y => e y ∈ X
  have sub : Y.image e ⊆ X := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have le : #Y ≤ #X := by simpa [card_image_of_injective _ e.injective] using card_le_card sub
  refine ⟨Y,le,pairs_map (G:=avoid G X) ?_ hc⟩
  exact ⟨e.toEmbedding,by intro x y; simp [avoid,Y,e.map_adj_iff]⟩

/-- Restoring z rows costs at most z times the number of columns in e²/(xy). -/
lemma restore_rows {x y z e f U : ℕ} (bound : f^2 ≤ x*y*U) (inc : e ≤ f+z*y) :
    e^2 ≤ (x+z)*y*(U+z*y) := by
  apply (Nat.pow_le_pow_left inc 2).trans
  rcases Nat.eq_zero_or_pos x with h|h
  · subst x
    simp at bound
    rw [bound]
    linarith only [Nat.zero_le (z*y*U)]
  have sq : 2*f*(x*y) ≤ f^2+(x*y)^2 := by
    zify
    nlinarith [sq_nonneg ((f:ℤ)-x*y)]
  apply Nat.le_of_mul_le_mul_left _ h
  linarith only [Nat.mul_le_mul_left z sq,Nat.mul_le_mul_left (x+z) bound]

omit [Fintype V] in
lemma restore_one (G : SimpleGraph V) (A B X : Finset V) {U : ℕ}
    (bound : (∑ x ∈ A \ X, #(row G B x))^2 ≤ #(A \ X)*#B*U) :
    (∑ x ∈ A, #(row G B x))^2 ≤ #A*#B*(U+#(A ∩ X)*#B) := by
  have inc : (∑ x ∈ A, #(row G B x)) ≤ (∑ x ∈ A \ X, #(row G B x)) + #(A ∩ X)*#B := by
    have split : A \ (A ∩ X) = A \ X := by ext; simp
    rw [← sum_sdiff (show A ∩ X ⊆ A from inter_subset_left),split]
    apply Nat.add_le_add_left
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s:=A ∩ X) (fun x _ => show #(row G B x) ≤ #B from card_le_card (filter_subset _ _))
  simpa only [card_sdiff_add_card_inter] using restore_rows bound inc

omit [Fintype V] in
lemma restore_both (G : SimpleGraph V) (A B X : Finset V) {U : ℕ}
    (bound : (∑ x ∈ A \ X, #(row G (B \ X) x))^2 ≤ #(A \ X)*#(B \ X)*U) :
    (∑ x ∈ A, #(row G B x))^2 ≤ #A*#B*(U+#(B ∩ X)*#(A \ X)+#(A ∩ X)*#B) := by
  apply restore_one G A B X
  rw [swap_rows,mul_comm #(A \ X) #B]
  apply restore_one G B (A \ X) X
  rwa [swap_rows,mul_comm #(B \ X) #(A \ X)]

lemma robust_square (X : Finset V) (hc : SparsePairs (avoid G X) μ r)
    (A B Z : Finset V) (sub : ∀ x ∈ X, x ∈ A ∨ x ∈ B → x ∈ Z) :
    2*#((A ×ˢ B).filter fun p => G.Adj p.1 p.2)^2 ≤
      (μ+2*r+1+2*#Z)*#A*#B*(#A+#B) := by
  let a := A \ X
  let b := B \ X
  have ha := rectangle_square hc a b
  have hb := rectangle_square hc b a
  rw [← swap_rows _ a b] at hb
  have eq : (∑ x ∈ a, #(row (avoid G X) b x)) = ∑ x ∈ a, #(row G b x) := by
    apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    rw [row,row,mem_filter,mem_filter]
    simp only [avoid,a,b,mem_sdiff] at hx ⊢
    tauto
  rw [eq] at ha hb
  rw [mul_left_comm #b #a] at hb
  have aa : #a ≤ #A := card_le_card sdiff_subset
  have bb : #b ≤ #B := card_le_card sdiff_subset
  have za : #(A ∩ X) ≤ #Z := card_le_card fun x hx =>
    sub x (mem_inter.mp hx).2 (.inl (mem_inter.mp hx).1)
  have zb : #(B ∩ X) ≤ #Z := card_le_card fun x hx =>
    sub x (mem_inter.mp hx).2 (.inr (mem_inter.mp hx).1)
  have lift {U : ℕ} (h : (∑ x ∈ a, #(row G b x))^2 ≤ #a*(#b*U)) :
      (∑ x ∈ A, #(row G B x))^2 ≤ #A*#B*(U+#Z*(#A+#B)) := by
    rw [← mul_assoc] at h
    apply (restore_both G A B X h).trans
    apply Nat.mul_le_mul_left
    rw [mul_add,← add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul zb aa) _) (Nat.mul_le_mul_right _ za)
  rw [rows]
  linarith only [lift ha,lift hb,
    Nat.mul_le_mul_left (#A*#B*(μ+2*r+1)) (Nat.add_le_add aa bb)]

def mass (G : SimpleGraph V) (v : V) (X : Finset V) (i : ℕ) : ℝ :=
  #(X ∩ innerSet G v i)

lemma layer_square {J : SimpleGraph V} (X : Finset V) (hc : SparsePairs (avoid J X) μ r)
    (v : V) (i : ℕ) (good : ∀ p ∈ crossing G v i, J.Adj p.1 p.2) :
    2*(#(crossing G v i):ℝ)^2 ≤ (μ+2*r+1+2*(mass G v X (i+2)-mass G v X i):ℝ) *
      (size G v (i+1)-size G v i)*(size G v (i+2)-size G v (i+1))*
      (size G v (i+2)-size G v i) := by
  let Z := (X ∩ innerSet G v (i+2)) \ (X ∩ innerSet G v i)
  have sub : X ∩ innerSet G v i ⊆ X ∩ innerSet G v (i+2) := by
    intro x hx
    simp only [innerSet,mem_inter,mem_filter] at hx ⊢
    exact ⟨hx.1,hx.2.1,hx.2.2.1,by omega⟩
  have eq : (#Z:ℝ) = mass G v X (i+2)-mass G v X i := by
    rw [show #Z = _ from card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    rfl
  have h := robust_square X hc (layer G v i) (layer G v (i+1)) Z (by
    intro x hx hl
    simp only [Z,mem_sdiff,mem_inter,layer,innerSet,mem_filter,mem_univ,hx,true_and] at hl ⊢
    rcases hl with ⟨hr,hi⟩|⟨hr,hi⟩ <;> simp [hr,hi])
  rw [← eq, show size G v (i+2)-size G v i =
    (size G v (i+1)-size G v i)+(size G v (i+2)-size G v (i+1)) by ring,
    size_step, size_step]
  have sub : crossing G v i ⊆
      (layer G v i ×ˢ layer G v (i+1)).filter fun p => J.Adj p.1 p.2 :=
    fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,good p hp⟩
  have le := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (card_le_card sub) 2)).trans h
  exact_mod_cast le

lemma cubic_step {b z B e c M : ℝ} (hb : 0 < b) (hz : b ≤ z) (hB : z ≤ B)
    (hc : 0 < c) (hM : 0 < M) (cost : c*z < e)
    (sq : 2*e^2 ≤ M*(z-b)*(B-z)*(B-b)) :
    8*c^2*b*B < M*(B-b)^3 := by
  have p := hb.trans_le hz
  have q := hb.trans_le (hz.trans hB)
  have h : 4*b*B*(z-b)*(B-z) ≤ z^2*(B-b)^2 := by
    linarith only [sq_nonneg (z*(B+b)-2*b*B)]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg z)
  have h1 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ cost (by positivity) (by decide : 2 ≠ 0))
    (show 0 < 8*b*B by positivity)
  have h2 := mul_le_mul_of_nonneg_right sq (show 0 ≤ 4*b*B by positivity)
  have h3 := mul_le_mul_of_nonneg_right h (mul_nonneg hM.le (sub_nonneg.mpr (hz.trans hB)))
  linarith only [h1,h2,h3]

def profile (j : ℝ) := j^3+j

lemma profile_step {j q : ℝ} (hj : 1 ≤ j) (hq : 0 ≤ q) (hl : q ≤ 1) :
    (profile (j+q)-profile j)^3 ≤ 27*q^3*profile j*profile (j+q) := by
  have aux (t v : ℝ) (ht : 1 ≤ t) (hv : 1 ≤ v) (hb : v ≤ 2) :
      (3*t+v)^3 ≤ 27*t*(t^2+2*t+v) := by
    have hp : 0 ≤ t := by linarith
    have hm : 0 ≤ v := by linarith
    have le : v^2 ≤ 4 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg t),
      mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hp hm),
      mul_le_mul_of_nonneg_right ht hm,mul_le_mul_of_nonneg_right le hm,hm]
  have h := aux (j*(j+q)) (1+q^2) (by nlinarith) (by nlinarith) (by nlinarith)
  unfold profile
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ q^3 by positivity)]

lemma barrier {j q a b B : ℝ} (hj : 1 ≤ j) (hq : 0 ≤ q) (hl : q ≤ 1) (ha : 0 < a)
    (start : a*profile j ≤ b) (mono : b ≤ B)
    (step : 27*q^3*a*b*B < (B-b)^3) : a*profile (j+q) < B := by
  have jp : 0 < j := by linarith
  let u := profile j
  let w := profile (j+q)
  have hu : 0 < u := by unfold u profile; positivity
  have hw : 0 < w := by unfold w profile; positivity
  have hd : 0 ≤ w-u := by unfold u w profile; exact sub_nonneg.mpr (add_le_add (pow_le_pow_left₀ jp.le (by linarith) 3) (by linarith))
  change a*u ≤ b at start
  change a*w < B
  have hb := (mul_pos ha hu).trans_le start
  have hB := hb.trans_le mono
  by_contra! endpt
  have ds : B-b ≤ a*(w-u) := by linarith
  have ratio : w*(B-b) ≤ B*(w-u) := by
    linarith only [mul_le_mul_of_nonneg_right endpt hu.le,
      mul_le_mul_of_nonneg_right start hw.le]
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr mono) ds 2) (mul_nonneg hw.le (sub_nonneg.mpr mono))
  have h2 := mul_le_mul_of_nonneg_left ratio (sq_nonneg (a*(w-u)))
  have h3 := mul_le_mul_of_nonneg_left (show (w-u)^3 ≤ 27*q^3*u*w from profile_step hj hq hl)
    (show 0 ≤ a^2*B by positivity)
  have h4 := mul_le_mul_of_nonneg_right start (show 0 ≤ 27*q^3*a*B*w by positivity)
  linarith only [h1,h2,h3,h4,mul_lt_mul_of_pos_right step hw]

def factor (n g : ℝ) := 4096*n/(27*g^3)

lemma credit {n g m : ℝ} (hn : 0 < n) (hg : 0 < g) (hm : 0 < m) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ 2*n ≤ 2*n*q + 27*g*m ∧
      27*q^3*factor n g*m ≤ 8*(2*n/g^2)^2 := by
  by_cases high : 2*n ≤ 27*g*m
  · refine ⟨0,le_rfl,zero_le_one,by linarith,?_⟩
    simp only [zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul]
    positivity
  let q := 1-27*g*m/(2*n)
  have hq : 0 ≤ q := by
    unfold q
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  have eq : 2*n*q = 2*n-27*g*m := by unfold q; field_simp
  refine ⟨q,hq,sub_le_self _ (by positivity),by linarith,?_⟩
  have aux : 256*(1-q)*q^3 ≤ 27 := by
    linarith only [mul_nonneg (sq_nonneg (4*q-3)) (show 0 ≤ 16*q^2+8*q+3 by positivity)]
  have rate : 128*g*m*q^3 ≤ n := by
    linarith only [mul_le_mul_of_nonneg_left aux hn.le,congrArg (fun z => z*q^3) eq]
  unfold factor
  field_simp
  linarith only [rate]

lemma mass_mono (G : SimpleGraph V) (v : V) (X : Finset V) :
    Monotone (mass G v X) := by
  intro i j hij
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  simp only [innerSet,mem_inter,mem_filter] at hx ⊢
  exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.trans_le hij⟩

lemma take_step {J : SimpleGraph V} (hn : 0 < n) (X : Finset V) (hc : SparsePairs (avoid J X) μ r)
    {v : V} (hb : Fast G v k n) {i : ℕ} (hi : i < k) {t : ℝ} (ht : 1 ≤ t)
    (good : ∀ p ∈ crossing G v i, J.Adj p.1 p.2)
    (low : factor n ↑(2*k+1:ℕ) * profile t ≤ size G v i) :
    let g := ((2*k+1:ℕ):ℝ)
    ∃ q : ℝ, 0 ≤ q ∧
      2*(n:ℝ) ≤ 2*n*q + 27*g*(μ+2*r+1+2*(mass G v X (i+2)-mass G v X i)) ∧
      factor n g * profile (t+q) ≤ size G v (i+2) := by
  intro g
  let m : ℝ := μ+2*r+1+2*(mass G v X (i+2)-mass G v X i)
  have hm : 0 < m := by
    have hz := sub_nonneg.mpr (mass_mono G v X (show i ≤ i+2 by omega))
    unfold m
    positivity
  have hg : 0 < g := by unfold g; positivity
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨q,hq,hl,eq,rate⟩ := credit hp hg hm
  refine ⟨q,hq,eq,?_⟩
  have ha : 0 < factor n g := by unfold factor; positivity
  have h0 : 0 < size G v i := by
    have : 0 < t := by linarith
    exact lt_of_lt_of_le (show 0 < factor n g * profile t by unfold profile; positivity) low
  have cost : 2*(n:ℝ)/g^2 * size G v (i+1) < #(crossing G v i) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm (#(crossing G v i):ℝ)]
    exact hb i hi
  have hs := cubic_step h0 (size_mono v (by omega)) (size_mono v (by omega))
    (by positivity) hm cost (layer_square X hc v i good)
  apply le_of_lt
  apply barrier ht hq hl ha low (size_mono v (by omega))
  apply lt_of_mul_lt_mul_right _ hm.le
  have h1 := mul_le_mul_of_nonneg_right rate (mul_nonneg h0.le (size_nonneg G v (i+2)))
  linarith only [hs,h1]

end MasterThesis.Layers.Bridge
