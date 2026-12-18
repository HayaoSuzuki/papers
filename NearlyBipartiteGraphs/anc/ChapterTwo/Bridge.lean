module
public import ChapterTwo.Growth
public import ChapterTwo.LadderSharp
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

def drop (n b : ℝ) := b*(2*n-b)
def potential (n b : ℝ) := log (b/(2*n-b))

lemma potential_gap {x y n : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ n) :
    4*n*(y-x)/(drop n x + drop n y + (y-x)^2) ≤ potential n y - potential n x := by
  have hn := hx.trans_le (hxy.trans hy)
  have h1 : 0 < 2*n-x := by linarith
  have h2 : 0 < 2*n-y := by linarith
  have h3 : 0 < y := hx.trans_le hxy
  let z := 2*n*(y-x)/(x*(2*n-y))
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have eq : 1+z = (y/(2*n-y))/(x/(2*n-x)) := by
    unfold z
    field_simp
    ring
  have h := le_log_one_add_of_nonneg hz
  rw [eq,log_div (by positivity) (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  unfold z drop
  have hpos : 0 < x*(2*n-x) + y*(2*n-y) + (y-x)^2 := by positivity
  have h4 : 0 < 2*n*(y-x)/(x*(2*n-y))+2 := by change 0 < z+2; linarith
  rw [div_eq_div_iff hpos.ne' h4.ne']
  have hz' : 2*n*(y-x)/(x*(2*n-y))*(x*(2*n-y)) = 2*n*(y-x) := div_mul_cancel₀ _ (by positivity)
  linarith only [hz']

lemma light_growth {x y n g : ℝ} (hx : 0 < x) (hy : y ≤ n) (hxy : x < y)
    (hg : 0 < g) (hc : 6*(drop n x + drop n y) ≤ g*n*(y-x)) :
    24/(g+6) ≤ potential n y - potential n x := by
  have hn := hx.trans (hxy.trans_le hy)
  have h1 : 0 < 2*n-x := by linarith
  have h2 : 0 < 2*n-y := by linarith
  have h3 := hx.trans hxy
  refine le_trans ?_ (potential_gap hx hxy.le hy)
  rw [div_le_div_iff₀ (by positivity) (by unfold drop; positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_right (show y-x ≤ n by linarith)
    (sub_nonneg.mpr hxy.le)]

lemma seed_step {x y z c r : ℝ} (hx : c*r^2 ≤ x) (hc : 0 < c)
    (ha : x < y) (hp : c*y ≤ (y-x)*(z-y)) :
    c*(r+1)^2 ≤ z := by
  have h1 : c^2*r^2 ≤ c*y-c*(y-x) := by nlinarith [mul_le_mul_of_nonneg_left hx hc.le]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linarith only [h1,hp,sq_nonneg (y-x-c*r), mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha.le)]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}

def crossing (G : SimpleGraph V) (v : V) (i : ℕ) :=
  (layer G v i ×ˢ layer G v (i+1)).filter fun p => G.Adj p.1 p.2

def volume (G : SimpleGraph V) (v : V) (i : ℕ) : ℝ :=
  ∑ w ∈ layer G v i, (G.degree w : ℝ)

lemma incident (G : SimpleGraph V) (v : V) (i : ℕ) :
    (#(crossing G v i):ℝ) + #(crossing G v (i+1)) ≤ volume G v (i+1) := by
  let A := (crossing G v i).image Prod.swap
  let B := crossing G v (i+1)
  let F (x : V) := (G.neighborFinset x).image fun y => (x,y)
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h h'
    obtain ⟨⟨u,w⟩,hu,he⟩ := mem_image.mp h
    have ht : G.dist v u = i := (mem_filter.mp (mem_product.mp (mem_filter.mp hu).1).1).2.2
    have hs : G.dist v y = i+1+1 := (mem_filter.mp (mem_product.mp (mem_filter.mp h').1).2).2.2
    have : u = y := congrArg Prod.snd he
    rw [this] at ht
    omega
  have sub : A ∪ B ⊆ (layer G v (i+1)).biUnion F := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_filter.mp hh
      exact mem_biUnion.mpr ⟨y,(mem_product.mp ha).2,
        mem_image.mpr ⟨x,(mem_neighborFinset _ _ _).mpr hb.symm,rfl⟩⟩
    · obtain ⟨ha,hb⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨p.1,(mem_product.mp ha).1,
        mem_image.mpr ⟨p.2,(mem_neighborFinset _ _ _).mpr hb,rfl⟩⟩
  have le : #(A ∪ B) ≤ ∑ x ∈ layer G v (i+1), G.degree x := by
    apply (card_le_card sub).trans
    refine card_biUnion_le.trans (sum_le_sum fun x _ => ?_)
    exact card_image_le.trans (card_neighborFinset_eq_degree G x).le
  rw [card_union_of_disjoint dis,show #A = #(crossing G v i) from
      card_image_of_injective _ Prod.swap_injective] at le
  unfold volume
  exact_mod_cast le

def HardBalls (G : SimpleGraph V) (v : V) (k : ℕ) : Prop :=
  ∀ i < k, 2*drop (Fintype.card V) (size G v (i+1)) <
    ((2*k+1:ℕ):ℝ)^2 * #(crossing G v i)

def Fast (G : SimpleGraph V) (v : V) (k n : ℕ) :=
  ∀ i < k, 2*(n:ℝ)*size G v (i+1) < ((2*k+1:ℕ):ℝ)^2 * #(crossing G v i)

lemma fast {v : V} (hb : HardBalls G v k) : Fast G v k (Fintype.card V) := by
  intro i hi
  have hp := hb i hi
  unfold drop at hp
  linarith only [hp,mul_nonneg (size_nonneg G v (i+1)) (sub_nonneg.mpr (size_le G v (i+1)))]

lemma step {v : V} {n : ℕ} (hb : Fast G v k n) (i : ℕ) (hi : i < k) :
    size G v i < size G v (i+1) ∧
    2*(n:ℝ)/((2*k+1:ℕ):ℝ)^2 * size G v (i+1) ≤
      (size G v (i+1)-size G v i)*(size G v (i+2)-size G v (i+1)) := by
  have hp := hb i hi
  have hh := size_nonneg G v (i+1)
  have he : #(crossing G v i) ≤ #(layer G v i)*#(layer G v (i+1)) :=
    (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
  have hc := mul_le_mul_of_nonneg_left (show (#(crossing G v i):ℝ) ≤
      (#(layer G v i):ℝ)*#(layer G v (i+1)) by exact_mod_cast he)
    (sq_nonneg ((2*k+1:ℕ):ℝ))
  rw [← size_step,← size_step] at hc
  have main : 2*(n:ℝ)/((2*k+1:ℕ):ℝ)^2 * size G v (i+1) <
      (size G v (i+1)-size G v i)*(size G v (i+2)-size G v (i+1)) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [hp,hc]
  refine ⟨?_,main.le⟩
  have hh' := size_mono (G:=G) v (show i ≤ i+1 by omega)
  exact lt_of_le_of_ne hh' fun h => by rw [h,sub_self,zero_mul] at main; exact (not_lt.mpr (by positivity)) main

lemma seed {v : V} {n : ℕ} (hn : 0 < n) (hb : Fast G v k n) (j : ℕ) (hj : 2*j ≤ k) :
    2*(n:ℝ)/((2*k+1:ℕ):ℝ)^2 * (j:ℝ)^2 ≤ size G v (2*j) := by
  induction j with
  | zero => simp [size_zero]
  | succ j ih =>
    rw [Nat.mul_succ,Nat.cast_succ j]
    obtain ⟨lt,h⟩ := step hb (2*j) (by omega)
    exact seed_step (ih (by omega)) (by positivity) lt h

def heavy (G : SimpleGraph V) (v : V) (k i : ℕ) :=
  (Fintype.card V : ℝ)*#(layer G v i) < 3*((2*k+1:ℕ):ℝ)*volume G v i

lemma light_step {v : V} (hb : HardBalls G v k) {i : ℕ} (hi : 0 < i) (hk : i < k)
    (hs : ¬heavy G v k i) :
    24/(((2*k+1:ℕ):ℝ)+6) ≤
      potential (Fintype.card V) (size G v (i+1)) - potential (Fintype.card V) (size G v i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have h := hb j (by omega)
  have h' := hb (j+1) hk
  have hv := mul_le_mul_of_nonneg_left (incident G v j) (sq_nonneg ((2*k+1:ℕ):ℝ))
  have hx := lt_of_le_of_lt (size_nonneg _ _ _) (step (fast hb) j (by omega)).1
  refine light_growth hx (size_le _ _ _) (step (fast hb) (j+1) hk).1 (by positivity) ?_
  unfold heavy at hs
  rw [← size_step] at hs
  have hu := mul_le_mul_of_nonneg_left (le_of_not_gt hs) (Nat.cast_nonneg (α:=ℝ) (2*k+1))
  linarith only [h,h',hv,hu]

lemma potential_mono {n x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ n) :
    potential n x ≤ potential n y := by
  have ha : 0 < 2*n-x := by linarith
  have hb : 0 < 2*n-y := by linarith
  apply log_le_log (by positivity)
  exact div_le_div₀ (by linarith) hxy hb (by linarith)

lemma log_bound {n x y : ℝ} (hn : 0 < n) (hx : n/200 ≤ x) (hy : y ≤ n) (hxy : x ≤ y) :
    potential n y - potential n x < 6 := by
  have lo := potential_mono (by positivity) hx (hxy.trans hy)
  have hi := potential_mono (show 0 < y by linarith) hy le_rfl
  have h : log 399 < 6 := by
    rw [log_lt_iff_lt_exp (by norm_num),show (6:ℝ) = (6:ℕ)*1 by norm_num,exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6)
  have h1 : potential n (n/200) = -log 399 := by
    unfold potential
    rw [show n/200/(2*n-n/200) = (399:ℝ)⁻¹ by field_simp; ring,log_inv]
  have h2 : potential n n = 0 := by simp [potential,show 2*n-n = n by ring,hn.ne']
  linarith

def band (k : ℕ) := Ico (2*((2*k+1+19)/20)) k

def peaks (G : SimpleGraph V) (v : V) (k : ℕ) :=
  (band k).filter fun i => heavy G v k i

lemma many_peaks {v : V} (hk : 41 ≤ 2*k+1) (hb : HardBalls G v k) :
    3*(2*k+1) < 20*#(peaks G v k) + 80 := by
  let j := (2*k+1+19)/20
  have hj : 2*j ≤ k := by unfold j; omega
  have : Nonempty V := ⟨v⟩
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let g : ℝ := ↑(2*k+1:ℕ)
  have hg : 0 < g := by unfold g; positivity
  have low : (Fintype.card V:ℝ)/200 ≤ size G v (2*j) := by
    apply le_trans _ (seed Fintype.card_pos (fast hb) j hj)
    have h : g ≤ 20*(j:ℝ) := by
      unfold g
      exact_mod_cast (show 2*k+1 ≤ 20*j by unfold j; omega)
    change _ ≤ 2*(Fintype.card V:ℝ)/g^2 * _
    field_simp
    nlinarith [pow_le_pow_left₀ hg.le h 2]
  let f (i : ℕ) := potential (Fintype.card V) (size G v i)
  let L := (band k).filter fun i => ¬heavy G v k i
  have total : (#L:ℝ)*(24/(g+6)) ≤ f k - f (2*j) := by
    rw [← sum_Ico_sub f hj,← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ i ∈ L, (f (i+1)-f i))
    · apply sum_le_sum
      intro i hi
      obtain ⟨hi,hl⟩ := mem_filter.mp hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      exact light_step hb (by omega) h2 hl
    · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i hi _
      apply sub_nonneg.mpr
      have le := size_mono (G:=G) v (mem_Ico.mp hi).1
      exact potential_mono (by linarith) (size_mono v (by omega)) (size_le _ _ _)
  have lt : (#L:ℝ)*(24/(g+6)) < 6 :=
    total.trans_lt (log_bound hn low (size_le _ _ _) (size_mono v hj))
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at lt
  have hl : 4*#L < 2*k+1+6 := by
    have h : 4*(#L:ℝ) < g+6 := by linarith
    unfold g at h
    exact_mod_cast h
  have eq : #(peaks G v k) + #L = k-2*j := by
    rw [show k-2*j = #(band k) by simp [band,j]]
    exact card_filter_add_card_filter_not _
  unfold j at eq
  omega

end MasterThesis.Layers.Bridge
