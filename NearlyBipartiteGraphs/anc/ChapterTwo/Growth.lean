module
public import ChapterTwo.TwoBalls
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers
open SimpleGraph Finset Real
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

def theta (G : SimpleGraph V) (v : V) (i : ℕ) :=
  arccos ((Fintype.card V - size G v i) / Fintype.card V)

def dropSq (G : SimpleGraph V) (v : V) (i : ℕ) : ℝ :=
  (Fintype.card V:ℝ)^2 - (Fintype.card V - size G v (i+1))^2

def Saving (G : SimpleGraph V) (m : ℕ) :=
  ∃ S : Set V, S.Nonempty ∧ (G.induce S).IsBipartite ∧
    Cut G S (((Fintype.card V:ℝ)^2 - (Fintype.card ↥(Sᶜ : Set V):ℝ)^2) * (0.0315/m)^2)

variable {m : ℕ}

lemma size_le (G : SimpleGraph V) (v : V) (i : ℕ) : size G v i ≤ Fintype.card V :=
  Nat.cast_le.mpr (card_le_univ _)

lemma size_nonneg (G : SimpleGraph V) (v : V) (i : ℕ) : 0 ≤ size G v i :=
  Nat.cast_nonneg _

lemma theta_mono (G : SimpleGraph V) (v : V) : Monotone (theta G v) := fun _ _ h =>
  arccos_le_arccos (div_le_div_of_nonneg_right
    (sub_le_sub_left (size_mono v h) _) (Nat.cast_nonneg _))

lemma theta_le (G : SimpleGraph V) (v : V) (i : ℕ) : theta G v i ≤ π/2 :=
  arccos_le_pi_div_two.mpr (div_nonneg (sub_nonneg.mpr (size_le _ _ _)) (Nat.cast_nonneg _))

lemma cos_theta (G : SimpleGraph V) (v : V) (i : ℕ) :
    Fintype.card V * cos (theta G v i) = Fintype.card V - size G v i := by
  have : Nonempty V := ⟨v⟩
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold theta
  rw [cos_arccos ((le_div_iff₀ hp).mpr (by linarith [size_le G v i]))
      ((div_le_iff₀ hp).mpr (by linarith [size_nonneg G v i]))]
  field_simp

lemma drop_eq (G : SimpleGraph V) (v : V) (i : ℕ) :
    dropSq G v i = (Fintype.card V:ℝ)^2 * sin (theta G v (i+1))^2 := by
  unfold dropSq
  rw [← cos_theta,mul_pow]
  linear_combination -((Fintype.card V:ℝ)^2) * sin_sq_add_cos_sq (theta G v (i+1))

lemma product_bound (G : SimpleGraph V) (v : V) (i : ℕ) {d : ℝ}
    (h : theta G v (i+2) - theta G v i ≤ d) :
    boundary G v i ≤ dropSq G v i * (d/2)^2 := by
  let u := (theta G v (i+2)+theta G v i)/2
  let r := (theta G v (i+2)-theta G v i)/2
  have hp : 0 ≤ r := div_nonneg (sub_nonneg.mpr (theta_mono G v (by omega))) (by norm_num)
  have hh := angular_product (Fintype.card V) (Fintype.card V-size G v (i+1)) u r
  rw [show u-r = theta G v i by unfold u r; ring,
    show u+r = theta G v (i+2) by unfold u r; ring,cos_theta,cos_theta,
    sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,size_step,size_step] at hh
  have hd : 0 ≤ dropSq G v i := by rw [drop_eq]; positivity
  exact hh.trans (mul_le_mul_of_nonneg_left (sin_sq_le_sq.trans
    (pow_le_pow_left₀ hp (div_le_div_of_nonneg_right h (by norm_num)) 2)) hd)

lemma save (hg : OddGirthAtLeast G (2*(40*m)+1)) (hm : 20 ≤ m)
    {v : V} {i : ℕ} {S : Set V} (hi : distanceBall G v i ⊆ S)
    (ho : S ⊆ distanceBall G v (40*m-1)) {r : ℝ} (hc : Cut G S r)
    (hr : r ≤ dropSq G v i * (0.0315/m)^2) : Saving G m := by
  obtain ⟨F,hF,h⟩ := hc
  refine ⟨S,⟨v,hi ⟨.rfl,by simp⟩⟩,Colorable.of_hom (G.induceHomOfLE ho).toHom
    (inside hg (by omega) v),F,hF.trans (hr.trans ?_),h⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold dropSq
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (by positivity)
  have hco : (Fintype.card ↥(Sᶜ : Set V) : ℝ) = Fintype.card V - (Fintype.card ↥S:ℝ) := by
    have hh : Fintype.card ↥(Sᶜ : Set V) = Fintype.card V - Fintype.card ↥S :=
      Fintype.card_subtype_compl (fun a => a ∈ S)
    rw [hh,Nat.cast_sub (Fintype.card_subtype_le _)]
  rw [hco,ball_card]
  exact sub_le_sub_left (Nat.cast_le.mpr (Fintype.card_le_of_injective
    (Set.inclusion hi) (Set.inclusion_injective hi))) _

lemma basic_gap (hg : OddGirthAtLeast G (2*(40*m)+1)) (hm : 20 ≤ m)
    (hb : ¬ Saving G m) (v : V) (i : ℕ) (hi : i < 40*m) :
    0.063/m ≤ theta G v (i+2) - theta G v i := by
  by_contra! h
  apply hb
  apply save hg hm (Set.Subset.rfl) _ (single G v i)
  · convert product_bound G v i h.le using 1
    ring
  · exact fun x hx => ⟨hx.1,hx.2.trans (by omega)⟩

lemma accumulate (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (d : ℝ)
    (h : ∀ r, a ≤ r → r < b → d ≤ f (2*r+2) - f (2*r)) :
    f (2*a) + ((b:ℝ)-a)*d ≤ f (2*b) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Nat.mul_succ,Nat.cast_succ]
    linarith [ih (fun r hr hr' => h r hr (by omega)),h b hab (by omega)]

lemma interval (hm : 20 ≤ m) (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (d : ℝ)
    (h : ∀ r, a*m ≤ r → r < b*m → d/m ≤ f (2*r+2) - f (2*r)) :
    f (2*a*m) + ((b:ℝ)-a)*d ≤ f (2*b*m) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs := accumulate f _ _ (Nat.mul_le_mul_right m hab) _ h
  push_cast at hs
  rw [← mul_assoc,← mul_assoc 2 b,show (b*(m:ℝ)-a*m)*(d/m) = (b-a:ℝ)*d by field_simp] at hs
  exact hs

lemma basic_interval (hg : OddGirthAtLeast G (2*(40*m)+1)) (hm : 20 ≤ m)
    (hb : ¬ Saving G m) (v : V) (a b : ℕ) (hab : a ≤ b) (hu : b ≤ 20) :
    theta G v (2*a*m) + ((b:ℝ)-a)*0.063 ≤ theta G v (2*b*m) := by
  refine interval hm _ _ _ hab _ fun r _ hr => basic_gap hg hm hb v _ ?_
  have := Nat.mul_le_mul_right m hu
  omega

/-- A uniform estimate on the interval starting at layer 2*j*m. -/
def sineFloor (j : ℕ) : ℝ := 0.063*j - (0.063*j)^3/6

lemma middle (hg : OddGirthAtLeast G (2*(40*m)+1)) (hm : 20 ≤ m)
    (hb : ¬ Saving G m) (v : V) (i j : ℕ) (hj : j ≤ 17) (hi : 2*j*m ≤ i)
    (hp : 0 < sineFloor j) :
    (sineFloor j)^2*(Fintype.card V:ℝ)^2 ≤ dropSq G v i := by
  have h := basic_interval hg hm hb v 0 j (by omega) (by omega)
  have h0 : 0 ≤ theta G v 0 := arccos_nonneg _
  have ht : 0.063*j ≤ theta G v (i+1) := by
    norm_num at h
    linarith [theta_mono G v (show 2*j*m ≤ i+1 by omega)]
  have hs : sineFloor j ≤ sin (theta G v (i+1)) := by
    refine le_trans ?_ (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (theta_le _ _ _) ht)
    exact sin_ge_sub_cube (by positivity : (0:ℝ) ≤ 0.063*j)
  rw [drop_eq,mul_comm ((sineFloor j)^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hs 2) (sq_nonneg _)

lemma improved_gap (hg : OddGirthAtLeast G (2*(40*m)+1)) (hm : 20 ≤ m)
    (hb : ¬ Saving G m) (v : V) {i j : ℕ} (hj : j ≤ 17) (hi : 2*j*m ≤ i) (hu : i < 34*m)
    {a d : ℝ} (hs : ∀ w, theta G w (6*m) ≤ a)
    (hp : 0 < sineFloor j) (hd : (0.085*a^2)^2 ≤ (sineFloor j)^2*(0.0315^2 - (d/4)^2)) :
    d/m ≤ theta G v (i+2) - theta G v i := by
  by_contra! bad
  have vol (w : V) : size G w (6*m) ≤ Fintype.card V * a^2 / 2 := by
    have ht : 1-a^2/2 ≤ cos (theta G w (6*m)) := by
      linarith [one_sub_sq_div_two_le_cos (x:=theta G w (6*m)),
        pow_le_pow_left₀ (show 0 ≤ theta G w (6*m) from arccos_nonneg _) (hs w) 2]
    linarith [cos_theta G w (6*m),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  obtain ⟨S,h1,h2,hc⟩ := two_balls hm v hu vol
  apply hb
  apply save hg hm h1 h2 hc
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he := product_bound G v i bad.le
  have hx : 0 ≤ 0.0315^2 - (d/4)^2 := by
    apply nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hd) (pow_pos hp 2)
  have hl := mul_le_mul_of_nonneg_right (middle hg hm hb v i j hj hi hp) hx
  have ha := mul_le_mul_of_nonneg_right hd (sq_nonneg (Fintype.card V:ℝ))
  field_simp at he ⊢
  linarith only [he,ha,hl]

theorem saving_exists (hg : OddGirthAtLeast G (2*(40*m)+1)) (hm : 20 ≤ m)
    [Nonempty V] : Saving G m := by
  by_contra hb
  have lo (v : V) : 0.189 ≤ theta G v (6*m) := by
    have h := basic_interval hg hm hb v 0 3 (by decide) (by decide)
    norm_num at h
    linarith [show 0 ≤ theta G v 0 from arccos_nonneg _]
  have upper (v : V) : theta G v (40*m) ≤ 1.571 := by
    linarith [theta_le G v (40*m),pi_lt_d4]
  have init (v : V) : theta G v (6*m) ≤ 0.5 := by
    have h := basic_interval hg hm hb v 3 20 (by decide) (by decide)
    norm_num at h
    linarith [upper v]
  have improve (j : ℕ) {a d b : ℝ} (hs : ∀ w, theta G w (6*m) ≤ a)
      (hj : 3 ≤ j ∧ j ≤ 17) (hp : 0 < sineFloor j)
      (hd : (0.085*a^2)^2 ≤ (sineFloor j)^2*(0.0315^2 - (d/4)^2))
      (ht : 1.571 - 0.063*j - (17-j:ℝ)*d ≤ b)
      (v : V) : theta G v (6*m) ≤ b := by
    have h1 := basic_interval hg hm hb v 3 j hj.1 (by omega)
    have h2 := interval hm (theta G v) j 17 hj.2 d
      (fun r hr hu => improved_gap hg hm hb v hj.2
        (by rw [mul_assoc]; omega) (by omega) hs hp hd)
    have h3 := basic_interval hg hm hb v 17 20 (by decide) (by decide)
    norm_num at h1 h2 h3
    linarith [upper v]
  have h1 := improve 16 (d:=0.0746) (b:=0.4884) init (by decide)
    (by norm_num [sineFloor]) (by norm_num [sineFloor]) (by norm_num)
  have h2 := improve 15 (d:=0.0754) (b:=0.4752) h1 (by decide)
    (by norm_num [sineFloor]) (by norm_num [sineFloor]) (by norm_num)
  have h3 := improve 14 (d:=0.0766) (b:=0.4592) h2 (by decide)
    (by norm_num [sineFloor]) (by norm_num [sineFloor]) (by norm_num)
  have h4 := improve 14 (d:=0.0845) (b:=0.4355) h3 (by decide)
    (by norm_num [sineFloor]) (by norm_num [sineFloor]) (by norm_num)
  have h5 := improve 13 (d:=0.0895) (b:=0.394) h4 (by decide)
    (by norm_num [sineFloor]) (by norm_num [sineFloor]) (by norm_num)
  have h6 := improve 11 (d:=0.0949) (b:=0.3086) h5 (by decide)
    (by norm_num [sineFloor]) (by norm_num [sineFloor]) (by norm_num)
  have h7 := improve 8 (d:=0.1065) (b:=0.1085) h6 (by decide)
    (by norm_num [sineFloor]) (by norm_num [sineFloor]) (by norm_num)
  obtain ⟨v⟩ := ‹Nonempty V›
  linarith [lo v,h7 v]

theorem two_ball_bound (hg : OddGirthAtLeast G (2*(40*m)+1)) (hm : 20 ≤ m) :
    Covered G true (((Fintype.card V:ℝ)^2 * (0.0315/m)^2)/2) := by
  apply quadratic_peel hg
  intro W inst h H hg
  exact Or.inr (saving_exists hg hm)

theorem large_girth {ε : ℝ} (hx : 1601 ≤ ε * Fintype.card V)
    (hc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → Odd w.length →
      ε * Fintype.card V ≤ (w.length : ℝ)) :
    Covered G true (3.1752 * ((Fintype.card V:ℝ)/(ε*Fintype.card V-81))^2) := by
  let m := ⌊(ε*Fintype.card V-1)/80⌋₊
  have hm : 20 ≤ m := Nat.le_floor (by push_cast; linarith)
  have h1 : (m:ℝ) ≤ (ε*Fintype.card V-1)/80 := Nat.floor_le (by linarith)
  have h2 : (ε*Fintype.card V-1)/80 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hg : OddGirthAtLeast G (2*(40*m)+1) := by
    intro v w hw ho
    have h : (2:ℝ)*(40*m)+1 ≤ w.length := by linarith [hc v w hw ho]
    exact_mod_cast h
  apply (two_ball_bound hg hm).weaken
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have lt : 0 < ε*Fintype.card V-81 := by linarith
  have h : (Fintype.card V:ℝ)/m ≤ 80*((Fintype.card V:ℝ)/(ε*Fintype.card V-81)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ mp lt]
    linarith [mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (show (0:ℝ) ≤ 0.0315^2/2 by norm_num) using 1 <;> ring

end MasterThesis.Layers
