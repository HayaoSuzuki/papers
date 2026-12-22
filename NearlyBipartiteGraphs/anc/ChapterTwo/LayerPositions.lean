module
public import ChapterTwo.LayerPartners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G J : SimpleGraph V} {v : V} {k n j s L i d w : ℕ}

/-- The starting radius is 2j. Each sparse boundary advances the cubic lower bound. -/
def Scale (g n j s L : ℕ) :=
  0 < L ∧ 0 < s ∧ g^2 ≤ j^2*s^3 ∧ 27*g^4*L ≤ 16*n*s^3

def Thin (G : SimpleGraph V) (v : V) (L i : ℕ) :=
  let x := #(layer G v i)
  let y := #(layer G v (i+1))
  #(crossing G v i)^2 ≤ L*x*y*(x+y)

lemma Scale.start (sc : Scale (2*k+1) n j s L) (hn : 0 < n)
    (hb : Fast G v k n) (hj : 2*j ≤ k) :
    (n:ℝ)/s^3 * profile 1 ≤ size G v (2*j) := by
  have hs := sc.2.1
  have bound : ((2*k+1:ℕ):ℝ)^2 ≤ (j:ℝ)^2*s^3 := by exact_mod_cast sc.2.2.1
  apply le_trans _ (seed hn hb j hj)
  unfold profile
  field_simp
  linarith only [bound]

lemma Scale.advance (sc : Scale (2*k+1) n j s L) (hn : 0 < n)
    (hb : Fast G v k n) (hi : i < k) (thin : Thin G v L i)
    {t : ℝ} (ht : 1 ≤ t) (low : (n:ℝ)/s^3*profile t ≤ size G v i) :
    (n:ℝ)/s^3 * profile (t+1) ≤ size G v (i+2) := by
  let g := ((2*k+1:ℕ):ℝ)
  obtain ⟨hl,hs,_,lim⟩ := sc
  have ha : 0 < (n:ℝ)/s^3 := by positivity
  have pos : 0 < size G v i := by
    have : 0 < t := by linarith
    exact lt_of_lt_of_le (show 0 < (n:ℝ)/s^3*profile t by unfold profile; positivity) low
  have cost : 2*(n:ℝ)/g^2 * size G v (i+1) < #(crossing G v i) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by unfold g; positivity),mul_comm (#(crossing G v i):ℝ)]
    exact hb i hi
  have sq : 2*(#(crossing G v i):ℝ)^2 ≤ (2*(L:ℝ))*
      (size G v (i+1)-size G v i)*(size G v (i+2)-size G v (i+1))*
      (size G v (i+2)-size G v i) := by
    rw [show size G v (i+2)-size G v i =
      (size G v (i+1)-size G v i)+(size G v (i+2)-size G v (i+1)) by ring,
      size_step,size_step]
    unfold Thin at thin
    dsimp only at thin
    exact_mod_cast (show 2*#(crossing G v i)^2 ≤
      2*L*#(layer G v i)*#(layer G v (i+1))*(#(layer G v i)+#(layer G v (i+1))) by
      linarith only [thin])
  have grow := cubic_step pos (size_mono v (by omega)) (size_mono v (by omega))
    (by unfold g; positivity) (by positivity) cost sq
  have lim' : 27*g^4*L ≤ 16*(n:ℝ)*s^3 := by unfold g; exact_mod_cast lim
  have rate : 27*(1:ℝ)^3*(n/s^3)*(2*L) ≤ 8*(2*n/g^2)^2 := by
    have gp : 0 < g := by unfold g; positivity
    field_simp
    linarith only [lim']
  apply le_of_lt
  apply barrier ht zero_le_one le_rfl ha low (size_mono v (by omega))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*(L:ℝ) by positivity)
  linarith only [grow,mul_le_mul_of_nonneg_right rate (mul_nonneg pos.le (size_nonneg G v (i+2)))]

/-- The indices need not have a prescribed parity or lie in one interval. -/
def Spaced (I : Finset ℕ) := ∀ i ∈ I, i+1 ∉ I

lemma Scale.growth (sc : Scale (2*k+1) n j s L) (hn : 0 < n)
    (hb : Fast G v k n) (hj : 2*j ≤ k) (I : Finset ℕ) (sep : Spaced I)
    (ok : ∀ i ∈ I, 2*j ≤ i ∧ i < k ∧ Thin G v L i)
    (endpt : ℕ) (stop : 2*j ≤ endpt) (all : ∀ i ∈ I, i+2 ≤ endpt) :
    (n:ℝ)/s^3 * profile (1+#I) ≤ size G v endpt := by
  induction I using Finset.strongInductionOn generalizing endpt with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|ne
    · simpa using (sc.start hn hb hj).trans (size_mono v stop)
    let i := I.max' ne
    have hi : i ∈ I := max'_mem I ne
    obtain ⟨start,lim,thin⟩ := ok i hi
    have low := ih _ (erase_ssubset hi)
      (fun a ha he => sep a (mem_erase.mp ha).2 (mem_erase.mp he).2)
      (fun a ha => ok a (mem_erase.mp ha).2) i start (by
        intro a ha
        obtain ⟨ne',mem⟩ := mem_erase.mp ha
        have upper : a ≤ i := le_max' I a mem
        have skip : a+1 ≠ i := fun eq => sep a mem (eq.symm ▸ hi)
        omega)
    have next := sc.advance hn hb lim thin (by simp) low
    rw [← card_erase_add_one hi,Nat.cast_add,Nat.cast_one,← add_assoc]
    exact next.trans (size_mono v (all i hi))

theorem Scale.few_thin (sc : Scale (2*k+1) n j s L) (hn : Fintype.card V ≤ n)
    (hb : Fast G v k n) (hj : 2*j ≤ k) (I : Finset ℕ) (sep : Spaced I)
    (ok : ∀ i ∈ I, 2*j ≤ i ∧ i < k ∧ Thin G v L i) : #I+1 < s := by
  have : Nonempty V := ⟨v⟩
  have hp : 0 < n := Fintype.card_pos.trans_le hn
  have hs := sc.2.1
  have low := sc.growth hp hb hj I sep ok (k+1) (by omega) (fun i hi => by
    have := ok i hi
    omega)
  have upper := low.trans ((size_le _ _ _).trans (Nat.cast_le.mpr hn))
  by_contra! bad
  have inc : (s:ℝ) ≤ 1+#I := by exact_mod_cast (show s ≤ 1+#I by omega)
  have lt : (s:ℝ)^3 < profile (1+(#I:ℝ)) :=
    (pow_le_pow_left₀ (by positivity) inc 3).trans_lt (lt_add_of_pos_right _ (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at upper
  exact upper.not_gt (mul_lt_mul_of_pos_left lt (by positivity : (0:ℝ) < n))

lemma stable_position {i : ℕ} (big : ¬Thin G v (4*d+w) i)
    (keep : ∀ p ∈ crossing G v i, J.Adj p.1 p.2) :
    StablePair J d w (layer G v i) (layer G v (i+1)) := by
  apply stable_of_square
  apply lt_of_lt_of_le (lt_of_not_ge big)
  apply Nat.pow_le_pow_left
  unfold edgesAcross
  rw [← rows]
  apply card_le_card
  exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,keep p hp⟩

theorem Scale.locate (sc : Scale (2*k+1) n j s (4*d+w)) (hn : Fintype.card V ≤ n)
    (hb : Fast G v k n) (hj : 2*j ≤ k) {I : Finset ℕ} (sep : Spaced I)
    (ok : ∀ i ∈ I, 2*j ≤ i ∧ i < k)
    (keep : ∀ i ∈ I, ∀ p ∈ crossing G v i, J.Adj p.1 p.2) :
    ∃ T ⊆ I, #I+2 ≤ #T+s ∧ ∀ i ∈ T, StablePair J d w (layer G v i) (layer G v (i+1)) := by
  let F := I.filter (Thin G v (4*d+w))
  have sub : F ⊆ I := filter_subset _ _
  have le := sc.few_thin hn hb hj F (fun i hi h => sep i (sub hi) (sub h)) (by
    intro i hi
    exact ⟨(ok i (sub hi)).1,(ok i (sub hi)).2,(mem_filter.mp hi).2⟩)
  refine ⟨I \ F,sdiff_subset,by rw [card_sdiff_of_subset sub]; omega,?_⟩
  intro i hi
  obtain ⟨mem,notin⟩ := mem_sdiff.mp hi
  exact stable_position (fun h => notin (mem_filter.mpr ⟨mem,h⟩)) (keep i mem)

lemma eighth_scale {g : ℕ} (hg : 128 ≤ g) (pos : 0 < L) (budget : 864*g*L ≤ n) :
    Scale g n 2 ((g+7)/8) L := by
  let s := (g+7)/8
  have span : g ≤ 8*s := by unfold s; omega
  have low : 16 ≤ s := by unfold s; omega
  refine ⟨pos,by omega,?_,?_⟩
  · change g^2 ≤ 2^2*s^3
    linarith only [Nat.pow_le_pow_left span 2,Nat.mul_le_mul_left (s^2) low]
  · change 27*g^4*L ≤ 16*n*s^3
    linarith only [Nat.mul_le_mul_left (g*L) (Nat.pow_le_pow_left span 3),
      Nat.mul_le_mul_right (s^3) budget]

/-- The positions refer to G, even when the copies must survive in J. -/
theorem placed_pairs {p : ℕ} (hk : 128 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    (hb : Fast G v k n) (cover : Bicliques G J p) (hd : 0 < d)
    (budget : 864*(2*k+1)*(4*d+w) ≤ n) :
    ∃ T : Finset ℕ, Spaced T ∧ (k-1)/2 + 1 ≤ #T + (2*k+1+7)/8 + p ∧
      ∀ i ∈ T, 4 ≤ i ∧ i < k ∧ Even i ∧ StablePair J d w (layer G v i) (layer G v (i+1)) := by
  let u := (k-1)/2
  let F := skipped G J v u
  let R := (range u) \ insert 0 F
  let I := R.image (fun a => 2*a+2)
  have count : u ≤ #I + p + 1 := by
    have bound : #F ≤ p := skipped_le cover v u
    have eq : #I = #R := card_image_of_injective _ (by intro a b he; dsimp at he; omega)
    have h := le_card_sdiff (t:=range u) (s:=insert 0 F)
    rw [card_range] at h
    have := card_insert_le 0 F
    unfold R at eq
    omega
  have sep : Spaced I := by
    intro i hi he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,eq⟩ := mem_image.mp he
    omega
  have ok (i : ℕ) (hi : i ∈ I) : 4 ≤ i ∧ i < k ∧ Even i := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    simp only [R,mem_sdiff,mem_range,mem_insert,u] at ha
    exact ⟨by omega,by omega,a+1,by omega⟩
  have keep (i : ℕ) (hi : i ∈ I) : ∀ z ∈ crossing G v i, J.Adj z.1 z.2 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨mem,out⟩ := mem_sdiff.mp ha
    intro z hz
    by_contra bad
    apply out
    apply mem_insert_of_mem
    unfold F skipped
    simp only [mem_filter]
    exact ⟨mem,z,hz,bad⟩
  obtain ⟨T,sub,le,hT⟩ := (eighth_scale hk (by omega) budget).locate hn hb (by omega) sep
    (fun i hi => ⟨(ok i hi).1,(ok i hi).2.1⟩) keep
  refine ⟨T,fun i hi he => sep i (sub hi) (sub he),by unfold u at count; omega,?_⟩
  intro i hi
  obtain ⟨lo,up,even⟩ := ok i (sub hi)
  exact ⟨lo,up,even,hT i hi⟩

end MasterThesis.Layers.Bridge
