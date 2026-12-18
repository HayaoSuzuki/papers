module
public import ChapterOne.Simplex.Chains.Packing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous packings for several ratios. A later modulus contains both
primes of every earlier ratio. The smooth multiplier is recovered independently. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains
open Finset Density Across Filter Topology

abbrev Label := ℕ × ℕ

structure Schedule {K : ℕ} (M : ℕ) (R : Fin K → Ratio) : Prop where
  sound : ∀ i, Sound (R i)
  base : ∀ i, M ∣ (R i).m
  nonunit : ∀ i, 1 < (R i).p
  order : ∀ i j, i < j → (R i).p * (R i).q ∣ (R j).m

structure Points (M d : ℕ) (V : Labels) : Prop where
  good : ∀ l ∈ V, 0 < l.1 ∧ 0 < l.2 ∧ l.1 ∣ M^16
  unique : ∀ l ∈ V, ∀ m ∈ V, l.1 = m.1 → l = m
  quiet : ∀ l ∈ V, Quiet d l.1 l.2

variable {K M d n b c i s j t : ℕ} {R : Fin K → Ratio} {V : Labels}
  {f g : Fin K} {l m : Label} {A : Set ℕ}

def group (r : Ratio) (d n : ℕ) (l : Label) (j : ℕ) :=
  heads r (r.q^d*l.1) (r.p^d*l.2) n ((d+1)*j)

lemma pos (hr : Sound (R f)) (hv : Points M d V) (hl : l ∈ V) :
    0 < (R f).q^d*l.1 ∧ 0 < (R f).p^d*l.2 :=
  ⟨mul_pos (pow_pos (hr.hp.trans hr.lt) _) (hv.good l hl).1,
   mul_pos (pow_pos hr.hp _) (hv.good l hl).2.1⟩

lemma info (hs : Schedule M R) (hv : Points M d V) (hl : l ∈ V)
    (hb : b ∈ group (R f) d n l j) (hi : i ≤ d) :
    let z := point (R f) d ((d+1)*j) b i
    0 < b ∧ 0 < z ∧ (R f).m.Coprime z ∧ n < l.2*z ∧ z*l.1 ≤ n := by
  have hr := hs.sound f
  obtain ⟨hp,hq⟩ := pos hr hv hl
  obtain ⟨pb,cb,lo,up⟩ := (mem_row hr hp hq).mp (mem_sdiff.mp hb).1
  have pp := hr.hp
  have pq := pp.trans hr.lt
  have cc := ((hr.mp.pow_right (d-i)).mul_right (hr.mq.pow_right i)).mul_right
    ((hr.mp.pow_right ((d+1)*j)).mul_right cb)
  obtain ⟨low,high⟩ := termBounds hr.lt.le hi ((R f).p^((d+1)*j)*b)
  refine ⟨pb,by unfold point; positivity,cc,?_,?_⟩
  · rw [mul_comm _ l.2,mul_assoc] at lo
    exact lo.trans_le (Nat.mul_le_mul_left _ low)
  · have le := Nat.mul_le_mul_right b (Nat.pow_le_pow_left hr.lt.le ((d+1)*j))
    rw [mul_right_comm] at up
    exact (Nat.mul_le_mul_right l.1 (high.trans (Nat.mul_le_mul_left _ le))).trans up

lemma earlier (hs : Schedule M R) (hd : 0 < d) (fg : f < g) (b i j : ℕ) :
    ¬ (R g).m.Coprime (point (R f) d j b i) := by
  intro hc
  have h := Nat.Coprime.of_dvd_left (hs.order f g fg) hc
  have cp := Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp h).1
  have hp := hs.nonunit f
  by_cases hi : i = 0
  · have e := (Nat.Coprime.of_dvd_left (dvd_mul_right (R f).p (R f).q) cp.1).eq_one_of_dvd
      (dvd_pow_self _ (by omega))
    omega
  · have e := (Nat.Coprime.of_dvd_left (dvd_mul_left (R f).q (R f).p) cp.2).eq_one_of_dvd
      (dvd_pow_self _ hi)
    have := (hs.sound f).lt
    omega

lemma separate (hs : Schedule M R) (hd : 0 < d) (hv : Points M d V) (hl : l ∈ V) (hm : m ∈ V)
    (hb : b ∈ group (R f) d n l j) (hc : c ∈ group (R g) d n m t) (hi : i ≤ d) (ht : s ≤ d)
    (eq : point (R f) d ((d+1)*j) b i*l.1 = point (R g) d ((d+1)*t) c s*m.1) :
    (f,l,j) = (g,m,t) ∧ b = c := by
  obtain ⟨_,pa,ca,_⟩ := info hs hv hl hb hi
  obtain ⟨_,_,cc,_⟩ := info hs hv hm hc ht
  obtain ⟨e,pt⟩ := parts pa (Nat.Coprime.of_dvd_left (hs.base f) ca)
    (Nat.Coprime.of_dvd_left (hs.base g) cc)
    ⟨16,(hv.good l hl).2.2⟩ ⟨16,(hv.good m hm).2.2⟩ eq
  have fg : f = g := by
    rcases lt_trichotomy f g with a|a|a
    · rw [← e] at cc
      exact (earlier hs hd a _ _ _ cc).elim
    · exact a
    · rw [e] at ca
      exact (earlier hs hd a _ _ _ ca).elim
  subst g
  obtain rfl := hv.unique _ hl _ hm pt
  obtain ⟨hp,hq⟩ := pos (hs.sound f) hv hl
  obtain ⟨rfl,bc⟩ := packing (hs.sound f) hp hq hb hc hi ht e
  exact ⟨rfl,bc⟩

def indexSet (K : ℕ) (V : Labels) (T : ℕ) :=
  (univ : Finset (Fin K)) ×ˢ (V ×ˢ range T)

def starts (R : Fin K → Ratio) (d n : ℕ) (z : Fin K × Label × ℕ) :=
  group (R z.1) d n z.2.1 z.2.2

def pay (R : Fin K → Ratio) (d : ℕ) (z : Fin K × Label × ℕ) :=
  let r := R z.1
  price r (r.q^d*z.2.1.1) (r.p^d*z.2.1.2) ((d+1)*z.2.2)

lemma finite (hs : Schedule M R) (hd : 0 < d) (hv : Points M d V) (hf : GPFree A (d+1)) (n T : ℕ) :
    countA A n + (#(rest M V A n) + ∑ z ∈ indexSet K V T, #(starts R d n z)) ≤ n := by
  classical
  let S := (indexSet K V T).sigma (starts R d n)
  let val (x : ↥S) (i : ℕ) :=
    point (R x.val.1.1) d ((d+1)*x.val.1.2.2) x.val.2 i * x.val.1.2.1.1
  have label (x : ↥S) : x.val.1.2.1 ∈ V :=
    (mem_product.mp (mem_product.mp (mem_sigma.mp x.property).1).2).1
  have mem (x : ↥S) : x.val.2 ∈ group (R x.val.1.1) d n x.val.1.2.1 x.val.1.2.2 :=
    (mem_sigma.mp x.property).2
  have pick (x : ↥S) : ∃ i ≤ d, val x i ∉ A := by
    have hr := hs.sound x.val.1.1
    have pb := (info hs hv (label x) (mem x) (Nat.zero_le d)).1
    have start := mul_pos (mul_pos (pow_pos hr.hp ((d+1)*x.val.1.2.2)) pb) (hv.good _ (label x)).1
    obtain ⟨i,hi,miss⟩ := missingRatio (d := d) hf start hr.hp hr.lt
    exact ⟨i,hi,by simpa only [val,point,mul_assoc] using miss⟩
  choose f hi hm using pick
  have out (x : ↥S) : val x (f x) ∈ holes A n \ rest M V A n := by
    obtain ⟨_,hp,hc,lo,up⟩ := info hs hv (label x) (mem x) (hi x)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨mul_pos hp (hv.good _ (label x)).1,up⟩,hm x⟩,
      fun h => (mem_filter.mp h).2 ⟨_,_,label x,hp,
        Nat.Coprime.of_dvd_left (hs.base _) hc,lo,rfl⟩⟩
  let g : ↥S → ↥(holes A n \ rest M V A n) := fun x => ⟨_,out x⟩
  have inj : Function.Injective g := by
    intro x y e
    have eq : val x (f x) = val y (f y) := congrArg Subtype.val e
    obtain ⟨p,q⟩ := separate hs hd hv (label x) (label y) (mem x) (mem y) (hi x) (hi y) eq
    exact Subtype.ext (Sigma.ext p (heq_of_eq q))
  have h : #S ≤ #(holes A n \ rest M V A n) := by
    simpa using Fintype.card_le_of_injective g inj
  have sub : rest M V A n ⊆ holes A n := filter_subset _ _
  unfold S at h
  rw [card_sdiff_of_subset sub,card_sigma] at h
  have := card_le_card sub
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not,Nat.card_Ioc,Nat.sub_zero]
  omega

theorem boost (hs : Schedule M R) (hd : 0 < d) (hv : Points M d V) (hf : GPFree A (d+1))
    {cost : ℕ → ℕ} {c : ℝ} (hc : ∀ n, cost n ≤ #(rest M V A n))
    (ht : Tendsto (fun n : ℕ => (cost n : ℝ) / n) atTop (𝓝 c)) (T : ℕ) :
    upperDensity A ≤ 1 - (c + ∑ z ∈ indexSet K V T, pay R d z) := by
  have hy : Tendsto (fun n : ℕ => ∑ z ∈ indexSet K V T, (#(starts R d n z) : ℝ) / n)
      atTop (𝓝 (∑ z ∈ indexSet K V T, pay R d z)) := by
    apply tendsto_finsetSum
    intro z hz
    have hl := (mem_product.mp (mem_product.mp hz).2).1
    obtain ⟨hp,hq⟩ := pos (hs.sound z.1) hv hl
    exact head_limit (hs.sound z.1) hp hq _
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.add hy)
  rw [← h.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) h.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  rw [le_sub_iff_add_le, ← add_div, ← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (Nat.add_le_add_left (Nat.add_le_add_right (hc n) _) _).trans
    (finite hs hd hv hf n T)

end MasterThesis.Simplex.Chains
