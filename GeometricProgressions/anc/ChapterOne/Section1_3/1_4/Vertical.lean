module
public import ChapterOne.Section1_3.«1_4».Rescale
public import ChapterOne.Simplex.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Insert the first vertical progression of the two-prime grid into the
mixed dyadic count, keeping the existing odd progressions. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Density.Vertical
open Finset Filter Topology Simplex

variable {d B n a b l i j m : ℕ} {A : Set ℕ}

def stopAt (d B : ℕ) := min (4^d) (2^d * 3^(B+1))
def bases (n d B : ℕ) := seeds 210 (n / stopAt d B) (n / T d B)
def column (n d B : ℕ) : Set ℕ := {x | ∃ a ∈ bases n d B, ∃ i ≤ d, 3^i*a = x}
def saving (d B : ℕ) : ℝ := (8:ℝ)/35 * (1/(T d B : ℝ) - 1/(stopAt d B : ℝ))

lemma window (hd : 2 ≤ d) (lo : 2^d*3^B ≤ 3^d) (hi : 3^d < 2^d*3^(B+1)) :
    T d B < stopAt d B := by
  have h : 2^(d+1)*3^B < 4^d := by
    by_cases he : d = 2
    · subst d
      have : B = 0 := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ B by omega)
        omega
      subst B
      decide
    have aux (t : ℕ) (ht : 3 ≤ t) : 2*3^t < 4^t := by
      induction t, ht using Nat.le_induction with
      | base => decide
      | succ t _ ih => rw [pow_succ,pow_succ]; omega
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 2 lo).trans_lt (aux d (by omega))
  unfold T stopAt
  refine max_lt (lt_min (Nat.pow_lt_pow_left (by decide) (by omega)) hi) (lt_min h ?_)
  rw [pow_succ,pow_succ, mul_assoc, ← mul_comm (3^B)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by decide : 2 < 3) (by positivity : 0 < 3^B))
    (by positivity)

lemma tpos (d B : ℕ) : 0 < T d B := lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma data (h : a ∈ bases n d B) :
    0 < a ∧ Nat.Coprime 210 a ∧ n < 4^d*a ∧ n < 2^d*3^(B+1)*a ∧
      3^d*a ≤ n ∧ 2^(d+1)*3^B*a ≤ n := by
  obtain ⟨h,c⟩ := mem_filter.mp h
  obtain ⟨l,u⟩ := mem_Ioc.mp h
  have lower := (Nat.div_lt_iff_lt_mul (by unfold stopAt; positivity : 0 < stopAt d B)).mp l
  have upper := (Nat.le_div_iff_mul_le (tpos d B)).mp u
  rw [mul_comm] at lower upper
  exact ⟨(Nat.zero_le _).trans_lt l,c,lower.trans_le (Nat.mul_le_mul_right _ (min_le_left _ _)),
    lower.trans_le (Nat.mul_le_mul_right _ (min_le_right _ _)),
    (Nat.mul_le_mul_right _ (le_max_left _ _)).trans upper,
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans upper⟩

lemma valuation (ha : a ∈ bases n d B) (i : ℕ) {r : ℕ}
    (hr : r.Prime) (h : r ∣ 210) :
    (3^i*a).factorization r = if 3 = r then i else 0 := by
  have hc := hr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h (data ha).2.1)
  rw [Nat.factorization_mul (by positivity) (data ha).1.ne', Nat.prime_three.factorization_pow,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hc,Finsupp.single_apply]
  simp

lemma avoidS (ha : a ∈ bases n d B) (hi : i ≤ d) (hb : b ∈ S n d m) (hj : j ≤ d)
    (eq : 3^i*a = y d m b j) : False := by
  have h := valuation ha i Nat.prime_three (by decide)
  rw [eq,val hb] at h
  by_cases hm : m = 0
  · subst m
    have h5 := valuation ha i (by decide : Nat.Prime 5) (by decide)
    rw [eq,val hb] at h5
    simp [p0,p1] at h h5
    have hj0 : j = 0 := by omega
    have hi' : i = d := by omega
    rw [hi',hj0,y,p0,pow_zero,mul_one,Nat.sub_zero] at eq
    obtain rfl := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^d) eq
    have small := (smem hb).2.1
    rw [p1] at small
    exact (data ha).2.2.1.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (by decide : 4 ≤ 5) d)).trans small)
  · have h3 : 3 ∣ modulus m := by
      simp only [modulus, ite_eq_right hm]
      exact Nat.prime_three.dvd_primorial_iff.mpr (pmin m)
    have gt : 3 < p m := p0 ▸ inc (show 0 < m by omega)
    have gt' := gt.trans (inc (Nat.lt_succ_self m))
    simp [absent hb Nat.prime_three h3,gt.ne',gt'.ne'] at h
    have he := (bounds hb hj).1
    rw [← eq,← h,pow_zero,one_mul] at he
    exact he.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d)).trans
      (data ha).2.2.2.2.1)

lemma avoidZ (hd : 2 ≤ d) (ha : a ∈ bases n d B) (hi : i ≤ d) (hb : b ∈ Z n d) (hj : j ≤ d)
    (eq : 3^i*a = z d b j) : False := by
  have h := valuation ha i Nat.prime_three (by decide)
  have h7 := valuation ha i Nat.prime_seven (by decide)
  rw [eq,zVal hb] at h h7
  norm_num at h h7
  omega

/-- The middle point hits every (d+1)-term AP in the first 2d positions. -/
lemma second (hd : 2 ≤ d) (hl : 0 < l) : 2*d ≤ Exponents.mixed (d+1) l := by
  by_contra! h
  have cover : Exponents.Covers (d+1) (Exponents.mixed (d+1) l + 1) {d} := by
    intro u s hs hu
    rw [Nat.add_sub_cancel] at hu
    have one : s = 1 := by
      by_contra! ne
      have := Nat.mul_le_mul_right d (show 2 ≤ s by omega)
      omega
    subst s
    rw [one_mul] at hu
    exact ⟨d-u,by omega,by rw [mem_singleton,one_mul]; omega⟩
  have := Exponents.mixed_lower (by omega : 3 ≤ d+1) l cover
  rw [card_singleton] at this
  omega

lemma odd (h : a ∈ column n d B) : ¬2 ∣ a := by
  obtain ⟨b,hb,i,_,rfl⟩ := h
  have hc := Nat.Coprime.of_dvd_left (by decide : 2 ∣ 210) (data hb).2.1
  exact Nat.prime_two.coprime_iff_not_dvd.mp
    (((by decide : Nat.Coprime 2 3).pow_right i).mul_right hc)

lemma omission {t : ℕ} (hr : t < n) (h : 2^t*a ≤ n) (hm : 2^t*a ∉ A) :
    t ∈ omissions A n a := by
  classical
  exact mem_filter.mpr ⟨mem_range.mpr hr,h,hm⟩

lemma dyadic (hd : 2 ≤ d) (hf : GPFree A (d+1)) (ha : a ∈ X n d l) :
    l < #(omissions (A ∪ column n d B) n a) := by
  classical
  have even {t : ℕ} (ht : 0 < t) : 2^t*a ∉ column n d B :=
    fun h => odd h (dvd_mul_of_dvd_left (dvd_pow_self _ ht.ne') _)
  by_cases h : a ∈ column n d B
  · obtain ⟨b,hb,j,hj,rfl⟩ := h
    obtain ⟨pb,_,lt,lt',_,up⟩ := data hb
    have hsmall := (xmem ha).2.1
    have hl : l = 0 := by
      by_contra! ne
      have he : 4^d ≤ 2^(Exponents.mixed (d+1) l) := by
        rw [show 4 = (2:ℕ)^2 by decide, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (second hd (by omega))
      exact lt.not_ge ((Nat.mul_le_mul he (Nat.le_mul_of_pos_left _ (by positivity))).trans hsmall)
    have hB : j ≤ B := by
      by_contra! gt
      have he : d ≤ Exponents.mixed (d+1) l := by simpa using Exponents.mixed_ge (d+1) l
      rw [mul_assoc] at lt'
      exact lt'.not_ge ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) gt))).trans hsmall)
    subst l
    obtain ⟨i,hi,miss⟩ := missingRatio hf (by positivity : 0 < 2*(3^j*b))
      (by decide : 0 < 1) (by decide : 1 < 2)
    rw [one_pow,one_mul,← mul_assoc,← pow_succ] at miss
    have htop : 2^(i+1)*(3^j*b) ≤ n := by
      rw [mul_assoc] at up
      exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hi))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hB))).trans up
    have hi' := (i+1).lt_two_pow_self.trans_le
      ((Nat.le_mul_of_pos_right _ (xmem ha).1).trans htop)
    exact card_pos.mpr ⟨i+1, omission hi' htop (fun he => he.elim miss (even (Nat.succ_pos _)))⟩
  · refine (enoughOmissions hf hd ha).trans_le (card_le_card ?_)
    intro i hi
    obtain ⟨hr,ht,miss⟩ := mem_filter.mp hi
    refine omission (mem_range.mp hr) ht (fun e => e.elim miss ?_)
    cases i with
    | zero => simpa using h
    | succ i => exact even (Nat.succ_pos _)

lemma hole_mem : a ∈ holes A n ↔ (0 < a ∧ a ≤ n) ∧ a ∉ A := Rescale.hole_mem

private lemma omitted (h : i ∈ omissions A n a) :
    i < n ∧ 2^i*a ≤ n ∧ 2^i*a ∉ A := by
  classical
  exact ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma avoidColumn (h : a ∈ column n d B) : a ∉ Rescale.zone n d := by
  obtain ⟨b,hb,i,_,rfl⟩ := h
  intro hx
  apply hx.2.2.2.1
  simpa using valuation hb i Nat.prime_five (by decide)

lemma packingPlus (hd : 2 ≤ d) (hf : GPFree A (d+1)) (n B L M : ℕ) :
    (∑ l ∈ range L, #(X n d l)) + ((∑ m ∈ range M, #(S n d m)) + #(Z n d)) +
      #(bases n d B) ≤ #(holes (A ∪ Rescale.zone n d) n) := by
  classical
  let R := A ∪ Rescale.zone n d
  change _ ≤ #(holes R n)
  have hpack : (∑ l ∈ range L, #(X n d l)) +
      ((∑ m ∈ range M, #(S n d m)) + #(Z n d)) ≤ #(holes (R ∪ column n d B) n) := by
    apply packingCore hd L M
    · intro l a ha
      refine (dyadic (B := B) hd hf ha).trans_le (card_le_card ?_)
      intro i hi
      obtain ⟨hr,ht,miss⟩ := omitted hi
      refine omission hr ht ?_
      rintro ((h|h)|h)
      · exact miss (Or.inl h)
      · have h2 := Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp
          (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 6) h.1))
        exact separateOdd ha h2 h.2.1 rfl
      · exact miss (Or.inr h)
    · intro m b hb
      obtain ⟨j,hj,miss⟩ := missingRatio hf (spos hb) (prime m).pos (inc (Nat.lt_succ_self m))
      refine ⟨j,hj,fun h => h.elim (fun v => v.elim miss (Rescale.avoidS hb hj)) ?_⟩
      rintro ⟨a,ha,i,hi,eq⟩
      exact avoidS ha hi hb hj eq
    · intro b hb
      obtain ⟨j,hj,miss⟩ := missingRatio hf (zmem hb).1 (by decide : 0 < 7) (by decide : 7 < 9)
      refine ⟨j,hj,fun h => h.elim (fun v => v.elim miss (Rescale.avoidZ hb j)) ?_⟩
      rintro ⟨a,ha,i,hi,eq⟩
      exact avoidZ hd ha hi hb hj eq
  have sub : holes (R ∪ column n d B) n ⊆ holes R n := by
    intro t ht
    obtain ⟨h,miss⟩ := hole_mem.mp ht
    exact hole_mem.mpr ⟨h,fun e => miss (Or.inl e)⟩
  have hcol : #(bases n d B) ≤ #(holes R n \ holes (R ∪ column n d B) n) := by
    have pick (a : ↥(bases n d B)) : ∃ i ≤ d, 3^i*a.val ∉ A := by
      simpa only [one_pow,one_mul] using
        missingRatio hf (data a.property).1 (by decide : 0 < 1) (by decide : 1 < 3)
    choose f hi hm using pick
    have out (a : ↥(bases n d B)) :
        3^(f a)*a.val ∈ holes R n \ holes (R ∪ column n d B) n := by
      have hu := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3)
        (hi a))).trans (data a.property).2.2.2.2.1
      exact mem_sdiff.mpr ⟨hole_mem.mpr ⟨⟨mul_pos (by positivity) (data a.property).1,hu⟩,
        fun h => h.elim (hm a) (avoidColumn ⟨_,a.property,_,hi a,rfl⟩)⟩,
        fun h => (hole_mem.mp h).2 (Or.inr ⟨_,a.property,_,hi a,rfl⟩)⟩
    let g : ↥(bases n d B) → ↥(holes R n \ holes (R ∪ column n d B) n) := fun a => ⟨_,out a⟩
    have inj : Function.Injective g := by
      intro a b eq
      have he : 3^(f a)*a.val = 3^(f b)*b.val := congrArg Subtype.val eq
      have hx := valuation a.property (f a) Nat.prime_three (by decide)
      rw [he,valuation b.property _ Nat.prime_three (by decide)] at hx
      simp at hx
      rw [hx] at he
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by positivity) he)
    simpa using Fintype.card_le_of_injective g inj
  rw [card_sdiff_of_subset sub] at hcol
  have := card_le_card sub
  omega

lemma saving_pos (hw : T d B < stopAt d B) : 0 < saving d B := by
  have := tpos d B
  exact mul_pos (by norm_num : (0:ℝ) < 8/35)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hw)))

lemma bases_limit (hw : T d B < stopAt d B) :
    Tendsto (fun n : ℕ => (#(bases n d B) : ℝ) / n) atTop (𝓝 (saving d B)) := by
  have e : weight 210 = (8:ℝ)/35 := by
    norm_num [weight,show Nat.totient 210 = 48 by decide +kernel]
  simpa only [bases,saving,mass,pow_one,e] using
    massLimit 210 1 _ _ (by decide) (tpos d B) hw.le

theorem density (hd : 2 ≤ d) (hw : T d B < stopAt d B) (hf : GPFree A (d+1)) :
    upperDensity A + Rescale.gain d + saving d B ≤
      1 - ((∑' l, mixedDyadic (d+1) l) + ((∑' m, row d m) + extra d)) := by
  apply density_limit hd
  intro m
  rw [← le_sub_iff_add_le, sub_sub]
  have hx : Tendsto (fun n : ℕ => ∑ l ∈ range m, (#(X n d l) : ℝ) / n)
      atTop (𝓝 (∑ l ∈ range m, mixedDyadic (d+1) l)) :=
    tendsto_finsetSum _ (fun l _ => initialLimit 2 (2^(Exponents.mixed (d+1) l)) (by decide) (by positivity))
  have hy : Tendsto (fun n : ℕ => ∑ i ∈ range m, (#(S n d i) : ℝ) / n)
      atTop (𝓝 (∑ i ∈ range m, row d i)) :=
    tendsto_finsetSum _ (fun i _ => rowLimit d i)
  refine Rescale.transfer hd hf ?_ (fun n => packingPlus hd hf n B m m)
  simpa only [Nat.cast_add,Nat.cast_sum,div_eq_mul_inv,add_mul,sum_mul] using
    (hx.add (hy.add (extraLimit d))).add (bases_limit hw)

end MasterThesis.Density.Vertical
