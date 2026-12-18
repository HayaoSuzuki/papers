module
public import ChapterOne.Section1_3.«1_4».Counting
import ChapterOne.Section1_2.«1_5»
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Positivity

/-! For a positive M the allowed prime support consists of the primes dividing M.
Taking the product of a finite set of primes realizes any finite support. -/
@[expose] public section
noncomputable section
namespace MasterThesis.PrimeSupport
open Finset Filter Topology Density

/-- Positive rational ratios are represented by numerator and denominator.
For positive inputs this predicate means all prime factors divide M. -/
def Smooth (M u : ℕ) := ∀ p : ℕ, p.Prime → p ∣ u → p ∣ M

/-- The progression has length d+1 and ratio v/u. -/
def Restricted (M d : ℕ) (B : Set ℕ) :=
  ∀ a u v : ℕ, 0 < a → 0 < u → u < v → Smooth M u → Smooth M v →
    ∃ i ≤ d, u^(d-i)*v^i*a ∉ B

def Free (M d : ℕ) (B : Finset ℕ) := Restricted M d B

/-- Finite maximum for the problem on primes dividing M. -/
def maximum (M d n : ℕ) : ℕ := by
  classical
  exact (((Ioc 0 n).powerset).filter (Free M d)).sup card

variable {M d n i a u v : ℕ} {A : Set ℕ}

lemma smooth_unit (hu : Smooth M u) (hc : Nat.Coprime M u) : u = 1 := by
  by_contra h
  have hp := Nat.minFac_prime h
  have hd := Nat.minFac_dvd u
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (hu _ hp hd) hc)) hd

/-- An integer in the top range coprime to M cannot occur in a smooth edge. -/
lemma isolated (hu : 0 < u) (huv : u < v) (su : Smooth M u) (sv : Smooth M v)
    (top : v^d*a ≤ n) (hc : Nat.Coprime M (u^(d-i)*v^i*a)) :
    2^d*(u^(d-i)*v^i*a) ≤ n := by
  obtain ⟨hc,_⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨cu,cv⟩ := Nat.coprime_mul_iff_right.mp hc
  have unit {z e : ℕ} (hs : Smooth M z) (h : Nat.Coprime M (z^e)) : z^e = 1 := by
    by_cases he : e = 0
    · simp [he]
    have hz := smooth_unit hs (Nat.Coprime.of_dvd_right (dvd_pow_self z he) h)
    simp [hz]
  rw [unit su cu, unit sv cv, one_mul, one_mul]
  exact (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega : 2 ≤ v) d)).trans top

def augment (M : ℕ) (A : Set ℕ) (d n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 n).filter (fun z => z ∈ A ∨ (Nat.Coprime M z ∧ n < 2^d*z))

lemma augment_restricted (hf : Restricted M d A) (n : ℕ) : Free M d (augment M A d n) := by
  classical
  intro a u v ha hu hv su sv
  by_contra! hall
  have top : v^d*a ≤ n := by
    have h := (mem_Ioc.mp (mem_filter.mp (hall d le_rfl)).1).2
    simpa using h
  obtain ⟨i,hi,miss⟩ := hf a u v ha hu hv su sv
  obtain ⟨hc,high⟩ := (mem_filter.mp (hall i hi)).2.resolve_left miss
  exact high.not_ge (isolated hu hv su sv top hc)

lemma restrict (M : ℕ) (hf : GPFree A (d+1)) : Restricted M d A :=
  fun _ _ _ ha hu hv _ _ => missingRatio hf ha hu hv

lemma free_augment (hf : GPFree A (d+1)) (n : ℕ) : Free M d (augment M A d n) :=
  augment_restricted (restrict M hf) n

/-- A pair of primes outside the support with a nonempty interval of starts. -/
structure Outside (M : ℕ) where
  p : ℕ
  q : ℕ
  hp : p.Prime
  hq : q.Prime
  lt : p < q
  gap : q < 2*p
  cp : M.Coprime p
  cq : M.Coprime q

lemma outside_exists (hm : 0 < M) : Nonempty (Outside M) := by
  obtain ⟨p,q,hp,hq,h,lt,hi⟩ := lemma_1_5_interval (max M 7) (le_max_right _ _)
  have mp := lt_of_le_of_lt (le_max_left M 7) h
  refine ⟨⟨p,q,hp,hq,lt,by omega,?_,?_⟩⟩
  · exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm mp)).symm
  · exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (mp.trans lt))).symm

def starts {M : ℕ} (w : Outside M) (d n : ℕ) := seeds (M*w.p) (n / (2*w.p)^d) (n / w.q^d)

variable {w : Outside M}

lemma limits (ha : a ∈ starts w d n) :
    0 < a ∧ n < (2*w.p)^d*a ∧ w.q^d*a ≤ n ∧ Nat.Coprime (M*w.p) a := by
  have := w.hp.pos
  have := w.hq.pos
  obtain ⟨hr,hc⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hr
  exact ⟨(Nat.zero_le _).trans_lt lo,by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp lo,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp hi,hc⟩

lemma distinct {b j : ℕ} (ha : a ∈ starts w d n) (hb : b ∈ starts w d n)
    (hi : i ≤ d) (hj : j ≤ d)
    (he : w.p^(d-i)*w.q^i*a = w.p^(d-j)*w.q^j*b) : a = b := by
  have val {z : ℕ} (hz : z ∈ starts w d n) (t : ℕ) :
      (w.p^(d-t)*w.q^t*z).factorization w.p = d-t := by
    have hz0 := (limits hz).1
    have hp := w.hp
    have := w.hp.pos
    have := w.hq.pos
    have hc := Nat.Coprime.of_dvd_left (dvd_mul_left w.p M) (limits hz).2.2.2
    rw [Nat.factorization_mul (by positivity) hz0.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp
        (((Nat.coprime_primes w.hp w.hq).mpr w.lt.ne).pow_right t)),
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc)]
    simp
  have h := congrArg (fun x : ℕ => x.factorization w.p) he
  change (w.p^(d-i)*w.q^i*a).factorization w.p = (w.p^(d-j)*w.q^j*b).factorization w.p at h
  rw [val ha, val hb] at h
  have : i = j := by omega
  subst j
  have := w.hp.pos
  have := w.hq.pos
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < w.p^(d-i)*w.q^i) he

theorem restricted_transfer (w : Outside M) (hf : Restricted (M*w.p*w.q) d A) (n : ℕ) :
    countA A n + #(starts w d n) ≤ maximum M d n := by
  classical
  have := w.hp.pos
  have := w.hq.pos
  let B := (Ioc 0 n).filter (fun z => z ∈ A)
  have sub : B ⊆ augment M A d n := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, Or.inl (mem_filter.mp hz).2⟩
  have hs : Restricted M d A := by
    intro a u v ha hu hv su sv
    have hd : M ∣ M*w.p*w.q := dvd_mul_of_dvd_left (dvd_mul_right M _) _
    exact hf a u v ha hu hv (fun r hr h => (su r hr h).trans hd)
      (fun r hr h => (sv r hr h).trans hd)
  have maxB : #(augment M A d n) ≤ maximum M d n := by
    unfold maximum
    exact le_sup (f := card) (mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), augment_restricted hs n⟩)
  have pick (a : ↥(starts w d n)) : ∃ i ≤ d, w.p^(d-i)*w.q^i*a.val ∉ A :=
    hf _ _ _ (limits a.property).1 w.hp.pos w.lt
      (fun _ _ h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h M) _)
      (fun _ _ h => dvd_mul_of_dvd_right h _)
  choose f hf' hmiss using pick
  let value := fun a : ↥(starts w d n) => w.p^(d-f a)*w.q^(f a)*a.val
  have mem (a : ↥(starts w d n)) : value a ∈ augment M A d n \ B := by
    obtain ⟨ha,low,high,hc⟩ := limits a.property
    obtain ⟨lo,up⟩ := termBounds w.lt.le (hf' a) a.val
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,up.trans high⟩,
      Or.inr ⟨?_,?_⟩⟩,fun h => hmiss a (mem_filter.mp h).2⟩
    · unfold value; positivity
    · exact ((w.cp.pow_right _).mul_right
        (w.cq.pow_right _)).mul_right
        (Nat.Coprime.of_dvd_left (dvd_mul_right M w.p) hc)
    · rw [mul_pow, mul_assoc] at low
      exact low.trans_le (Nat.mul_le_mul_left _ lo)
  let g : ↥(starts w d n) → ↥(augment M A d n \ B) := fun a => ⟨_,mem a⟩
  have inj : Function.Injective g := fun a b e => Subtype.ext
    (distinct a.property b.property (hf' a) (hf' b) (congrArg Subtype.val e))
  have h : #(starts w d n) ≤ #(augment M A d n \ B) := by
    simpa using Fintype.card_le_of_injective g inj
  rw [card_sdiff_of_subset sub] at h
  change #B + _ ≤ _
  have := card_le_card sub
  omega

theorem finite_transfer (w : Outside M) (hf : GPFree A (d+1)) (n : ℕ) :
    countA A n + #(starts w d n) ≤ maximum M d n :=
  restricted_transfer w (restrict _ hf) n

/-- The new family already improves the finite extremal problem after adding
just p and q to the support. -/
theorem finite_extension (w : Outside M) (d n : ℕ) :
    maximum (M*w.p*w.q) d n + #(starts w d n) ≤ maximum M d n := by
  classical
  let s := ((Ioc 0 n).powerset).filter (Free (M*w.p*w.q) d)
  have ne : s.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro a u v _ _ _ _ _
    exact ⟨0, Nat.zero_le _, by simp⟩
  obtain ⟨B,hB,he⟩ := Finset.exists_mem_eq_sup s ne card
  obtain ⟨sub,hf⟩ := mem_filter.mp hB
  have eq : countA (↑B : Set ℕ) n = #B := by
    unfold countA
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, Finset.mem_coe]
    exact and_iff_right_of_imp fun h => (mem_powerset.mp sub) h
  change s.sup card + _ ≤ _
  rw [he, ← eq]
  exact restricted_transfer w hf n

def ceiling (M d : ℕ) := limsup (fun n : ℕ => (maximum M d n : ℝ) / n) atTop

def saving (w : Outside M) (d : ℕ) := mass (M*w.p) d w.q (2*w.p)

lemma saving_pos (hm : 0 < M) (w : Outside M) (hd : 0 < d) :
    0 < saving w d := by
  have := w.hp.pos
  have := w.hq.pos
  unfold saving mass
  refine mul_pos (by unfold weight; positivity) (sub_pos.mpr ?_)
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (by exact_mod_cast w.gap) (by positivity) hd.ne')

lemma starts_limit (hm : 0 < M) (w : Outside M) (d : ℕ) :
    Tendsto (fun n : ℕ => (#(starts w d n) : ℝ) / n) atTop (𝓝 (saving w d)) :=
  massLimit _ _ _ _ (Nat.mul_pos hm w.hp.pos) w.hq.pos w.gap.le

/-- The comparison uses the limsup, so no convergence assumption is needed. -/
lemma comparison_of_limit (c g₀ : ℕ → ℕ) {δ : ℝ}
    (limit : Tendsto (fun n : ℕ => (g₀ n : ℝ) / n) atTop (𝓝 δ))
    (hc : ∀ n, c n + g₀ n ≤ maximum M d n) :
    limsup (fun n : ℕ => (c n : ℝ) / n) atTop + δ ≤ ceiling M d := by
  classical
  let f (n : ℕ) := (c n : ℝ) / n
  let g (n : ℕ) := (g₀ n : ℝ) / n
  let h (n : ℕ) := (maximum M d n : ℝ) / n
  have hg : Tendsto g atTop (𝓝 δ) := limit
  have le : f + g ≤ᶠ[atTop] h := by
    filter_upwards with n
    simp only [Pi.add_apply, f, g, h, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hc n
  have hh : IsBoundedUnder (· ≤ ·) atTop h := by
    refine ⟨1, ?_⟩
    change ∀ᶠ n in atTop, h n ≤ 1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hm' : maximum M d n ≤ n := by
      unfold maximum
      apply Finset.sup_le
      intro B hB
      have hb := card_le_card (mem_powerset.mp (mem_filter.mp hB).1)
      simpa using hb
    exact (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hm')
  have ub : IsBoundedUnder (· ≤ ·) atTop f := by
    obtain ⟨x,hx⟩ := hh
    change ∀ᶠ n in atTop, h n ≤ x at hx
    refine ⟨x, ?_⟩
    change ∀ᶠ n in atTop, f n ≤ x
    filter_upwards [le, hx] with n hn hx'
    exact (le_add_of_nonneg_right (by unfold g; positivity : 0 ≤ g n)).trans (hn.trans hx')
  have lb := isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ)) atTop
    (Eventually.of_forall fun n => by unfold f; positivity : ∀ᶠ n in atTop, 0 ≤ f n)
  change limsup f atTop + δ ≤ limsup h atTop
  rw [← hg.liminf_eq]
  refine (le_limsup_add ub lb hg.isBoundedUnder_le hg.isBoundedUnder_ge).trans ?_
  refine limsup_le_limsup le ?_ hh
  refine isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ)) atTop ?_
  filter_upwards with n
  simp only [Pi.add_apply, f, g]
  positivity

lemma comparison (hm : 0 < M) (w : Outside M) (c : ℕ → ℕ)
    (hc : ∀ n, c n + #(starts w d n) ≤ maximum M d n) :
    limsup (fun n : ℕ => (c n : ℝ) / n) atTop + saving w d ≤ ceiling M d := by
  exact comparison_of_limit c _ (starts_limit hm w d) hc

theorem transfer (hm : 0 < M) (w : Outside M) (hf : GPFree A (d+1)) :
    upperDensity A + saving w d ≤ ceiling M d :=
  comparison hm w (countA A) (finite_transfer w hf)

theorem extension (hm : 0 < M) (w : Outside M) (d : ℕ) :
    ceiling (M*w.p*w.q) d + saving w d ≤ ceiling M d :=
  comparison hm w (maximum (M*w.p*w.q) d) (finite_extension w d)

theorem strict_extension (hm : 0 < M) (hd : 0 < d) :
    ∃ w : Outside M, ceiling (M*w.p*w.q) d < ceiling M d := by
  obtain ⟨w⟩ := outside_exists hm
  exact ⟨w, lt_of_lt_of_le (lt_add_of_pos_right _ (saving_pos hm w hd)) (extension hm w d)⟩

/-- The same positive gap works for every unrestricted set A. -/
theorem uniform_gap (hm : 0 < M) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Set ℕ, GPFree A (d+1) → upperDensity A + ε ≤ ceiling M d := by
  obtain ⟨w⟩ := outside_exists hm
  exact ⟨saving w d, saving_pos hm w hd, fun _ hf => transfer hm w hf⟩

end MasterThesis.PrimeSupport
