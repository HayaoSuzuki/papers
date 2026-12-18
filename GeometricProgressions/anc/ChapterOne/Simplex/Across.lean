module
public import ChapterOne.Smooth.Restricted
import Mathlib.Tactic.Positivity

/-! Add disjoint progressions across blocks to any count of omissions which
avoids the specified points. Each pair (v,h) reserves multiplier v in blocks
whose cutoff is strictly smaller than h. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Across
open Finset Filter Topology Density PrimeSupport

abbrev Labels := Finset (ℕ × ℕ)
variable {M d n a b i j x y : ℕ} {w : Outside M} {V : Labels} {A : Set ℕ}

def Quiet (d v h : ℕ) : Prop :=
  ∀ a q r i : ℕ, 0 < a → 0 < q → q < r → i ≤ d →
    a*(q^(d-i)*r^i) = v → h ≤ a*r^d

def Reserved (M : ℕ) (V : Labels) (n z : ℕ) :=
  ∃ b l, l ∈ V ∧ 0 < b ∧ M.Coprime b ∧ n < l.2 * b ∧ b * l.1 = z

def rest (M : ℕ) (V : Labels) (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (holes A n).filter fun z => ¬Reserved M V n z

structure Valid (w : Outside M) (d : ℕ) (V : Labels) : Prop where
  good : ∀ l ∈ V, 0 < l.1 ∧ (∃ e : ℕ, l.1 ∣ M^e) ∧ w.q^d*l.1 ≤ w.p^d*l.2
  unique : ∀ l ∈ V, ∀ m ∈ V, l.1 = m.1 → l = m

lemma valid_of_pow {e : ℕ}
    (good : ∀ l ∈ V, 0 < l.1 ∧ l.1 ∣ M^e ∧ w.q^d*l.1 ≤ w.p^d*l.2)
    (unique : ∀ l ∈ V, ∀ m ∈ V, l.1 = m.1 → l = m) : Valid w d V := by
  refine ⟨?_,unique⟩
  intro l hl
  obtain ⟨hp,hd,hle⟩ := good l hl
  exact ⟨hp,⟨e,hd⟩,hle⟩

def interval (w : Outside M) (d n : ℕ) (l : ℕ × ℕ) :=
  seeds (M*w.p) (n / (w.p^d*l.2)) (n / (w.q^d*l.1))

def gain (w : Outside M) (d : ℕ) (l : ℕ × ℕ) :=
  Density.mass (M*w.p) 1 (w.q^d*l.1) (w.p^d*l.2)

lemma parts (ha : 0 < a) (ca : M.Coprime a) (cb : M.Coprime b)
    (hx : ∃ e : ℕ, x ∣ M^e) (hy : ∃ e : ℕ, y ∣ M^e) (e : a*x = b*y) : a = b ∧ x = y := by
  obtain ⟨i,hx⟩ := hx
  obtain ⟨j,hy⟩ := hy
  have ab := (ca.symm.pow_right j |>.of_dvd_right hy).dvd_of_dvd_mul_right
    (show a ∣ b*y from e ▸ dvd_mul_right a x)
  have ba := (cb.symm.pow_right i |>.of_dvd_right hx).dvd_of_dvd_mul_right
    (show b ∣ a*x from e.symm ▸ dvd_mul_right b y)
  have eq := Nat.dvd_antisymm ab ba
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha e⟩

def base (w : Outside M) (d a i : ℕ) := w.p^(d-i)*w.q^i*a

variable {l m : ℕ × ℕ}

lemma bounds (hv : Valid w d V) (hl : l ∈ V) (ha : a ∈ interval w d n l) :
    0 < a ∧ (M*w.p).Coprime a ∧ n < w.p^d*l.2*a ∧ w.q^d*l.1*a ≤ n := by
  obtain ⟨hr,hc⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hr
  obtain ⟨hp,_,le⟩ := hv.good l hl
  have pos := mul_pos (pow_pos w.hq.pos d) hp
  exact ⟨(Nat.zero_le _).trans_lt lo,hc,
    by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (pos.trans_le le)).mp lo,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le pos).mp hi⟩

lemma term (hv : Valid w d V) (hl : l ∈ V) (ha : a ∈ interval w d n l) (hi : i ≤ d) :
    0 < base w d a i ∧ M.Coprime (base w d a i) ∧
      n < l.2 * base w d a i ∧ base w d a i * l.1 ≤ n := by
  obtain ⟨pa,ca,lo,up⟩ := bounds hv hl ha
  obtain ⟨h₁,h₂⟩ := termBounds w.lt.le hi a
  have := w.hp.pos
  have := w.hq.pos
  refine ⟨by unfold base; positivity, ((w.cp.pow_right _).mul_right (w.cq.pow_right _)).mul_right
    (Nat.Coprime.of_dvd_left (dvd_mul_right M w.p) ca), ?_, ?_⟩
  · rw [mul_comm (w.p^d), mul_assoc] at lo
    exact lo.trans_le (Nat.mul_le_mul_left _ h₁)
  · rw [mul_right_comm] at up
    exact (Nat.mul_le_mul_right _ h₂).trans up

lemma separate (hv : Valid w d V) (hl : l ∈ V) (hm : m ∈ V)
    (ha : a ∈ interval w d n l) (hb : b ∈ interval w d n m) (hi : i ≤ d) (hj : j ≤ d)
    (e : base w d a i*l.1 = base w d b j*m.1) : l = m ∧ a = b := by
  obtain ⟨pa,ca,_⟩ := term hv hl ha hi
  obtain ⟨eq,pt⟩ := parts pa ca (term hv hm hb hj).2.1
    (hv.good l hl).2.1 (hv.good m hm).2.1 e
  -- Only positivity and coprimality are needed to read the p-adic exponent.
  obtain ⟨ha',ha'',_⟩ := bounds hv hl ha
  obtain ⟨hb',hb'',_⟩ := bounds hv hm hb
  refine ⟨hv.unique l hl m hm pt,?_⟩
  have val (z t : ℕ) (hz : 0 < z) (hc : (M*w.p).Coprime z) :
      (base w d z t).factorization w.p = d-t := by
    have := w.hp.pos
    have := w.hq.pos
    unfold base
    rw [Nat.factorization_mul (by positivity) hz.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self w.hp, Nat.factorization_eq_zero_of_not_dvd
        (w.hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes w.hp w.hq).mpr w.lt.ne).pow_right t)),
      Nat.factorization_eq_zero_of_not_dvd (w.hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left (dvd_mul_left w.p M) hc))]
    simp
  have h := congrArg (fun z : ℕ => z.factorization w.p) eq
  change (base w d a i).factorization w.p = (base w d b j).factorization w.p at h
  rw [val a i ha' ha'', val b j hb' hb''] at h
  have : i = j := by omega
  subst j
  have := w.hp.pos
  have := w.hq.pos
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < w.p^(d-i)*w.q^i) eq

theorem finite (hv : Valid w d V) (hf : Restricted (M*w.p*w.q) d A) (n : ℕ) :
    countA A n + (#(rest M V A n) + ∑ l ∈ V, #(interval w d n l)) ≤ n := by
  classical
  let T := V.sigma (interval w d n)
  let val (z : ↥T) (t : ℕ) := base w d z.val.2 t * z.val.1.1
  have pick (z : ↥T) : ∃ i ≤ d, val z i ∉ A := by
    obtain ⟨hl,ha⟩ := mem_sigma.mp z.property
    obtain ⟨i,hi,hm⟩ := hf _ _ _
      (mul_pos (bounds hv hl ha).1 (hv.good _ hl).1) w.hp.pos w.lt
      (fun _ _ h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h M) _)
      (fun _ _ h => dvd_mul_of_dvd_right h _)
    exact ⟨i,hi,by simpa only [val,base,mul_assoc] using hm⟩
  choose f hi hm using pick
  have mem (z : ↥T) : val z (f z) ∈ holes A n \ rest M V A n := by
    obtain ⟨hl,ha⟩ := mem_sigma.mp z.property
    obtain ⟨hp,hc,lo,up⟩ := term hv hl ha (hi z)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos hp (hv.good _ hl).1,up⟩,hm z⟩,
      fun h => (mem_filter.mp h).2 ⟨_,_,hl,hp,hc,lo,rfl⟩⟩
  let g : ↥T → ↥(holes A n \ rest M V A n) := fun z => ⟨_,mem z⟩
  have inj : Function.Injective g := by
    intro u v e
    have eq : val u (f u) = val v (f v) := congrArg Subtype.val e
    obtain ⟨lu,hu⟩ := mem_sigma.mp u.property
    obtain ⟨lv,hv'⟩ := mem_sigma.mp v.property
    obtain ⟨p,q⟩ := separate hv lu lv hu hv' (hi u) (hi v) eq
    exact Subtype.ext (Sigma.ext p (heq_of_eq q))
  have h : #T ≤ #(holes A n \ rest M V A n) := by
    simpa using Fintype.card_le_of_injective g inj
  have sub : rest M V A n ⊆ holes A n := filter_subset _ _
  rw [card_sdiff_of_subset sub, show T = V.sigma (interval w d n) from rfl, card_sigma] at h
  have := card_le_card sub
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not,Nat.card_Ioc,Nat.sub_zero]
  omega

theorem gain_limit (hm : 0 < M) (hv : Valid w d V) :
    Tendsto (fun n : ℕ => ((∑ l ∈ V, #(interval w d n l) : ℕ) : ℝ) / n)
      atTop (𝓝 (∑ l ∈ V, gain w d l)) := by
  have hy : Tendsto (fun n : ℕ => ∑ l ∈ V, (#(interval w d n l) : ℝ) / n)
      atTop (𝓝 (∑ l ∈ V, gain w d l)) := by
    apply tendsto_finsetSum
    intro l hl
    obtain ⟨hp,_,le⟩ := hv.good l hl
    simpa only [interval,gain,pow_one] using Density.massLimit (M*w.p) 1 _ _
      (mul_pos hm w.hp.pos) (mul_pos (pow_pos w.hq.pos d) hp) le
  simpa only [Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul] using hy

theorem boost (hm : 0 < M) (hv : Valid w d V) (hf : GPFree A (d+1))
    {cost : ℕ → ℕ} {c : ℝ} (hc : ∀ n, cost n ≤ #(rest M V A n))
    (ht : Tendsto (fun n : ℕ => (cost n : ℝ) / n) atTop (𝓝 c)) :
    upperDensity A ≤ 1 - (c + ∑ l ∈ V, gain w d l) := by
  have hy := gain_limit hm hv
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.add hy)
  rw [← h.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) h.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_sub_iff_add_le, ← add_div, ← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (Nat.add_le_add_left (Nat.add_le_add_right (hc n) _) _).trans (finite hv (restrict _ hf) n)

end MasterThesis.Simplex.Across
