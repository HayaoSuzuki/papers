module
public import ChapterOne.Simplex.Chains.Schedule
public import ChapterOne.Simplex.DensityGlue
public import ChapterOne.Smooth.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate the alternating row formula using two natural-number sums.
Round down positive terms, round up subtracted terms. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains
open Finset Density Across

def scale : ℕ := 10^15

def coin (m phi a b : ℕ) : ℕ :=
  phi * (max a b - a) * scale / (m * a * max a b)

lemma coin_spec {m phi a b : ℕ} (hm : 0 < m) (ha : 0 < a) (e : m.totient = phi) :
    (coin m phi a b : ℝ) ≤ mass m 1 a (max a b)*scale ∧
    mass m 1 a (max a b)*scale ≤ (coin m phi a b : ℝ)+1 := by
  let u := max a b
  have hu : a ≤ u := le_max_left _ _
  have pu := ha.trans_le hu
  have h : ((phi * (u-a) * scale : ℕ) : ℝ) / ((m*a*u : ℕ) : ℝ) =
      mass m 1 a u * scale := by
    rw [mass,weight,e,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hu,Nat.cast_mul,Nat.cast_mul,
      pow_one,pow_one]
    field_simp
  change (coin m phi a b : ℝ) ≤ mass m 1 a u*scale ∧
    mass m 1 a u*scale ≤ (coin m phi a b : ℝ)+1
  rw [← h, le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  unfold coin
  have up : phi*(u-a)*scale < (phi*(u-a)*scale / (m*a*u) + 1)*(m*a*u) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  exact ⟨by exact_mod_cast Nat.div_mul_le_self (phi*(u-a)*scale) (m*a*u),
    by exact_mod_cast up.le⟩

variable {K M d T : ℕ} {R : Fin K → Ratio} {V : Labels} {F : Fin K → ℕ}

def amount (R : Fin K → Ratio) (F : Fin K → ℕ) (d e : ℕ) (z : Fin K × Label × ℕ) :=
  let r := R z.1
  let j := (d+1)*z.2.2 + e
  coin r.m (F z.1) (r.q^d*z.2.1.1*r.q^j) (r.p^d*z.2.1.2*r.p^j)

def total (R : Fin K → Ratio) (F : Fin K → ℕ) (d : ℕ) (V : Labels) (T e : ℕ) :=
  ∑ z ∈ indexSet K V T, (amount R F d e z + e)

def credit (R : Fin K → Ratio) (F : Fin K → ℕ) (d : ℕ) (V : Labels) (T : ℕ) : ℝ :=
  ((total R F d V T 0 : ℝ) - total R F d V T 1) / scale

lemma rounded (hs : Schedule M R) (he : ∀ i, (R i).m.totient = F i)
    (hv : Points M d V) (T : ℕ) :
    credit R F d V T ≤ ∑ z ∈ indexSet K V T, pay R d z := by
  rw [credit,div_le_iff₀ (by norm_num [scale] : (0:ℝ) < scale),total,total,
    Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,sum_mul]
  apply sum_le_sum
  intro z hz
  have hl := (mem_product.mp (mem_product.mp hz).2).1
  have hr := hs.sound z.1
  have hq := hr.hp.trans hr.lt
  have hp := (pos hr hv hl).1
  have h (e : ℕ) :
      let r := R z.1
      let j := (d+1)*z.2.2 + e
      let x := volume r (r.q^d*z.2.1.1) (r.p^d*z.2.1.2) j * scale
      (amount R F d e z : ℝ) ≤ x ∧ x ≤ (amount R F d e z : ℝ) + 1 :=
    coin_spec hr.hm (mul_pos hp (pow_pos hq _)) (he z.1)
  simp only [Nat.add_zero,Nat.cast_add,Nat.cast_one,pay,price,sub_mul]
  exact sub_le_sub (h 0).1 (h 1).2

lemma triples_available_of {l : List ℕ} (ok : SmoothProof.Valid (210^16) l)
    (pos : ∀ t ∈ l, 0 < t) {A : Set ℕ} (hv : Points 210 2 V) (hf : GPFree A 3) (n : ℕ) :
    SmoothProof.total n l ≤ #(rest 210 V A n) := by
  classical
  have hb := SmoothProof.block_bound_of ok hf n
  rw [SmoothProof.interchange pos] at hb
  refine hb.trans (card_le_card ?_)
  intro z hz
  obtain ⟨hh,hn⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hh,?_⟩
  rintro ⟨b,l,hl,pb,cb,lo,rfl⟩
  apply hn
  refine ⟨b,l.1,pb,cb,(hv.good _ hl).2.2,rfl,?_⟩
  intro x y z hx xy yz eq hz
  let u : ℕ → ℕ := fun i => if i = 0 then x else if i = 1 then y else z
  obtain ⟨a,q,r,ha,hq,hr,_,he⟩ := ratio_form (by decide : 1 ≤ 2) (u := u)
    (c := (y : ℝ)/x) ((one_lt_div (by positivity)).mpr (by exact_mod_cast xy)) hx (by
      intro j hj
      have e : (x:ℝ)*z = y*y := by exact_mod_cast eq
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · simp [u,div_mul_cancel₀ _ (by positivity : (x:ℝ) ≠ 0)]
      · norm_num [u]
        field_simp
        linarith only [e])
  have top : z = a*r^2 := by simpa [u] using he 2 le_rfl
  have lt := (Nat.div_lt_iff_lt_mul pb).mpr lo
  have ne (i : ℕ) (hi : i ≤ 2) : l.1 ≠ u i := by
    intro e
    have le := hv.quiet l hl a q r i ha hq hr hi ((he i hi).symm.trans e.symm)
    omega
  exact ⟨ne 0 (by decide),ne 1 (by decide),ne 2 le_rfl⟩

lemma triples_available {A : Set ℕ} (hv : Points 210 2 V) (hf : GPFree A 3) (n : ℕ) :
    SmoothProof.total n SmoothProof.seven ≤ #(rest 210 V A n) :=
  triples_available_of SmoothProof.valid_seven SmoothProof.positive_steps hv hf n

theorem uniform {k : ℕ} (hk : 0 < k) {b : ℝ}
    (h : ∀ {A : Set ℕ}, GPFree A k → upperDensity A ≤ b) : alpha k ≤ b := by
  refine csSup_le ?_ ?_
  · refine ⟨upperDensity ∅, ∅, ?_, rfl⟩
    intro _ _ _ _ _
    exact ⟨0, hk, by simp⟩
  · rintro _ ⟨A,ha,rfl⟩
    exact h ha

-- Fix the precision of the block term independently of the other triple estimates.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem block_loss :
    (99451299586354 : ℝ) / 10^14 * (8/35) ≤ SmoothProof.loss SmoothProof.seven := by
  let units (l : List ℕ) := (l.map fun t => 10^14 / t).sum
  have lower (l : List ℕ) (hl : ∀ t ∈ l, 0 < t) :
      (units l : ℝ) / 10^14 * (8/35) ≤ SmoothProof.loss l := by
    induction l with
    | nil => simp [SmoothProof.loss,units]
    | cons t l ih =>
      have ht := hl t (by simp)
      have h : ((10^14 / t : ℕ) : ℝ) * t ≤ 10^14 := by
        exact_mod_cast Nat.div_mul_le_self (10^14) t
      have hw : weight 210 = 8/35 := by norm_num [weight,SmoothProof.phi210]
      rw [show units (t::l) = 10^14 / t + units l by simp [units],
        show SmoothProof.loss (t::l) = weight 210 / t + SmoothProof.loss l by simp [SmoothProof.loss],
        Nat.cast_add,add_div,add_mul,hw]
      apply add_le_add _ (ih (fun x hx => hl x (by simp [hx])))
      field_simp
      nlinarith
  have h := lower _ SmoothProof.positive_steps
  have e : units SmoothProof.seven = 99451299586354 := by unfold units; decide +kernel
  rw [e] at h
  exact_mod_cast h

theorem triples_bound (hs : Schedule 210 R) (he : ∀ i, (R i).m.totient = F i)
    (hv : Points 210 2 V) (T : ℕ) :
    alpha 3 ≤ 1 - ((99451299586354 : ℝ) / 10^14 * (8/35)
      + credit R F 2 V T) := by
  apply uniform (by decide)
  intro A hf
  refine (boost hs (by decide) hv hf (triples_available hv hf)
    (SmoothProof.total_limit _ SmoothProof.positive_steps) T).trans ?_
  exact sub_le_sub_left (add_le_add block_loss
    (rounded hs he hv T)) _

theorem table_bound {ts : List ℕ} (hs : Schedule 6 R) (he : ∀ i, (R i).m.totient = F i)
    (hd : 0 < d) (hv : Points 6 d V) (ht : Numeric.Table (d+1) 0 ts) (T : ℕ) :
    alpha (d+1) ≤ 1 - (Numeric.mass ts + credit R F d V T) := by
  apply uniform (by omega)
  intro A hf
  have h := available hd hf ht hv.quiet (fun l hl => ⟨16,(hv.good l hl).2.2⟩)
  exact (boost hs hd hv hf h ht.limit T).trans
    (sub_le_sub_left (add_le_add le_rfl (rounded hs he hv T)) _)

end MasterThesis.Simplex.Chains
