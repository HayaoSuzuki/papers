module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace MasterThesis.CycleEntropy
open Finset Real

variable {ι κ : Type*}

/-- Entropy in nats. The real logarithm convention gives the zero-mass term zero. -/
def entropy (I : Finset ι) (q : ι → ℝ) := ∑ i ∈ I, -(q i * log (q i))

/-- An edge law cannot beat the log of the total available cost. -/
theorem gibbs (I : Finset ι) (q d : ι → ℝ) (norm : ∑ i ∈ I, q i = 1)
    (pos : ∀ i ∈ I, 0 ≤ q i ∧ 0 < d i) :
    entropy I q + ∑ i ∈ I, q i * log (d i) ≤ log (∑ i ∈ I, d i) := by
  let Z := ∑ i ∈ I, d i
  have hZ : 0 < Z := by
    have nonempty : I.Nonempty := by
      by_contra bad
      simp [not_nonempty_iff_eq_empty.mp bad] at norm
    exact sum_pos (fun i hi => (pos i hi).2) nonempty
  have bound (i : ι) (hi : i ∈ I) :
      -(q i * log (q i)) + q i * log (d i) ≤ q i * log Z + (d i / Z - q i) := by
    obtain ⟨hq,hd⟩ := pos i hi
    rcases hq.eq_or_lt with zero|h
    · rw [← zero]
      simpa using (div_nonneg hd.le hZ.le)
    have t := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < d i / (Z*q i) by positivity)) h.le
    rw [log_div hd.ne' (by positivity), log_mul hZ.ne' h.ne', mul_sub (q i) (_ / _),
      show q i * (d i / (Z*q i)) = d i / Z by field_simp] at t
    linarith
  unfold entropy
  rw [← sum_add_distrib]
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, norm]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  change 1 * log Z + (Z/Z - 1) ≤ log Z
  rw [div_self hZ.ne']
  linarith

lemma log_cost {u d : ℝ} (hu : 0 < u) (hd : 0 < d)
    (load : u ≤ d ^ ((7:ℝ)/13)) : 13/7 * log u ≤ log d := by
  have t := log_le_log hu load
  rw [log_rpow hd] at t
  linarith

/-- Exact rescaling formula for an individual vertex load. -/
lemma normalize_term (x S : ℝ) (hs : 0 < S) :
    S * (-(x/S * log (x/S))) = x * log S - x * log x := by
  by_cases z : x = 0
  · simp [z]
  rw [log_div z hs.ne']
  field_simp
  ring

/-- Endpoint entropy, grouping the s_e - 1 internal vertices of each
path. r denotes visit probabilities at the branch vertices. -/
def endpointEntropy (V : Finset κ) (E : Finset ι) (r : κ → ℝ) (u s : ι → ℝ) (S : ℝ) :=
  entropy V (fun v => r v / S) +
  ∑ e ∈ E, (s e - 1) * (-(u e / S * log (u e / S)))

/-- Entropy remaining after paying the log costs, including contributions
of short paths, whose coefficients can be negative. -/
theorem cycle_balance (V : Finset κ) (E : Finset ι)
    (r : κ → ℝ) (u s A : ι → ℝ) {S : ℝ} (hs : 0 < S)
    (mass : (∑ v ∈ V, r v) + ∑ e ∈ E, (s e-1)*u e = S)
    (loads : ∀ e ∈ E, 0 ≤ u e)
    (cost : ∀ e ∈ E, 0 < u e → s e * (13/7 * log (u e)) ≤ A e) :
    2 * entropy V r + ∑ e ∈ E, (2*s e/14-2)*(-(u e*log (u e))) ≤
      S * (2 * endpointEntropy V E r u s S + (∑ e ∈ E, u e / S * A e) - 2*log S) := by
  have left (v : κ) :
      2*(r v*log S) + 2*(-(r v*log (r v))) = 2*S*(-(r v/S * log (r v/S))) := by
    linarith only [normalize_term (r v) S hs]
  have right (e) (he : e ∈ E) :
      2*((s e-1)*u e*log S) + (2*s e/14-2)*(-(u e*log (u e))) ≤
      2*S*((s e-1)*(-(u e/S * log (u e/S)))) + S*(u e/S*A e) := by
    rcases (loads e he).eq_or_lt with z|p
    · simp [← z]
    have eq : S*(u e/S*A e) = u e*A e := by field_simp
    linarith only [eq,mul_le_mul_of_nonneg_left (cost e he p) p.le,
      congrArg (fun y => (s e-1)*y) (normalize_term (u e) S hs)]
  have i := sum_congr (s₁:=V) rfl (fun v _ => left v)
  have j := sum_le_sum right
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← sum_mul] at i
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul] at j
  unfold endpointEntropy entropy
  linarith only [i,j,congrArg (fun y => y*log S) mass]

theorem cycle_certificate (V : Finset κ) (E : Finset ι)
    (r : κ → ℝ) (u s A : ι → ℝ) {S g : ℝ}
    (hg : 0 < g) (length : g ≤ S)
    (mass : (∑ v ∈ V, r v) + ∑ e ∈ E, (s e-1)*u e = S)
    (visits : ∀ v ∈ V, 0 ≤ r v ∧ r v ≤ 1)
    (loads : ∀ e ∈ E, 0 ≤ u e ∧ u e ≤ 1)
    (long : ∀ e ∈ E, 14 ≤ s e)
    (cost : ∀ e ∈ E, 0 < u e → s e * (13/7 * log (u e)) ≤ A e) :
    2*log g ≤ 2 * endpointEntropy V E r u s S + ∑ e ∈ E, u e / S * A e := by
  have hs := hg.trans_le length
  have balance := cycle_balance V E r u s A hs mass (fun e he => (loads e he).1) cost
  have nn : 0 ≤ entropy V r := sum_nonneg fun v hv => by
    obtain ⟨lo,hi⟩ := visits v hv
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos lo (log_nonpos lo hi))
  have nn' : 0 ≤ ∑ e ∈ E, (2*s e/14-2)*(-(u e*log (u e))) := by
    apply sum_nonneg
    intro e he
    obtain ⟨lo,hi⟩ := loads e he
    exact mul_nonneg (by linarith [long e he])
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos lo (log_nonpos lo hi)))
  apply (mul_le_mul_of_nonneg_left (log_le_log hg length) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith only [balance,nn,nn']) hs)

/-- Uniform entropy loss when only some paths are short. -/
lemma entropy_peak {x : ℝ} (hx : 0 ≤ x) : -(x * log x) ≤ exp (-1) := by
  rcases hx.eq_or_lt with z|p
  · simp [← z, (exp_pos (-1)).le]
  have bd := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (exp_pos (-1)) p)) p.le
  rw [log_div (exp_pos _).ne' p.ne', log_exp, mul_sub (x) (_ / _),
    mul_div_cancel₀ _ p.ne'] at bd
  linarith

theorem short_paths (V : Finset κ) (E : Finset ι)
    (r : κ → ℝ) (u s A : ι → ℝ) {S : ℝ}
    (hs : 0 < S)
    (mass : (∑ v ∈ V, r v) + ∑ e ∈ E, (s e-1)*u e = S)
    (visits : ∀ v ∈ V, 0 ≤ r v ∧ r v ≤ 1)
    (loads : ∀ e ∈ E, 0 ≤ u e ∧ u e ≤ 1)
    (cost : ∀ e ∈ E, 0 < u e → s e * (13/7 * log (u e)) ≤ A e) :
    -(2 * exp (-1)) * ∑ e ∈ E, max 0 (1-s e/14) ≤
      S * (2 * endpointEntropy V E r u s S + (∑ e ∈ E, u e / S * A e) - 2*log S) := by
  have h := cycle_balance V E r u s A hs mass (fun e he => (loads e he).1) cost
  have nn : 0 ≤ entropy V r := sum_nonneg fun v hv => by
    obtain ⟨lo,hi⟩ := visits v hv
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos lo (log_nonpos lo hi))
  refine le_trans ?_ h
  apply le_add_of_nonneg_of_le (by linarith : 0 ≤ 2*entropy V r)
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  obtain ⟨lo,hi⟩ := loads e he
  have small := mul_le_mul (le_max_right 0 (1-s e/14)) (entropy_peak lo)
    (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos lo (log_nonpos lo hi))) (le_max_left 0 _)
  linarith only [small]

/-- At equality a positive internal load must be one. -/
lemma rigid_load {u : ℝ} (lo : 0 < u) (hi : u ≤ 1)
    (tight : u ≤ (u^2) ^ ((7:ℝ)/13)) : u = 1 := by
  have t := log_cost lo (by positivity : 0 < u^2) tight
  rw [log_pow,Nat.cast_ofNat] at t
  exact hi.antisymm ((log_le_log_iff zero_lt_one lo).mp (by rw [log_one]; linarith))

/-- The random endpoint identity, tested against any vertex function. -/
def Endpoint (V : Finset κ) (E : Finset ι) (l r : ι → κ) (f : ι → ℝ) (m : κ → ℝ) :=
  ∀ a : κ → ℝ, ∑ e ∈ E, f e * (a (l e) + a (r e)) = 2 * ∑ v ∈ V, m v * a v

/-- If the minimum monochromatic weight is B, use prices x_i x_j / B.
Any edge law with the entropy certificate then gives the sharp bound. -/
theorem weighted_bound (V : Finset κ) (E : Finset ι) (l r : ι → κ)
    (x m : κ → ℝ) (f : ι → ℝ) {B g : ℝ}
    (hb : 0 < B) (hg : 0 < g) (pos : ∀ v, 0 < x v)
    (weights : ∑ v ∈ V, x v = 1)
    (mass : ∑ v ∈ V, m v = 1) (pm : ∀ v ∈ V, 0 ≤ m v)
    (edge : ∑ e ∈ E, f e = 1) (ends : Endpoint V E l r f m)
    (cert : 2 * log g ≤ 2 * entropy V m +
      ∑ e ∈ E, f e * log (x (l e) * x (r e) / B)) :
    B * g^2 ≤ 1 := by
  have kl := gibbs V m x mass (fun i hi => ⟨pm i hi,pos i⟩)
  rw [weights,log_one] at kl
  have eq (i : ι) : f i * log (x (l i) * x (r i) / B) =
      f i * (log (x (l i)) + log (x (r i))) - f i * log B := by
    rw [log_div (mul_pos (pos _) (pos _)).ne' hb.ne',log_mul (pos _).ne' (pos _).ne',mul_sub]
  simp_rw [eq] at cert
  rw [sum_sub_distrib,ends (fun v => log (x v)),← sum_mul,edge] at cert
  apply (log_le_log_iff (by positivity : 0 < B*g^2) zero_lt_one).mp
  rw [log_mul hb.ne' (by positivity),log_pow,log_one,Nat.cast_ofNat]
  linarith

/-- Adding the log-price bounds on a single path. -/
lemma path_prices (I : Finset ι) (d : ι → ℝ) {u : ℝ}
    (pos : ∀ j ∈ I, 0 < d j) (load : ∀ j ∈ I, u ≤ d j ^ ((7:ℝ)/13))
    (hu : 0 < u) :
    (I.card:ℝ) * (13/7 * log u) ≤ ∑ j ∈ I, log (d j) := by
  simpa [nsmul_eq_mul] using sum_le_sum (s:=I) (fun j hj => log_cost hu (pos j hj) (load j hj))

/-- On a split cycle both loads are bounded by p, where p^b = 1/2.
The entropy test without the unused capacity is strictly too strong. -/
theorem split_cycle {a p b : ℝ} (hb : 1 < b)
    (hp : 1/2 < p) (lt : p < 1) (price : b * log p = -log 2)
    (left : a ≤ p) (right : 1-a ≤ p) :
    log 2 < b * (-(a*log a) - (1-a)*log (1-a)) := by
  have ha : 0 < a := by linarith
  have hc : 0 < 1-a := by linarith
  have l := mul_le_mul_of_nonneg_left (log_le_log ha left) ha.le
  have r := mul_le_mul_of_nonneg_left (log_le_log hc right) hc.le
  have gap : log p > a*log a + (1-a)*log (1-a) := by
    rcases left.eq_or_lt with eq|small
    · have s := mul_lt_mul_of_pos_left (log_lt_log hc (by linarith : 1-a < p)) hc
      linarith only [s,l]
    · have s := mul_lt_mul_of_pos_left (log_lt_log ha small) ha
      linarith only [s,r]
  linarith only [price,mul_lt_mul_of_pos_left gap (by linarith : 0 < b)]

/-- Restoring the log of unused capacity exactly accounts for the deficit. -/
lemma split_slack {a p b : ℝ} (ha : 0 < a) (hc : a < 1) (hp : 0 < p)
    (price : b * log p = -log 2) :
    b * (a * log (p/a) + (1-a)*log (p/(1-a))) =
      b * (-(a*log a) - (1-a)*log (1-a)) - log 2 := by
  rw [log_div hp.ne' ha.ne',log_div hp.ne' (sub_pos.mpr hc).ne']
  linarith only [price]

end MasterThesis.CycleEntropy
