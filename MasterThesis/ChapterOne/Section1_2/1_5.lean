module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ChapterOne.Section1_2.«1_6»
public import ChapterOne.Section1_2.«1_7»
public import ChapterOne.Section1_2.«1_8»
public import ChapterOne.Section1_2.«1_9»
public import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace MasterThesis
open Real Finset


-- Each floor difference in Legendre's formula is at most one.
private lemma centralExponent (n p : ℕ) (hn : 1 ≤ n) (hp : p.Prime) :
    n.centralBinom.factorization p ≤ Nat.log p (2*n) := by
  let b := Nat.log p (2*n)
  have hb : 2*n < p^(b+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have hle : n ≤ 2*n := by omega
  have eq := Nat.choose_mul_factorial_mul_factorial hle
  rw [show 2*n-n = n by omega] at eq
  have hc := (Nat.choose_pos hle).ne'
  have hf := Nat.factorial_ne_zero n
  have h := lemma_1_8 (2*n) p (by omega) hp b hb
  rw [← eq, Nat.factorization_mul (mul_ne_zero hc hf) hf, Nat.factorization_mul hc hf,
    Finsupp.add_apply, Finsupp.add_apply, lemma_1_8 n p hn hp b (by omega)] at h
  have hs : (∑ k ∈ Icc 1 b, 2*n / p^k) ≤
      ∑ k ∈ Icc 1 b, (n / p^k + n / p^k + 1) := by
    apply sum_le_sum
    intro k _
    have hd := pow_pos hp.pos k
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd]
    nlinarith [Nat.lt_mul_div_succ n hd]
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hs
  change ((2*n).choose n).factorization p ≤ b
  omega

-- A prime at most sqrt(2n) contributes at most 2n ≤ n*p.
-- Charge p to the primorial, leaving at most n per small prime.
private lemma centralProduct (n : ℕ) (hn : 7 ≤ n) :
    n.centralBinom ≤ n ^ (2*n).sqrt * primorial (2*n/3) *
      ∏ p ∈ (Ioc n (2*n)).filter Nat.Prime, p := by
  let S := (range (2*n+1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have he : ∏ p ∈ S, f p = n.centralBinom := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    apply prod_filter_of_ne
    intro p _ h
    by_contra np
    exact h (by simp [f, Nat.factorization_eq_zero_of_not_prime _ np])
  have hsmall : (2*n).sqrt ≤ 2*n/3 := by
    have := Nat.sqrt_le (2*n)
    by_contra! bad
    have hh : 2*n ≤ 3*(2*n).sqrt + 2 := by omega
    have ha : 5 ≤ (2*n).sqrt := by omega
    nlinarith
  let T := S.filter (fun p => p ≤ 2*n/3)
  let U := S.filter (fun p => n < p)
  have ht : T = (range (2*n/3+1)).filter Nat.Prime := by
    ext p
    by_cases hpr : p.Prime <;> simp [T, S, hpr]
    omega
  have hu : U = (Ioc n (2*n)).filter Nat.Prime := by
    ext p
    by_cases hpr : p.Prime <;> simp [U, S, hpr]
    omega
  have card : (S.filter (fun p => p ≤ (2*n).sqrt)).card ≤ (2*n).sqrt := by
    apply le_trans (b := (Icc 1 (2*n).sqrt).card)
    · apply card_le_card
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(mem_filter.mp h1).2.one_lt.le,h2⟩
    simp [Nat.card_Icc]
  rw [← he, ← hu]
  change _ ≤ _ * (∏ p ∈ (range (2*n/3+1)).filter Nat.Prime, p) * _
  rw [← ht]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < n) card)))
  rw [← prod_const]
  unfold T U
  rw [prod_filter (s := S), prod_filter (s := S), prod_filter (s := S), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod
  intro p h
  have hp := (mem_filter.mp h).2
  have hp2 := hp.two_le
  have hex := centralExponent n p (by omega) hp
  by_cases small : p ≤ (2*n).sqrt
  · rw [ite_eq_left small, ite_eq_left (small.trans hsmall), ite_eq_right (by omega : ¬n < p), mul_one]
    exact (Nat.pow_le_pow_right hp.pos hex).trans
      ((Nat.pow_log_le_self p (by omega : 2*n ≠ 0)).trans (by nlinarith))
  rw [ite_eq_right small, one_mul]
  have h1 : f p ≤ p := by
    have hl := Nat.log_lt_of_lt_pow (by omega : 2*n ≠ 0) (Nat.sqrt_lt'.mp (lt_of_not_ge small))
    exact (Nat.pow_le_pow_right hp.pos (by omega : n.centralBinom.factorization p ≤ 1)).trans (pow_one p).le
  split_ifs with a b b
  · omega
  · simpa using h1
  · simpa using h1
  · have hv : n.centralBinom.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (lemma_1_7 n p (by omega) hp (by omega) (by omega))
    simp [f, hv]

/-- The product estimate immediately before taking logarithms on p. 5. -/
theorem lemma_1_5_product (n : ℕ) (hn : 7 ≤ n) :
    (4 : ℝ) ^ ((n : ℝ) / 3) / (2 * √(n : ℝ)) <
      (n : ℝ) ^ √(2 * (n : ℝ)) *
        ∏ p ∈ (Ioc n (2*n)).filter Nat.Prime, (p : ℝ) := by
  let s := (Ioc n (2*n)).filter Nat.Prime
  let z := ∏ p ∈ s, (p : ℝ)
  have hz : 0 < z := prod_pos fun p h => by exact_mod_cast (mem_filter.mp h).2.pos
  have nx : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have np : 0 < (n : ℝ) := by linarith
  have hs : (↑(2*n).sqrt : ℝ) ≤ √(2 * (n : ℝ)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le (2*n)
  have hd : (↑(2*n/3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    exact_mod_cast (show 2*n/3*3 ≤ 2*n by omega)
  have ht : (primorial (2*n/3) : ℝ) < (4 : ℝ) ^ (2 * (n : ℝ) / 3) := by
    refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hd)
    rw [Real.rpow_natCast]
    exact_mod_cast (show primorial (2*n/3) < 4^(2*n/3) from lemma_1_6 _ (by omega))
  have ha : (n : ℝ) ^ (2*n).sqrt ≤ (n : ℝ) ^ √(2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le nx hs
  have hc : ((2*n).choose n : ℝ) ≤ (n : ℝ) ^ (2*n).sqrt * primorial (2*n/3) * z := by
    unfold z s
    rw [← Nat.cast_prod]
    exact_mod_cast centralProduct n hn
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (4 : ℝ) ^ (2 * (n : ℝ) / 3) by positivity)
  rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      show (n : ℝ)/3 + 2*n/3 = n by ring, Real.rpow_natCast, mul_right_comm _ z]
  have hmul := (mul_le_mul_of_nonneg_right ha
    (by positivity : (0 : ℝ) ≤ primorial (2*n/3))).trans_lt
      (mul_lt_mul_of_pos_left ht (by positivity))
  exact (lemma_1_9 n (by omega)).trans_lt (hc.trans_lt (mul_lt_mul_of_pos_right hmul hz))

/-- The numerical step on p. 6, with the positive denominator cleared. -/
theorem lemma_1_5_threshold (x : ℝ) (hx : 371 ≤ x) :
    3 * log (2 * x) <
      2 * x * log 2 - 3 * log (2 * √x) - 3 * √(2 * x) * log x := by
  have xp : 0 < x := by linarith
  have h2 : 2 / 3 < log 2 := by linarith [Real.log_two_gt_d9]
  have lp : 0 < log 2 := by linarith
  -- Exact integer comparison instead of rounding log 371.
  have h371 : log 371 < 239 / 28 * log 2 := by
    have h := log_lt_log (by positivity) (show (371 : ℝ)^28 < 2^239 by norm_num)
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith
  let t := √(x / 371)
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith)
  have tp : 0 < t := by linarith
  have xt : x = 371 * t ^ 2 := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hl : log x ≤ (239 / 28 + 3 * (t - 1)) * log 2 := by
    rw [xt, log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    nlinarith [log_le_sub_one_of_pos tp, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h2.le)]
  have hr : √(2 * x) ≤ 681 / 25 * t := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg t]⟩
  have bound : (9 + 6 * √(2 * x)) * log x < (4 * x - 12) * log 2 := by
    calc
      _ ≤ (9 + 6 * (681 / 25 * t)) * ((239 / 28 + 3 * (t - 1)) * log 2) :=
        mul_le_mul (by linarith) hl (log_nonneg (by linarith)) (by positivity)
      _ < _ := by
        rw [← mul_assoc]
        apply mul_lt_mul_of_pos_right _ lp
        nlinarith [sq_nonneg (t - 1)]
  rw [log_mul (by norm_num) xp.ne', log_mul (by norm_num) (by positivity), log_sqrt xp.le]
  linarith

private noncomputable def g (z : ℝ) := log z / z

private lemma g_decreases {a b : ℝ} (ha : 4 ≤ a) (hab : a < b) : g b < g a := by
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have hl : 1 < log a := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 * 2) (show 2 * 2 ≤ a by linarith)
    rw [log_mul (by norm_num) (by norm_num)] at h
    linarith [Real.log_two_gt_d9]
  have h := log_le_sub_one_of_pos (div_pos bp ap)
  rw [log_div bp.ne' ap.ne'] at h
  have h' := (le_div_iff₀ ap).mp (show log b - log a + 1 ≤ b / a by linarith)
  exact (div_lt_div_iff₀ bp ap).mpr (by nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hl)])

noncomputable def primeCountBound (x : ℝ) :=
  (2 * x * log 2 - 3 * log (2 * √x) - 3 * √(2 * x) * log x) / (3 * log (2 * x))

private noncomputable def scaledNumerator (x : ℝ) :=
  2 * log 2 - 6 * g (4 * x) - 6 * √2 * g (√x)

private lemma bound_ratio (x : ℝ) (hx : 0 < x) (hx1 : 1 < 2 * x) :
    primeCountBound x = scaledNumerator x / (6 * g (2 * x)) := by
  have ht := log_pos hx1
  unfold primeCountBound scaledNumerator g
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : √x ≠ 0),
      log_mul (by norm_num : (4 : ℝ) ≠ 0) hx.ne', log_sqrt hx.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  rw [h4]
  field_simp
  linarith [congrArg (fun z : ℝ => z * log x * √2) (Real.sq_sqrt hx.le)]

private lemma scaledNumerator_mono : StrictMonoOn scaledNumerator (Set.Ici 371) := by
  intro x hx y _ hxy
  change 371 ≤ x at hx
  have xp : 0 < x := by linarith
  have h1 := g_decreases (a := 4 * x) (b := 4 * y) (by linarith) (by linarith)
  have h2 := g_decreases (a := √x) (b := √y)
    ((Real.le_sqrt (by norm_num) xp.le).mpr (by linarith)) (Real.sqrt_lt_sqrt xp.le hxy)
  unfold scaledNumerator
  exact sub_lt_sub (by linarith) (mul_lt_mul_of_pos_left h2 (by positivity))

/-- Strict monotonicity of the lower bound on p. 5. -/
theorem primeCountBound_strictMono : StrictMonoOn primeCountBound (Set.Ici 371) := by
  intro x hx y hy hxy
  change 371 ≤ x at hx
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have base : 0 < scaledNumerator 371 := by
    have hd := log_pos (show (1 : ℝ) < 2 * 371 by norm_num)
    have h : 1 < primeCountBound 371 :=
      (one_lt_div (show (0 : ℝ) < 3 * log (2 * 371) by positivity)).mpr
        (lemma_1_5_threshold 371 le_rfl)
    rw [bound_ratio 371 (by norm_num) (by norm_num)] at h
    have hg : 0 < 6 * g (2 * 371) := by unfold g; positivity
    exact hg.trans ((one_lt_div hg).mp h)
  have hpos := base.trans_le (scaledNumerator_mono.monotoneOn (show (371 : ℝ) ∈ Set.Ici 371 from le_rfl) hx hx)
  have hnum := scaledNumerator_mono hx hy hxy
  have hden := g_decreases (a := 2 * x) (b := 2 * y) (by linarith) (by linarith)
  have hd : 0 < 6 * g (2 * y) := by
    unfold g
    have := log_pos (show 1 < 2 * y by linarith)
    positivity
  rw [bound_ratio x xp (by linarith), bound_ratio y yp (by linarith)]
  exact (div_lt_div_iff₀ (by linarith) hd).mpr
    (mul_lt_mul_of_pos_right hnum hd |>.trans
      (mul_lt_mul_of_pos_left (by linarith) (hpos.trans hnum)))

/-- From the product estimate on p. 5 to at least two primes in (n,2n]. -/
theorem lemma_1_5_log_step (n : ℕ) (hn : 371 ≤ n)
    (h : (4 : ℝ) ^ ((n : ℝ) / 3) / (2 * √(n : ℝ)) <
      (n : ℝ) ^ √(2 * (n : ℝ)) *
        ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)) :
    1 < ((Ioc n (2 * n)).filter Nat.Prime).card := by
  let s := (Ioc n (2 * n)).filter Nat.Prime
  have hx : (371 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hp (p : ℕ) (h : p ∈ s) : 0 < (p : ℝ) := by
    exact_mod_cast (mem_filter.mp h).2.pos
  have hlog := log_lt_log (by positivity) h
  rw [log_div (by positivity) (by positivity), log_rpow (by norm_num),
      log_mul (by positivity) (prod_pos hp).ne', log_rpow hn0,
      log_prod (fun p h => (hp p h).ne')] at hlog
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  rw [h4] at hlog
  have upper : (∑ p ∈ s, log (p : ℝ)) ≤ (s.card : ℝ) * log (2 * n) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p h
    apply log_le_log (hp p h)
    exact_mod_cast (mem_Ioc.mp (mem_filter.mp h).1).2
  have pos : 0 < log (2 * (n : ℝ)) := log_pos (by linarith)
  change 1 < s.card
  by_contra! hc
  have hc' : (s.card : ℝ) ≤ 1 := by exact_mod_cast hc
  have hh := upper.trans (mul_le_of_le_one_left pos.le hc')
  unfold s at hh
  linarith [lemma_1_5_threshold n hx]

/-- The finite check on p. 6 starts at p₄ = 7.
Each pair covers all n from the preceding lower endpoint to its first prime. -/
theorem lemma_1_5_small (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 370) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q < 2 * n := by
  by_cases h11 : n < 11
  · exact ⟨11, 13, by norm_num, by norm_num, by omega, by decide, by omega⟩
  by_cases h17 : n < 17
  · exact ⟨17, 19, by norm_num, by norm_num, by omega, by decide, by omega⟩
  by_cases h29 : n < 29
  · exact ⟨29, 31, by norm_num, by norm_num, by omega, by decide, by omega⟩
  by_cases h47 : n < 47
  · exact ⟨47, 53, by norm_num, by norm_num, by omega, by decide, by omega⟩
  by_cases h83 : n < 83
  · exact ⟨83, 89, by norm_num, by norm_num, by omega, by decide, by omega⟩
  by_cases h157 : n < 157
  · exact ⟨157, 163, by norm_num, by norm_num, by omega, by decide, by omega⟩
  by_cases h311 : n < 311
  · exact ⟨311, 313, by norm_num, by norm_num, by omega, by decide, by omega⟩
  exact ⟨617, 619, by norm_num, by norm_num, by omega, by decide, by omega⟩

/-- There are two distinct primes strictly between n and 2n for every n ≥ 7. -/
theorem lemma_1_5_interval (n : ℕ) (hn : 7 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q < 2*n := by
  by_cases small : n ≤ 370
  · exact lemma_1_5_small n hn small
  have hc := lemma_1_5_log_step n (by omega) (lemma_1_5_product n hn)
  obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.mp hc
  have inside (r : ℕ) (hr : r ∈ (Ioc n (2*n)).filter Nat.Prime) :
      r.Prime ∧ n < r ∧ r < 2*n := by
    obtain ⟨hi,pr⟩ := mem_filter.mp hr
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
    refine ⟨pr,lo,hi.lt_of_ne ?_⟩
    intro he
    subst r
    have := pr.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 n)
    omega
  obtain ⟨pp,lp,up⟩ := inside p hp
  obtain ⟨pq,lq,uq⟩ := inside q hq
  exact hne.lt_or_gt.elim (fun h => ⟨p,q,pp,pq,lp,h,uq⟩) (fun h => ⟨q,p,pq,pp,lq,h,up⟩)

/-- Lemma 1.5, with one-based indexing as in the thesis. -/
theorem lemma_1_5 (n : ℕ) (hn : 4 ≤ n) :
    Nat.nth Nat.Prime (n + 2 - 1) < 2 * Nat.nth Nat.Prime (n - 1) := by
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h7 : 7 ≤ Nat.nth Nat.Prime (n - 1) := by
    rw [← Nat.nth_prime_three_eq_seven]
    exact mono.monotone (by omega)
  obtain ⟨p,q,hp,hq,lo,mid,hi⟩ := lemma_1_5_interval _ h7
  have i : n - 1 < Nat.count Nat.Prime p := mono.lt_iff_lt.mp (by rwa [Nat.nth_count hp])
  have j : Nat.count Nat.Prime p < Nat.count Nat.Prime q :=
    mono.lt_iff_lt.mp (by rwa [Nat.nth_count hp, Nat.nth_count hq])
  have k := mono.monotone (show n + 2 - 1 ≤ Nat.count Nat.Prime q by omega)
  rw [Nat.nth_count hq] at k
  exact k.trans_lt hi

end MasterThesis
