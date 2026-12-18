module
public import ChapterOne.Simplex.Basic
public import ChapterOne.Section1_3.«1_4».Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Filter Topology Density

/-- The ratio of the two scales that determine the first dyadic threshold. -/
def rho (d B : ℕ) : ℝ := 3^d / (2^d * 3^B)

def defect (d B : ℕ) : ℝ := 1 / 2^(d+1) + min (rho d B) (4 - rho d B) / 6 / 3^d

/-- Removing multiples of `p` from the seeds for `r` produces the seeds for `r*p`. -/
private lemma seed_step {r p : ℕ} (hp : p.Prime) (hr : r.Coprime p) (n : ℕ) :
    #(seeds (r*p) 0 n) + #(seeds r 0 (n/p)) = #(seeds r 0 n) := by
  have keep : seeds (r*p) 0 n = (seeds r 0 n).filter (Nat.Coprime p) := by
    ext x
    simp [seeds, Nat.coprime_mul_iff_left, and_assoc]
  have drop : #(seeds r 0 (n/p)) =
      #((seeds r 0 n).filter fun x => ¬ p.Coprime x) := by
    apply card_bij (fun a _ => a*p)
    · intro a ha
      obtain ⟨hi, hc⟩ := mem_filter.mp ha
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨Nat.mul_pos hl hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp hu⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hc, hr⟩⟩,
        fun h => hp.coprime_iff_not_dvd.mp h (dvd_mul_left p a)⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hp.pos hab
    · intro b hb
      obtain ⟨hb, h⟩ := mem_filter.mp hb
      obtain ⟨a,rfl⟩ := of_not_not (mt hp.coprime_iff_not_dvd.mpr h)
      obtain ⟨hi, hc⟩ := mem_filter.mp hb
      rw [mul_comm] at hi hc
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
      exact ⟨a, mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.mul_pos_iff_of_pos_right hp.pos).mp hl,
        (Nat.le_div_iff_mul_le hp.pos).mpr hu⟩, (Nat.coprime_mul_iff_right.mp hc).1⟩,
        mul_comm _ _⟩
  rw [keep, drop, card_filter_add_card_filter_not]

/-- Each threshold contributes the seeds up to the corresponding quotient. -/
lemma threshold_count (r N a : ℕ) (ha : 0 < a) :
    #((seeds r 0 N).filter fun u => a ≤ N/u) = #(seeds r 0 (N/a)) := by
  apply congrArg Finset.card
  ext u
  simp only [seeds, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h, _⟩, hc⟩, ha'⟩
    exact ⟨⟨h, (Nat.le_div_iff_mul_le ha).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp ha')⟩, hc⟩
  · rintro ⟨⟨h, hu⟩, hc⟩
    exact ⟨⟨⟨h, hu.trans (Nat.div_le_self _ _)⟩, hc⟩, (Nat.le_div_iff_mul_le h).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp hu)⟩

/-- Summing over a geometric progression of thresholds telescopes exactly. -/
private lemma geometric_count {r p : ℕ} (hp : p.Prime) (hr : r.Coprime p)
    (N a L : ℕ) (ha : 0 < a) :
    (∑ u ∈ seeds (r*p) 0 N, #((range L).filter fun i => a*p^i ≤ N/u)) +
      #(seeds r 0 (N/(a*p^L))) = #(seeds r 0 (N/a)) := by
  have hpos := hp.pos
  simp_rw [card_filter (fun i => a*p^i ≤ _)]
  rw [sum_comm]
  simp_rw [← card_filter, threshold_count _ _ _ (Nat.mul_pos ha (pow_pos hpos _))]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, add_assoc, pow_succ, ← mul_assoc, ← Nat.div_div_eq_div_mul N (a*p^L) p,
      seed_step hp hr]
    exact ih

private lemma tail_count (d B N : ℕ) :
    (∑ u ∈ seeds 6 0 N, #((range (N/u)).filter fun i => 2^i*T d B ≤ N/u)) =
      #(seeds 3 0 (N/T d B)) := by
  have ht : 0 < T d B := by unfold T; positivity
  have h := geometric_count Nat.prime_two (by decide : Nat.Coprime 3 2) N (T d B) N ht
  have hlt : N < T d B * 2^N := Nat.lt_two_pow_self.trans_le
    (Nat.le_mul_of_pos_left _ ht)
  rw [Nat.div_eq_of_lt hlt, show seeds 3 0 0 = ∅ by simp [seeds], card_empty, add_zero] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro u _
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range, mul_comm (T d B)]
  exact ⟨fun ⟨hi, hc⟩ => ⟨hi.trans_le (Nat.div_le_self _ _), hc⟩,
    fun ⟨_, hc⟩ => ⟨Nat.lt_two_pow_self.trans_le
      ((Nat.le_mul_of_pos_right _ ht).trans hc), hc⟩⟩

/-- Exact seed count for (2), including the unbounded dyadic tail. -/
theorem packingCount (d B N : ℕ) :
    (∑ u ∈ seeds 6 0 N, F d B (N/u)) + #(seeds 2 0 (N/(2^d*3^(B+1)))) =
      #(seeds 2 0 (N/2^d)) + #(seeds 3 0 (N/T d B)) := by
  simp only [F, sum_add_distrib, tail_count]
  rw [add_right_comm]
  exact congrArg (· + #(seeds 3 0 (N/T d B)))
    (geometric_count Nat.prime_three (by decide : Nat.Coprime 2 3) N (2^d) (B+1)
      (by positivity))

private lemma defect_eq (d B : ℕ) :
    defect d B = weight 2 / (↑(2^d : ℕ) : ℝ) + weight 3 / T d B -
      weight 2 / (↑(2^d*3^(B+1) : ℕ) : ℝ) := by
  have ht : Nat.totient 2 = 1 := by decide
  have hs : Nat.totient 3 = 2 := by decide
  simp only [defect, T, weight, ht, hs, Nat.cast_max]
  push_cast
  simp only [pow_succ]
  rcases le_total ((3:ℝ)^d) (2^d*2*3^B) with h | h
  · have hr : rho d B ≤ 2 := by
      unfold rho
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [min_eq_left (by linarith : rho d B ≤ 4 - rho d B), max_eq_right h]
    unfold rho
    field_simp
    ring
  · have hr : 2 ≤ rho d B := by
      unfold rho
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [min_eq_right (by linarith : 4 - rho d B ≤ rho d B), max_eq_left h]
    unfold rho
    field_simp
    ring

/-- The normalized sum of forced omissions converges to the stated density defect. -/
theorem packingLimit (d B : ℕ) :
    Tendsto (fun N : ℕ => (↑(∑ u ∈ seeds 6 0 N, F d B (N/u)) : ℝ) / N)
      atTop (𝓝 (defect d B)) := by
  rw [defect_eq]
  have h₁ := initialLimit 2 (2^d) (by decide) (by positivity)
  have h₂ := initialLimit 3 (T d B) (by decide) (by unfold T; positivity)
  have h₃ := initialLimit 2 (2^d*3^(B+1)) (by decide) (by positivity)
  apply ((h₁.add h₂).sub h₃).congr'
  filter_upwards with N
  rw [sub_eq_iff_eq_add, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add,
    packingCount]

/-- Transfer any finite packing of size (2) to an upper density bound. -/
theorem defect_le {A : Set ℕ} {d B : ℕ}
    (h : ∀ N, ∑ u ∈ seeds 6 0 N, F d B (N/u) ≤ #(holes A N)) :
    defect d B ≤ 1 - upperDensity A := by
  classical
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (packingLimit d B)
  rw [le_sub_comm, ← hlim.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) hlim.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not, Nat.card_Ioc, Nat.sub_zero]
  have hpack := Nat.add_le_add_left (h n) (countA A n)
  rw [hc] at hpack
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hpack

end MasterThesis.Simplex
