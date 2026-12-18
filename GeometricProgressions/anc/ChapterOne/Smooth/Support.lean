module
public import ChapterOne.Simplex.AcrossExtension
import ChapterOne.Section1_2.«1_5»
import Mathlib.Tactic.Positivity

/-! Consequences of the multiplier theorem for the single label (1, 2^d). -/
@[expose] public section
noncomputable section
namespace MasterThesis.PrimeSupport
open Finset Filter Topology Density Simplex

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

lemma free_augment (hf : GPFree A (d+1)) (n : ℕ) : Free M d (augment M A d n) :=
  augment_restricted (restrict M hf) n

lemma outside_exists (hm : 0 < M) : Nonempty (Outside M) := by
  obtain ⟨p,q,hp,hq,h,lt,hi⟩ := lemma_1_5_interval (max M 7) (le_max_right _ _)
  have mp := lt_of_le_of_lt (le_max_left M 7) h
  refine ⟨⟨p,q,hp,hq,lt,by omega,?_,?_⟩⟩
  · exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm mp)).symm
  · exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (mp.trans lt))).symm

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
  have eq : Across.interval w d n (1,2^d) = starts w d n := by
    simp [Across.interval, starts, mul_pow, mul_comm]
  rw [← eq] at ha hb
  exact (Across.separate (Across.unit_valid w d) (mem_singleton_self _) (mem_singleton_self _)
    ha hb hi hj (by simpa [Across.base] using he)).2

theorem finite_extension (w : Outside M) (d n : ℕ) :
    maximum (M*w.p*w.q) d n + #(starts w d n) ≤ maximum M d n := by
  simpa [Across.interval, starts, mul_pow, mul_comm] using
    Across.finite_extension (Across.unit_valid w d) (Across.unit_quiet d) n

theorem restricted_transfer (w : Outside M) (hf : Restricted (M*w.p*w.q) d A) (n : ℕ) :
    countA A n + #(starts w d n) ≤ maximum M d n := by
  classical
  refine (Nat.add_le_add_right ?_ _).trans (finite_extension w d n)
  unfold countA maximum
  apply le_sup (f := card)
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
  intro b r s hb hr hs sr ss
  obtain ⟨j,hj,miss⟩ := hf b r s hb hr hs sr ss
  exact ⟨j,hj,fun h => miss (mem_filter.mp h).2⟩

theorem finite_transfer (w : Outside M) (hf : GPFree A (d+1)) (n : ℕ) :
    countA A n + #(starts w d n) ≤ maximum M d n :=
  restricted_transfer w (restrict _ hf) n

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

lemma comparison (hm : 0 < M) (w : Outside M) (c : ℕ → ℕ)
    (hc : ∀ n, c n + #(starts w d n) ≤ maximum M d n) :
    limsup (fun n : ℕ => (c n : ℝ) / n) atTop + saving w d ≤ ceiling M d := by
  exact comparison_of_limit c _ (starts_limit hm w d) hc

theorem transfer (hm : 0 < M) (w : Outside M) (hf : GPFree A (d+1)) :
    upperDensity A + saving w d ≤ ceiling M d :=
  comparison hm w (countA A) (finite_transfer w hf)

theorem extension (hm : 0 < M) (w : Outside M) (d : ℕ) :
    ceiling (M*w.p*w.q) d + saving w d ≤ ceiling M d :=
  Across.unit_case hm w d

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
