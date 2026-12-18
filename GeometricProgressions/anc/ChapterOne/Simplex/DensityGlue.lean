module
public import ChapterOne.Simplex.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset Filter Topology Density

/-- Supremum of upper densities over sets avoiding progressions of length `k`. -/
def alpha (k : ℕ) : ℝ := sSup {x | ∃ A, GPFree A k ∧ upperDensity A = x}

private lemma proportion_le_one (A : Set ℕ) :
    ∀ᶠ N : ℕ in atTop, (countA A N : ℝ) / N ≤ 1 := by
  classical
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hc : countA A N ≤ N := by
    unfold countA
    exact (card_filter_le _ _).trans (by simp)
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hc

theorem upperDensity_le_alpha {k : ℕ} {A : Set ℕ} (h : GPFree A k) :
    upperDensity A ≤ alpha k := by
  apply le_csSup _ (show upperDensity A ∈ {x | ∃ S, GPFree S k ∧ upperDensity S = x} from
    ⟨A, h, rfl⟩)
  refine ⟨1, ?_⟩
  rintro _ ⟨S, _, rfl⟩
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) (proportion_le_one S)

/-- A uniform upper bound passes to the supremum before any strict rounding. -/
theorem alpha_le_of_forall {k : ℕ} (hk : 0 < k) {b : ℝ}
    (h : ∀ {A : Set ℕ}, GPFree A k → Density.upperDensity A ≤ b) : alpha k ≤ b := by
  refine csSup_le ?_ ?_
  · refine ⟨Density.upperDensity ∅, ∅, ?_, rfl⟩
    intro _ _ _ _ _
    exact ⟨0, hk, by simp⟩
  · rintro _ ⟨A, ha, rfl⟩
    exact h ha

theorem alpha_le {k d B : ℕ} (hk : 0 < k)
    (h : ∀ A, GPFree A k → ∀ N, ∑ u ∈ seeds 6 0 N, F d B (N/u) ≤ #(holes A N)) :
    alpha k ≤ 1 - defect d B := by
  apply alpha_le_of_forall hk
  intro A ha
  exact le_sub_comm.mp (defect_le (h A ha))

/-- For a restriction on ratios, the same gluing proof works unchanged. -/
def FreeFor (P : ℝ → Prop) (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ (u : ℕ → ℕ) (r : ℝ), P r → 1 < r → 0 < u 0 →
    (∀ i, i + 1 < k → (u (i+1) : ℝ) = r * u i) → ∃ i < k, u i ∉ A

def alphaFor (P : ℝ → Prop) (k : ℕ) : ℝ :=
  sSup {x | ∃ A, FreeFor P A k ∧ upperDensity A = x}

private def blocks (N : ℕ → ℕ) (S : ℕ → Set ℕ) (t : ℕ) : Set ℕ :=
  {x | ∃ j, x ∈ S j ∧ N j / t < x ∧ x ≤ N j}

/-- Separation prevents any progression from using more than one block. -/
private lemma blocks_free {P : ℝ → Prop} {k t : ℕ} (hk : 3 ≤ k) (ht : 0 < t)
    {N : ℕ → ℕ} {S : ℕ → Set ℕ} (hS : ∀ j, FreeFor P (S j) k)
    (hN : StrictMono N)
    (sep : ∀ i j, i < j → N i * N i * t ≤ N j ∧ N i * t * t ≤ N j) :
    FreeFor P (blocks N S t) k := by
  intro u r hrP hr h₀ hu
  by_contra! hall
  have mono {i j : ℕ} (hij : i ≤ j) (hj : j < k) : u i ≤ u j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      refine (ih (by omega)).trans ?_
      have hl : (u j : ℝ) ≤ u (j+1) := by
        rw [hu j hj]
        exact le_mul_of_one_le_left (by positivity) hr.le
      exact_mod_cast hl
  have sq (i : ℕ) (hi : i+2 < k) :
      u (i+1) * u (i+1) = u i * u (i+2) := by
    suffices (u (i+1) : ℝ) * u (i+1) = u i * (u (i+2) : ℝ) by exact_mod_cast this
    rw [hu (i+1) hi, hu i (by omega)]
    ring
  obtain ⟨j, _, hj, huj⟩ := hall (k-1) (by omega)
  have ub (i : ℕ) (hi : i < k) : u i ≤ N j :=
    (mono (by omega) (by omega)).trans huj
  have step (i : ℕ) (hi : i+1 < k) (hm : u i ≤ N j / t) : u (i+1) ≤ N j / t := by
    obtain ⟨a, _, ha, hua⟩ := hall i (by omega)
    have haj : a < j := by
      by_contra! h
      exact ha.not_ge (hm.trans (Nat.div_le_div_right (hN.monotone h)))
    obtain ⟨h₁, h₂⟩ := sep a j haj
    rw [Nat.le_div_iff_mul_le ht]
    cases i with
    | zero =>
      have hsq : u 1 * u 1 ≤ N a * N j := by
        rw [sq 0 (by omega)]
        exact Nat.mul_le_mul hua (ub 2 (by omega))
      by_contra! h
      have hlt := Nat.mul_self_lt_mul_self h
      exact hlt.not_ge (calc
        u 1 * t * (u 1 * t) = u 1 * u 1 * t * t := by ring
        _ ≤ N a * N j * t * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
        _ = N a * t * t * N j := by ring
        _ ≤ N j * N j := Nat.mul_le_mul_right _ h₂)
    | succ i =>
      refine le_trans (Nat.mul_le_mul_right _ ?_) h₁
      have hpos : 0 < u i := h₀.trans_le (mono (Nat.zero_le i) (by omega))
      calc
        u (i+2) ≤ u i * u (i+2) := Nat.le_mul_of_pos_left _ hpos
        _ = u (i+1) * u (i+1) := (sq i hi).symm
        _ ≤ N a * N a := Nat.mul_self_le_mul_self hua
  obtain ⟨i, hi, miss⟩ := hS j u r hrP hr h₀ hu
  obtain ⟨a, ha, hlo, hhi⟩ := hall i hi
  have haj : a ≤ j := by
    by_contra! h
    have hbound := (sep j a h).2
    exact hlo.not_ge ((ub i hi).trans ((Nat.le_div_iff_mul_le ht).mpr
      ((Nat.le_mul_of_pos_right _ ht).trans hbound)))
  have ha' : a < j := lt_of_le_of_ne haj (fun e => miss (e ▸ ha))
  have hsmall : u i ≤ N j / t :=
    hhi.trans ((Nat.le_div_iff_mul_le ht).mpr
      ((Nat.le_mul_of_pos_right _ ht).trans (sep a j ha').2))
  have after (b : ℕ) (hb : i ≤ b) (hb' : b < k) : u b ≤ N j / t := by
    induction b, hb using Nat.le_induction with
    | base => exact hsmall
    | succ b _ ih => exact step b hb' (ih (by omega))
  exact hj.not_ge (after (k-1) (by omega) (by omega))

private lemma blocks_count {N : ℕ → ℕ} {S : ℕ → Set ℕ} (t j : ℕ) :
    countA (S j) (N j) ≤ N j / t + countA (blocks N S t) (N j) := by
  classical
  let s := (Ioc 0 (N j)).filter (fun x => x ∈ S j)
  let b := (Ioc 0 (N j)).filter (fun x => x ∈ blocks N S t)
  have h : s ⊆ Ioc 0 (N j / t) ∪ b := by
    intro x hx
    obtain ⟨hi, hc⟩ := mem_filter.mp hx
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
    apply mem_union.mpr
    rcases le_or_gt x (N j / t) with hl | hl
    · exact Or.inl (mem_Ioc.mpr ⟨h₁, hl⟩)
    · exact Or.inr (mem_filter.mpr ⟨hi, j, hc, hl, h₂⟩)
  have hcard := (card_le_card h).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.sub_zero] at hcard
  exact hcard

private lemma blocks_lower {N : ℕ → ℕ} {S : ℕ → Set ℕ} {t : ℕ}
    (hN : StrictMono N) (hpos : ∀ j, 0 < N j) {b : ℝ}
    (h : ∀ j, b ≤ (countA (S j) (N j) : ℝ) / N j) :
    b - 1 / (t : ℝ) ≤ upperDensity (blocks N S t) := by
  apply le_limsup_of_frequently_le _
    (isBoundedUnder_of_eventually_le (proportion_le_one _))
  rw [frequently_atTop]
  intro j
  refine ⟨N j, hN.id_le j, ?_⟩
  have hn : 0 < (N j : ℝ) := by exact_mod_cast hpos j
  have hcard : (countA (S j) (N j) : ℝ) ≤ ↑(N j / t) + (countA (blocks N S t) (N j) : ℝ) :=
    by exact_mod_cast blocks_count (N := N) (S := S) t j
  have hlo := (le_div_iff₀ hn).mp (h j)
  have hub : (↑(N j / t) : ℝ) ≤ ↑(N j) / (t : ℝ) := Nat.cast_div_le
  rw [le_div_iff₀ hn, sub_mul, one_div, inv_mul_eq_div]
  linarith

/-- Any proportion attained on arbitrarily long initial intervals is at most `alpha k`.
The new block starts above both the square of the previous endpoint and the
geometric mean of the two endpoints. -/
theorem glue_frequently_for {P : ℝ → Prop} {k : ℕ} (hk : 3 ≤ k) {b : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, ∃ A : Set ℕ, FreeFor P A k ∧ b ≤ (countA A n : ℝ) / n) :
    b ≤ alphaFor P k := by
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  obtain ⟨t₀, ht₀⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
  let t := t₀ + 1
  have ht : 0 < t := Nat.zero_lt_succ _
  let good := fun n : ℕ =>
    0 < n ∧ ∃ A : Set ℕ, FreeFor P A k ∧ b ≤ (countA A n : ℝ) / n
  let gap := fun m : ℕ => m + m*m*t + m*t*t
  obtain ⟨N, hP, hgap⟩ := exists_seq_of_forall_finset_exists good (fun m n => gap m < n)
    (by
      intro s _
      obtain ⟨n, hn, hf⟩ := frequently_atTop.mp h (s.sup gap + 1)
      refine ⟨n, ⟨by omega, hf⟩, ?_⟩
      intro m hm
      exact lt_of_le_of_lt (le_sup hm) hn)
  have hN : StrictMono N := by
    intro i j hij
    have h' := hgap i j hij
    unfold gap at h'
    omega
  have sep (i j : ℕ) (hij : i < j) :
      N i * N i * t ≤ N j ∧ N i * t * t ≤ N j := by
    have h' := hgap i j hij
    unfold gap at h'
    omega
  choose S hS hcount using fun j => (hP j).2
  have he : 1 / (t : ℝ) < b - a := by simpa [t] using ht₀
  calc
    a ≤ b - 1 / (t : ℝ) := by linarith
    _ ≤ upperDensity (blocks N S t) := blocks_lower hN (fun j => (hP j).1) hcount
    _ ≤ alphaFor P k := by
      apply le_csSup _ (show upperDensity (blocks N S t) ∈
        {x | ∃ A, FreeFor P A k ∧ upperDensity A = x} from
          ⟨_, blocks_free hk ht hS hN sep, rfl⟩)
      refine ⟨1, ?_⟩
      rintro _ ⟨U, _, rfl⟩
      exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
        _ (Eventually.of_forall fun n => by positivity)) (proportion_le_one U)

theorem glue_frequently {k : ℕ} (hk : 3 ≤ k) {b : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, ∃ A : Set ℕ, GPFree A k ∧ b ≤ (countA A n : ℝ) / n) :
    b ≤ alpha k := by
  have eq : FreeFor (fun _ => True) = GPFree := by
    funext A n
    simp [FreeFor, GPFree]
  have e : alpha k = alphaFor (fun _ => True) k := by rw [alphaFor, eq, alpha]
  rw [e]
  apply glue_frequently_for hk
  rw [eq]
  exact h

/-- Transfer convergent lower bounds for finite proportions to the infinite problem. -/
theorem glue {k : ℕ} (hk : 3 ≤ k) (f : ℕ → ℝ) {c : ℝ} (lim : Tendsto f atTop (𝓝 c))
    (hf : ∀ᶠ N in atTop, ∃ A : Set ℕ, GPFree A k ∧ f N ≤ (countA A N : ℝ) / N) :
    c ≤ alpha k := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply glue_frequently hk
  apply Eventually.frequently
  filter_upwards [lim.eventually (lt_mem_nhds hb), hf] with N hn h
  obtain ⟨A, ha, hA⟩ := h
  exact ⟨A, ha, (le_of_lt hn).trans hA⟩

/-- Maximum size of a progression-free set in the first `n` positive integers. -/
def finiteMax (k n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => ∃ A, GPFree A k ∧ countA A n = m) n

theorem finiteMax_attained {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∃ A, GPFree A k ∧ countA A n = finiteMax k n := by
  classical
  unfold finiteMax
  apply Nat.findGreatest_spec (P := fun m => ∃ A, GPFree A k ∧ countA A n = m) (Nat.zero_le n)
  refine ⟨∅, ?_, ?_⟩
  · intro _ _ _ _ _
    exact ⟨0, hk, by simp⟩
  · simp [countA]

theorem le_finiteMax {k : ℕ} {A : Set ℕ} (ha : GPFree A k) (n : ℕ) :
    countA A n ≤ finiteMax k n := by
  classical
  unfold finiteMax
  refine Nat.le_findGreatest ?_ ⟨A, ha, rfl⟩
  unfold countA
  exact (card_filter_le _ _).trans (by simp)

/-- The finite optimum and infinite supremum agree after taking the upper limit. -/
theorem alpha_eq_limsup {k : ℕ} (hk : 3 ≤ k) :
    alpha k = limsup (fun n : ℕ => (finiteMax k n : ℝ) / n) atTop := by
  classical
  apply le_antisymm
  · apply csSup_le
    · refine ⟨upperDensity ∅, ∅, ?_, rfl⟩
      intro _ _ _ _ _
      exact ⟨0, by omega, by simp⟩
    · rintro _ ⟨A, ha, rfl⟩
      refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
        _ (Eventually.of_forall fun n => by positivity)) ?_
      · filter_upwards with n
        exact div_le_div_of_nonneg_right (by exact_mod_cast le_finiteMax ha n) (by positivity)
      · apply isBoundedUnder_of_eventually_le (a := (1 : ℝ))
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [div_le_iff₀ (by positivity), one_mul]
        unfold finiteMax
        exact_mod_cast Nat.findGreatest_le n
  · apply le_of_forall_lt_imp_le_of_dense
    intro b hb
    apply glue_frequently hk
    have hf := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
      _ (Eventually.of_forall fun n => by positivity)) hb
    apply hf.mono
    intro n hn
    obtain ⟨A, hA, he⟩ := finiteMax_attained (by omega : 0 < k) n
    exact ⟨A, hA, by rw [he]; exact hn.le⟩

end MasterThesis.Simplex
