module

public import ChapterOne.Simplex.PackingGrid
public import ChapterOne.Simplex.Intervals
public import ChapterOne.Simplex.DensityGeneral

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset

/-- Term r+1 of (2), with zero-based indexing as in W. -/
def level (d B r : ℕ) : ℕ :=
  if r ≤ B then 2^d * 3^r else 2^(r-(B+1)) * T d B

private lemma lt_count_iff (f : ℕ → ℕ) (hf : Monotone f) (r X L : ℕ) :
    r < #((range L).filter fun i => f i ≤ X) ↔ r < L ∧ f r ≤ X := by
  constructor
  · intro h
    have u := card_filter_le (range L) (fun i => f i ≤ X)
    rw [card_range] at u
    refine ⟨h.trans_le u, ?_⟩
    by_contra! hr
    have hs : ((range L).filter fun i => f i ≤ X) ⊆ range r := by
      intro i hi
      exact mem_range.mpr (lt_of_not_ge fun hri => hr.not_ge
        ((hf hri).trans (mem_filter.mp hi).2))
    exact h.not_ge ((card_le_card hs).trans_eq (card_range _))
  · rintro ⟨hr,he⟩
    have hs : range (r+1) ⊆ ((range L).filter fun i => f i ≤ X) := by
      intro i hi
      have hir := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mem_filter.mpr ⟨mem_range.mpr (hir.trans_lt hr), (hf hir).trans he⟩
    exact (card_range _).symm.trans_le (card_le_card hs)

theorem level_le_iff (d B X r : ℕ) : level d B r ≤ X ↔ r < F d B X := by
  let a := #((range (B+1)).filter fun j => 2^d * 3^j ≤ X)
  let b := #((range X).filter fun i => 2^i * T d B ≤ X)
  have hhead (j : ℕ) : j < a ↔ j < B+1 ∧ 2^d * 3^j ≤ X :=
    lt_count_iff (fun i => 2^d * 3^i)
      (fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) _ _ _
  have htail (i : ℕ) : i < b ↔ 2^i * T d B ≤ X := by
    have hp : 0 < T d B := (Nat.pow_pos (by decide : 0 < 3)).trans_le (Nat.le_max_left _ _)
    refine (lt_count_iff (fun i => 2^i * T d B)
      (fun _ _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)) i X X).trans ?_
    exact ⟨And.right,fun h => ⟨Nat.lt_two_pow_self.trans_le
      ((Nat.le_mul_of_pos_right _ hp).trans h),h⟩⟩
  have ha : a ≤ B+1 := le_of_not_gt fun h => (Nat.lt_irrefl _) ((hhead _).mp h).1
  have full (hb : 0 < b) : a = B+1 := by
    have ht := (htail 0).mp hb
    rw [Nat.pow_zero,Nat.one_mul] at ht
    suffices B < a by omega
    exact (hhead B).mpr ⟨Nat.lt_succ_self _, (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))).trans
        ((Nat.le_max_right _ _).trans ht)⟩
  change level d B r ≤ X ↔ r < a+b
  unfold level
  split
  · have := hhead r
    by_cases hb : 0 < b
    · have := full hb
      omega
    · omega
  · rw [← htail]
    by_cases hb : 0 < b
    · have := full hb
      omega
    · omega

lemma grid_min_exists (d X : ℕ) : ∃ n, ∃ C ⊆ grid X, #C = n ∧ GridCover d X C :=
  ⟨_,grid X,Subset.rfl,rfl,fun _ hp => ⟨0,Nat.zero_le _,hp.1 _ (Nat.zero_le _)⟩⟩

/-- Minimum cover size for the exponent lattice with weights 2 and 3. -/
def gridTau (d X : ℕ) : ℕ := by
  classical
  exact Nat.find (grid_min_exists d X)

variable {d B X r : ℕ}

theorem gridTau_spec (d X : ℕ) :
    ∃ C ⊆ grid X, #C = gridTau d X ∧ GridCover d X C := by
  classical
  exact Nat.find_spec (grid_min_exists d X)

theorem gridTau_le {C : Finset (ℕ × ℕ)} (hc : GridCover d X C) : gridTau d X ≤ #C := by
  classical
  apply le_trans _ (card_le_card (inter_subset_left (s₁ := C) (s₂ := grid X)))
  apply Nat.find_min' (grid_min_exists d X)
  refine ⟨C ∩ grid X,inter_subset_right,rfl,?_⟩
  intro p hp
  obtain ⟨t,ht,h⟩ := hc p hp
  exact ⟨t,ht,mem_inter.mpr ⟨h,hp.1 t ht⟩⟩

theorem gridTau_mono (d : ℕ) : Monotone (gridTau d) := by
  intro X Y h
  obtain ⟨C,_,he,hc⟩ := gridTau_spec d Y
  rw [← he]
  apply gridTau_le
  intro p hp
  exact hc p ⟨fun t ht => mem_grid.mpr ((mem_grid.mp (hp.1 t ht)).trans h),hp.2⟩

theorem gridTau_zero (d : ℕ) : gridTau d 0 = 0 := by
  obtain ⟨C,hs,he,_⟩ := gridTau_spec d 0
  simp [grid] at hs
  simp [hs] at he
  exact he.symm

theorem F_le_gridTau (hd : 2 ≤ d) (lo : 2^d * 3^B ≤ 3^d)
    (hi : 3^d < 2^d * 3^(B+1)) (X : ℕ) : F d B X ≤ gridTau d X := by
  obtain ⟨C,_,he,hc⟩ := gridTau_spec d X
  exact (grid_lower hd lo hi hc).trans_eq he

theorem Exact.gridTau_eq {k : ℕ} (h : Exact d X k) (hx : X < 4^d) : gridTau d X = k := by
  obtain ⟨C,he,hc⟩ := h.1
  obtain ⟨D,_,hd,hdc⟩ := gridTau_spec d X
  exact le_antisymm ((gridTau_le ((gridCover_iff hx).mpr hc)).trans_eq he)
    ((h.2 D hdc.axes_diag.1).trans_eq hd)

theorem mixed_grid_tau (d X r : ℕ) :
    MixedForces (grid X) (IsGridAP d X) d r ↔ r < gridTau d X := by
  rw [mixed_grid_iff]
  obtain ⟨C,_,he,hc⟩ := gridTau_spec d X
  exact ⟨fun h => (h C hc).trans_eq he, fun h _ hg => h.trans_le (gridTau_le hg)⟩

/-- On any interval of exactness the inverse thresholds equal (2). -/
theorem W_grid_eq {L : ℕ} (hL : L ≤ 4^d)
    (he : ∀ X < L, Exact d X (F d B X)) (hr : level d B r < L) :
    W (gridTau d) r = level d B r := by
  have test (X : ℕ) (hx : X < L) :
      0 < W (gridTau d) r ∧ W (gridTau d) r ≤ X ↔ level d B r ≤ X := by
    rw [W_iff (gridTau_mono d) (gridTau_zero d),
      (he X hx).gridTau_eq (hx.trans_le hL), level_le_iff]
  have hu := (test _ hr).mpr le_rfl
  exact le_antisymm hu.2 ((test _ (hu.2.trans_lt hr)).mp ⟨hu.1,le_rfl⟩)

theorem W_grid_initial (hd : 2 ≤ d) (lo : 2^d * 3^B ≤ 3^d)
    (hi : 3^d < 2^d * 3^(B+1))
    (hr : level d B r < min (4^d) (2^B * 3^d)) : W (gridTau d) r = level d B r :=
  W_grid_eq (min_le_left _ _) (fun _ h => exact_initial hd lo hi
    (lt_min_iff.mp h).1 (lt_min_iff.mp h).2) hr

theorem W_grid_35 (hd : 35 ≤ d) (lo : 2^d * 3^B ≤ 3^d)
    (hi : 3^d < 2^d * 3^(B+1))
    (hr : level d B r < 4^d) : W (gridTau d) r = level d B r :=
  W_grid_eq le_rfl (fun _ h => exact_35 hd lo hi h) hr

/-- In the exact range the r+1 colors force a collision or a last-color
progression precisely when the corresponding term of (2) is reached. -/
theorem mixed_grid_level (hx : X < 4^d) (he : Exact d X (F d B X)) (r : ℕ) :
    MixedForces (grid X) (IsGridAP d X) d r ↔ level d B r ≤ X := by
  rw [mixed_grid_tau, he.gridTau_eq hx, level_le_iff]

end MasterThesis.Simplex
