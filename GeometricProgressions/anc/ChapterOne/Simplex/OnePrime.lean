module

public import ChapterOne.Simplex.DensityGeneralFibres
public import ChapterOne.Section1_3.«1_4».Mixed

/-! The one-prime simplex is an initial segment of the exponents.
A progression in that interval becomes a geometric progression on taking
powers of the prime, and conversely. Both threshold indices start at zero. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.PrimeSet
open Finset Exponents

variable {p k n X : ℕ} {C : Finset ℕ}

lemma smooth_prime_iff (hp : p.Prime) {x : ℕ} : Smooth p x ↔ ∃ a : ℕ, x = p^a := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp h
    exact ⟨a,ha⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,dvd_refl _⟩

lemma allowed_prime (hp : p.Prime) {q : ℝ} (hq : Allowed p q) (hr : 1 < q) :
    ∃ s : ℕ, 0 < s ∧ q = ((p^s : ℕ) : ℝ) := by
  obtain ⟨x,y,hx,hy,he⟩ := hq
  obtain ⟨a,rfl⟩ := (smooth_prime_iff hp).mp hx
  obtain ⟨b,rfl⟩ := (smooth_prime_iff hp).mp hy
  have hb : (0 : ℝ) < ↑(p^b : ℕ) := by exact_mod_cast Nat.pow_pos hp.pos
  have h : b < a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by
    have hl := lt_mul_of_one_lt_left hb hr
    rw [← he] at hl
    exact_mod_cast hl)
  refine ⟨a-b,by omega,mul_right_cancel₀ hb.ne' ?_⟩
  rw [← he, ← Nat.cast_mul, ← Nat.pow_add, Nat.sub_add_cancel h.le]

/-- A cover on the exponent interval gives a free set of prime powers. -/
private lemma free_powers (hp : p.Prime) (hk : 0 < k) (hc : Covers k n C) :
    FreeFor (Allowed p) {x | ∃ a < n, x = p^a ∧ a ∉ C} k := by
  intro u q hq hr _ step
  obtain ⟨s,hs,rfl⟩ := allowed_prime hp hq hr
  by_contra! hall
  obtain ⟨a,_,ha,_⟩ := hall 0 hk
  have seq (i : ℕ) (hi : i < k) : u i = p^(a+s*i) := by
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      have he : u (i+1) = p^s * u i := by exact_mod_cast step i hi
      rw [he,ih (by omega),← Nat.pow_add,Nat.mul_succ]
      congr 1
      omega
  have good (i : ℕ) (hi : i < k) : a+s*i < n ∧ a+s*i ∉ C := by
    obtain ⟨b,hb,he,hc'⟩ := hall i hi
    rw [Nat.pow_right_injective hp.two_le ((seq i hi).symm.trans he)]
    exact ⟨hb,hc'⟩
  obtain ⟨i,hi,hit⟩ := hc a s hs (good (k-1) (by omega)).1
  exact (good i hi).2 hit

lemma tau_le_cover (hp : p.Prime) (hk : 0 < k) (hc : Covers k n C) (hx : X < p^n) :
    tau p k X ≤ #C := by
  classical
  refine (tau_le hk (free_powers hp hk hc)).trans (le_trans (card_le_card ?_)
    (card_image_le (s := C) (f := fun a => p^a)))
  intro x h
  simp only [mem_filter] at h
  obtain ⟨h,hn⟩ := h
  obtain ⟨⟨_,hle⟩,hs⟩ := grid_mem.mp h
  obtain ⟨a,rfl⟩ := (smooth_prime_iff hp).mp hs
  have ha := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hle.trans_lt hx)
  exact mem_image.mpr ⟨a,Classical.byContradiction fun h => hn ⟨a,ha,rfl,h⟩,rfl⟩

/-- Every allowed-free set omits a cover of the exponents up to n. -/
lemma cover_of_tau (hp : p.Prime) (hk : 0 < k) (hx : p^n ≤ X) :
    ∃ C, Covers k (n+1) C ∧ #C ≤ tau p k X := by
  classical
  obtain ⟨A,hf,he⟩ := attained p X hk
  let S := (range (n+1)).filter fun a => p^a ∉ A
  refine ⟨S,?_,?_⟩
  · intro a s hs hend
    have hq : Allowed p ↑(p^s : ℕ) :=
      ⟨p^s,1,⟨s,dvd_refl _⟩,⟨0,one_dvd _⟩,by simp⟩
    have hr : (1 : ℝ) < ↑(p^s : ℕ) := by
      exact_mod_cast (show 1 < p^s by simpa using Nat.pow_lt_pow_right hp.one_lt hs)
    obtain ⟨i,hi,miss⟩ := hf (fun i => p^(a+s*i)) _ hq hr (Nat.pow_pos hp.pos) (by
      intro i _
      rw [← Nat.cast_mul,← Nat.pow_add,Nat.mul_succ]
      congr 2
      omega)
    have := Nat.mul_le_mul_left s (by omega : i ≤ k-1)
    exact ⟨i,hi,mem_filter.mpr ⟨mem_range.mpr (by omega),miss⟩⟩
  · rw [← he, ← card_image_of_injective S (Nat.pow_right_injective hp.two_le)]
    apply card_le_card
    intro x h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,miss⟩ := mem_filter.mp ha
    have hle := (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ (mem_range.mp ha))).trans hx
    exact mem_filter.mpr ⟨grid_mem.mpr ⟨⟨Nat.pow_pos hp.pos,hle⟩,⟨a,dvd_refl _⟩⟩,miss⟩

/-- For a single prime the i-th omission threshold is the prime raised to
the zero-based mixed van der Waerden number of the exponent problem. -/
theorem W_prime (hp : p.Prime) (hk : 3 ≤ k) (i : ℕ) :
    W (tau p k) i = p^(mixed k i) := by
  have hk' : 0 < k := by omega
  have hw := W_iff (tau_mono p hk') (tau_zero p hk') i
  obtain ⟨C,hc,hcard⟩ := cover_of_tau hp hk' (le_refl (p^(mixed k i)))
  have h := (hw _).mpr ((mixed_lower hk i hc).trans_le hcard)
  refine le_antisymm h.2 (le_of_not_gt fun hlt => ?_)
  have hi := (hw _).mp ⟨h.1,le_rfl⟩
  have hm := mixed_ge k i
  have hsmall : mixed k i ≤ mixed k i - 1 := by
    apply mixed_le hk
    rw [Nat.sub_add_cancel (by omega : 1 ≤ mixed k i)]
    exact fun D hd => hi.trans_le (tau_le_cover hp hk' hd hlt)
  omega

end MasterThesis.Simplex.PrimeSet
