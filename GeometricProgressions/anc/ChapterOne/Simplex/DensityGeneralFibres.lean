module
public import ChapterOne.Simplex.DensityGeneral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.PrimeSet
open Finset Density

/-- A smooth multiplier has all its prime factors among those of `r`. -/
def Smooth (r x : ℕ) : Prop := ∃ e : ℕ, x ∣ r^e

/-- Ratios whose numerator and denominator are both smooth. -/
def Allowed (r : ℕ) (q : ℝ) : Prop :=
  ∃ x y : ℕ, Smooth r x ∧ Smooth r y ∧ (x : ℝ) = q * y

/-- The exponent simplex represented by the products of the prime powers. -/
def grid (r X : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 X).filter (Smooth r)

variable {r n a b x y X k : ℕ}

private lemma smooth_mul (hx : Smooth r x) (hy : Smooth r y) : Smooth r (x*y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨i+j, by rw [pow_add]; exact Nat.mul_dvd_mul hi hj⟩

private lemma parts (r : ℕ) (hn : 0 < n) :
    ∃ a x : ℕ, 0 < a ∧ r.Coprime a ∧ 0 < x ∧ Smooth r x ∧ n = a*x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hc : r.Coprime n
    · exact ⟨n, 1, hn, hc, by decide, ⟨0, one_dvd _⟩, by simp⟩
    obtain ⟨p, hp, hd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨a, x, ha, hca, hx, hs, he⟩ := ih (n/p)
      (Nat.div_lt_self hn hp.one_lt) (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos)
    refine ⟨a, x*p, ha, hca, Nat.mul_pos hx hp.pos,
      smooth_mul hs ⟨1, by simpa using hd⟩, ?_⟩
    rw [← mul_assoc, ← he, Nat.div_mul_cancel hpn]

private lemma unique_seed (ca : r.Coprime a) (cb : r.Coprime b)
    (hx : Smooth r x) (hy : Smooth r y) (he : a*x = b*y) : a = b := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have ab : a ∣ b := (Nat.Coprime.of_dvd_right hj (ca.symm.pow_right j)).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right a x)
  have ba : b ∣ a := (Nat.Coprime.of_dvd_right hi (cb.symm.pow_right i)).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right b y)
  exact Nat.dvd_antisymm ab ba

private lemma seed_mem (ha : a ∈ seeds r 0 n) : 0 < a ∧ r.Coprime a :=
  ⟨(mem_Ioc.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩

lemma grid_mem : x ∈ grid r X ↔ (0 < x ∧ x ≤ X) ∧ Smooth r x := by
  simp [grid]

/-- Pull back an arbitrary free set along multiplication by a positive seed. -/
private lemma pullback {A : Set ℕ} (h : FreeFor (Allowed r) A k) (ha : 0 < a) :
    FreeFor (Allowed r) {x | a*x ∈ A} k := by
  intro u q hq hq' h₀ hu
  exact h (fun i => a*u i) q hq hq' (Nat.mul_pos ha h₀) (by
    intro i hi
    push_cast
    rw [hu i hi]
    ring)

def cost (r X : ℕ) (A : Set ℕ) : ℕ := by
  classical
  exact #((grid r X).filter fun x => x ∉ A)

lemma cost_exists (r X : ℕ) (hk : 0 < k) :
    ∃ m, ∃ A : Set ℕ, FreeFor (Allowed r) A k ∧ cost r X A = m := by
  refine ⟨cost r X ∅, ∅, ?_, rfl⟩
  intro _ _ _ _ _ _
  exact ⟨0, hk, by simp⟩

/-- Minimum number of omissions among the smooth multipliers up to `X`. -/
def tau (r k X : ℕ) : ℕ := by
  classical
  exact if hk : 0 < k then Nat.find (cost_exists r X hk) else 0

lemma attained (r X : ℕ) (hk : 0 < k) :
    ∃ A : Set ℕ, FreeFor (Allowed r) A k ∧ cost r X A = tau r k X := by
  classical
  rw [tau, dite_eq_left hk]
  exact Nat.find_spec (cost_exists r X hk)

lemma tau_le {A : Set ℕ} (hk : 0 < k) (h : FreeFor (Allowed r) A k) :
    tau r k X ≤ cost r X A := by
  classical
  rw [tau, dite_eq_left hk]
  exact Nat.find_min' (cost_exists r X hk) ⟨A, h, rfl⟩

theorem tau_mono (r : ℕ) (hk : 0 < k) : Monotone (tau r k) := by
  classical
  intro X Y h
  obtain ⟨A, hf, he⟩ := attained r Y hk
  rw [← he]
  refine le_trans (tau_le hk hf) (card_le_card ?_)
  intro x hx
  obtain ⟨hx, hn⟩ := mem_filter.mp hx
  obtain ⟨⟨hl, hu⟩, hs⟩ := grid_mem.mp hx
  exact mem_filter.mpr ⟨grid_mem.mpr ⟨⟨hl, hu.trans h⟩, hs⟩, hn⟩

theorem tau_zero (r : ℕ) (hk : 0 < k) : tau r k 0 = 0 := by
  obtain ⟨A, _, he⟩ := attained r 0 hk
  rw [← he]
  simp [cost, grid]
private lemma split_count (r n : ℕ) (A : Set ℕ) :
    countA A n + (∑ a ∈ seeds r 0 n, cost r (n/a) {x | a*x ∈ A}) = n := by
  classical
  have he : (∑ a ∈ seeds r 0 n, cost r (n/a) {x | a*x ∈ A}) = #(holes A n) := by
    unfold cost
    rw [← card_sigma]
    apply card_bij (fun z _ => z.1*z.2)
    · rintro ⟨a,x⟩ hz
      obtain ⟨ha,hx⟩ := mem_sigma.mp hz
      obtain ⟨hg, hm⟩ := mem_filter.mp hx
      obtain ⟨⟨hp, hu⟩, _⟩ := grid_mem.mp hg
      have hpos := (seed_mem ha).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hpos hp, by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpos).mp hu⟩, hm⟩
    · rintro ⟨a,x⟩ hz ⟨b,y⟩ hw he
      obtain ⟨ha,hx⟩ := mem_sigma.mp hz
      obtain ⟨hb,hy⟩ := mem_sigma.mp hw
      have hab : a = b := unique_seed (seed_mem ha).2 (seed_mem hb).2
        (grid_mem.mp (mem_filter.mp hx).1).2 (grid_mem.mp (mem_filter.mp hy).1).2 he
      subst b
      have hxy : x = y := Nat.eq_of_mul_eq_mul_left (seed_mem ha).1 he
      subst y
      rfl
    · intro w hw
      obtain ⟨hi, hm⟩ := mem_filter.mp hw
      obtain ⟨hp, hu⟩ := mem_Ioc.mp hi
      obtain ⟨a,x,ha,hca,hx,hs,rfl⟩ := parts r hp
      refine ⟨⟨a,x⟩, mem_sigma.mpr ⟨?_, mem_filter.mpr ⟨?_, hm⟩⟩, rfl⟩
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha, (Nat.le_mul_of_pos_right _ hx).trans hu⟩, hca⟩
      · exact grid_mem.mpr ⟨⟨hx, (Nat.le_div_iff_mul_le ha).mpr
          (by rw [mul_comm]; exact hu)⟩, hs⟩
  rw [he]
  unfold countA holes
  rw [card_filter_add_card_filter_not, Nat.card_Ioc, Nat.sub_zero]

private def combine (r : ℕ) (S : ℕ → Set ℕ) : Set ℕ :=
  {w | ∃ a x, 0 < a ∧ r.Coprime a ∧ Smooth r x ∧ x ∈ S a ∧ w = a*x}

private lemma combine_free {S : ℕ → Set ℕ}
    (hf : ∀ a, FreeFor (Allowed r) (S a) k) :
    FreeFor (Allowed r) (combine r S) k := by
  intro u q hq hq' h₀ hu
  by_contra! hall
  unfold combine at hall
  simp only [Set.mem_ofPred] at hall
  choose! a x ha hc hs hx he using hall
  have next (i : ℕ) (hi : i+1 < k) : a (i+1) = a i := by
    obtain ⟨y,z,hy,hz,hqz⟩ := hq
    have h : u (i+1) * z = u i * y := by
      suffices (u (i+1) : ℝ) * z = u i * (y : ℝ) by exact_mod_cast this
      rw [hu i hi, hqz]
      ring
    rw [he _ hi, he i (by omega), mul_assoc, mul_assoc] at h
    exact unique_seed (hc _ hi) (hc _ (by omega)) (smooth_mul (hs _ hi) hz)
      (smooth_mul (hs _ (by omega)) hy) h
  have fixed (i : ℕ) (hi : i < k) : a i = a 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (next i hi).trans (ih (by omega))
  have eq (i : ℕ) (hi : i < k) : u i = a 0 * x i := by rw [he i hi, fixed i hi]
  by_cases hk : 0 < k
  · have hpos : 0 < x 0 := by
      rw [eq 0 hk] at h₀
      exact (Nat.mul_pos_iff_of_pos_left (ha 0 hk)).mp h₀
    obtain ⟨i, hi, miss⟩ := hf (a 0) x q hq hq' hpos (by
      intro i hi
      have h := hu i hi
      rw [eq _ hi, eq i (by omega), Nat.cast_mul, Nat.cast_mul, mul_left_comm q] at h
      exact mul_left_cancel₀ (by exact_mod_cast (ha 0 hk).ne') h)
    exact miss (fixed i hi ▸ hx i hi)
  · have bad := hf 1 u q hq hq' h₀ hu
    obtain ⟨i, hi, _⟩ := bad
    omega


/-- Any free set pays at least the minimum cost on each fibre. -/
theorem cost_lower (r : ℕ) (hk : 0 < k) (n : ℕ) (A : Set ℕ)
    (ha : FreeFor (Allowed r) A k) :
    countA A n + ∑ a ∈ seeds r 0 n, tau r k (n/a) ≤ n := by
  refine le_trans (Nat.add_le_add_left ?_ _) (split_count r n A).le
  apply sum_le_sum
  intro a h
  exact tau_le hk (pullback ha (seed_mem h).1)

/-- Optima for all smooth fibres can be realized simultaneously. -/
theorem cost_attained (r : ℕ) (hk : 0 < k) (n : ℕ) :
    ∃ A, FreeFor (Allowed r) A k ∧
      countA A n + ∑ a ∈ seeds r 0 n, tau r k (n/a) = n := by
  classical
  choose S hf he using fun a => attained r (n/a) hk
  have h := combine_free hf
  refine ⟨combine r S, h, (cost_lower r hk n _ h).antisymm ?_⟩
  refine le_trans (split_count r n (combine r S)).ge (Nat.add_le_add_left ?_ _)
  apply sum_le_sum
  intro a ha
  rw [← he]
  apply card_le_card
  intro x hx
  obtain ⟨hg, hn⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hg, fun hm =>
    hn ⟨a, x, (seed_mem ha).1, (seed_mem ha).2, (grid_mem.mp hg).2, hm, rfl⟩⟩

/-- Formula (1) for the finite set of prime divisors of `r`, including
the empty set when `r = 1`. The index `i` starts at zero and denotes
the threshold for `i+1` omissions. -/
theorem density_formula (hr : 0 < r) (hk : 3 ≤ k) :
    1 - alphaFor (Allowed r) k = (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))) *
      ∑' i, 1 / (W (tau r k) i : ℝ) :=
  density_of_cost hk hr (tau_mono r (by omega)) (tau_zero r (by omega))
    (cost_lower r (by omega)) (cost_attained r (by omega))

theorem summable_reciprocals (hr : 0 < r) (hk : 0 < k) :
    Summable (fun i => 1 / (W (tau r k) i : ℝ)) := by
  apply summable_thresholds hr (tau_mono r hk) (tau_zero r hk)
  intro n
  obtain ⟨_, _, he⟩ := cost_attained r hk n
  omega

end MasterThesis.Simplex.PrimeSet
