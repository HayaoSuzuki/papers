module
public import ChapterOne.Simplex.PropagationLimit
public import ChapterOne.Simplex.RepeatTables
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Apply the same replacement theorem to the short tables. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation
open SmoothProof PrimeSet Exponents
variable {M k c j t : ℕ} {L K : List ℕ}

def Ranks (M k : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, x::xs => W (tau M k) i ≤ x ∧ Ranks M k (i+1) xs

lemma Ranks.lower (hm : 1 < M) (hk : 0 < k) (h : Ranks M k 0 L) :
    Lower M k (SmoothProof.cost L) := by
  refine ⟨cost_mono _,fun x => ?_⟩
  suffices ∀ i, Ranks M k i L → 0 < SmoothProof.cost L x →
      i + SmoothProof.cost L x ≤ tau M k x by
    by_cases hz : SmoothProof.cost L x = 0
    · simp [hz]
    · simpa using this 0 h (by omega)
  clear h
  induction L with
  | nil => simp [SmoothProof.cost]
  | cons y ys ih =>
    intro i hy hpos
    rw [Ranks] at hy
    rw [cost_cons] at hpos ⊢
    by_cases he : 0 < SmoothProof.cost ys x
    · have := ih (i+1) hy.2 he
      split_ifs <;> omega
    · have hx : y ≤ x := by split_ifs at hpos <;> omega
      have := (W_le_iff hm hk i x).mp (hy.1.trans hx)
      rw [ite_eq_left hx]
      omega

lemma of_repeat (h : Repeat.Certified k c j L) : Ranks 6 k j L := by
  induction L generalizing j with
  | nil => trivial
  | cons x xs ih =>
    rw [Repeat.Certified] at h
    exact ⟨h.2.1,ih h.2.2⟩

lemma with_tail (hk : 3 ≤ k) (ht : Numeric.Table k j L)
    (hs : Repeat.Certified k c (j+L.length) K) : Ranks 6 k j (L++K) := by
  induction L generalizing j with
  | nil => simpa using of_repeat hs
  | cons x xs ih =>
    rw [Numeric.Table] at ht
    simp only [List.length_cons,show j + (xs.length+1) = j+1+xs.length by omega] at hs
    exact ⟨Repeat.of_bound hk ht.2.1,ih ht.2.2 hs⟩

def two_loss (t : ℕ) (K L : List ℕ) : ℚ := (value K + gain 3 t K L)/2

theorem two_lower (hk : 3 ≤ k) (a : Ranks 2 k 0 K) (b : Ranks 6 k 0 L)
    (hK : ∀ x ∈ K, 0 < x) (hL : ∀ x ∈ L, 0 < x)
    (balance : L.length = SmoothProof.cost K t + SmoothProof.cost L (t/3)) :
    (two_loss t K L : ℝ) ≤ Density.weight 6 * series (tau 6 k) := by
  have ha := a.lower (by decide) (by omega)
  have hb := b.lower (by decide) (by omega)
  have h := propagate (p := 3) (M := 2) (t := t) (by decide) (by decide) (by decide) (by omega)
    ha (fun _ _ => rfl) hb hK hL balance
  have hu := upper (by decide) (by omega) (splice_lower (t := t) (by omega) hb)
  rw [← from_table (by decide) (by omega) ha hK] at h
  rw [show Density.weight 6 = 1/3 by norm_num [Density.weight,show Nat.totient 6 = 2 by decide]]
  norm_num only [Nat.cast_ofNat,show 3*2 = (6:ℕ) by decide] at h
  simp only [two_loss,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  linarith only [h,hu]

lemma join {a b x y k : ℕ} (hk : 3 ≤ k)
    (ha : mixed k a ≤ x) (hb : mixed k b ≤ y) :
    mixed k (a+b+1) ≤ x+1+y :=
  (mixed_add hk a b).trans (Nat.add_le_add (Nat.add_le_add_right ha 1) hb)

lemma dyadic (hk : 3 ≤ k) (h : mixed k j ≤ t) : W (tau 2 k) j ≤ 2^t := by
  rw [W_prime Nat.prime_two hk]
  exact Nat.pow_le_pow_right (by decide) h

end MasterThesis.Simplex.Propagation
