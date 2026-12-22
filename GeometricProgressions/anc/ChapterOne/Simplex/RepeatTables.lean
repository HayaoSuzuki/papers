module
public import ChapterOne.Simplex.Repeat
public import ChapterOne.Simplex.TailTables
public import ChapterOne.Section1_3.«1_4».Gaps

/-! Short lists whose dilates certify the entire remaining series. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Repeat
open PrimeSet Numeric Exponents

private lemma face_le {p k b : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    W (tau p k) b ≤ p ^ cutoff k b := by
  rw [W_prime hp hk]
  exact Nat.pow_le_pow_right hp.pos (mixed_le_cutoff hk b)

private lemma double {k i j x t : ℕ} (hk : 3 ≤ k) (h : threshold k i ≤ x)
    (hx : 2*x ≤ t) (hy : 3 ^ cutoff k j ≤ t) : threshold k (i+j+1) ≤ t := by
  exact (split_threshold (by decide : Nat.Prime 2) (by decide : 1 < 3)
    (by decide) (by omega : 0 < k) i j).trans (max_le ((Nat.mul_le_mul_left 2 h).trans hx)
      ((face_le (by decide) hk).trans hy))

private lemma triple {k i j x t : ℕ} (hk : 3 ≤ k) (h : threshold k i ≤ x)
    (hx : 3*x ≤ t) (hy : W (tau 2 k) j ≤ t) : threshold k (i+j+1) ≤ t := by
  exact (split_threshold (by decide : Nat.Prime 3) (by decide : 1 < 2)
    (by decide) (by omega : 0 < k) i j).trans (max_le ((Nat.mul_le_mul_left 3 h).trans hx) hy)

theorem face4 : W (tau 2 4) 3 ≤ 3*768 := by
  have g := gap_bound (k := 4) (b := 3) (by decide) (by decide) 1 (by
    intro u hl hu
    by_cases h : u ≤ 3
    · exact ⟨u,hl,h,dvd_refl _⟩
    · rw [show u = 4 by omega]
      exact ⟨2,by decide,by decide,by decide⟩)
  rw [W_prime (by decide) (by decide)]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show mixed 4 3 ≤ 11 by omega)).trans (by decide)

theorem repeat4 : Certified 4 768 13 [1458,1944,2304,2916] := by
  have a : Bound 4 1458 14 := by
    intro B hf
    exact le_trans (by decide +kernel)
      (Tail.extended4.lower (n := 1458) hf (by decide +kernel))
  have h₁ := of_bound (j := 11) (by decide) bound_4_768
  have h₂ := of_bound (j := 12) (by decide) bound_4_972
  exact ⟨by decide,of_bound (j := 13) (by decide) a,
    by decide,double (j := 1) (by decide) h₂ (by decide) (by decide),
    by decide,triple (j := 3) (by decide) h₁ (by decide) face4,
    by decide,triple (j := 3) (by decide) h₂ (by decide) (face4.trans (by decide)),trivial⟩

private lemma five : Nat.minFac 5 = 5 := (show Nat.Prime 5 by decide).minFac_eq

theorem face5 : W (tau 2 5) 1 ≤ 3*768 :=
  (face_le (by decide) (by decide)).trans (by rw [cutoff,five]; decide)

theorem repeat5 : Certified 5 768 7 [1536,2304] := by
  have h := of_bound (j := 6) (by decide) bound_5_768
  exact ⟨by decide,double (j := 0) (by decide) h (by decide) (by rw [cutoff,five]; decide),
    by decide,triple (j := 1) (by decide) h (by decide) face5,trivial⟩

theorem face6 : W (tau 2 6) 1 ≤ 3*3072 :=
  (face_le (by decide) (by decide)).trans (by decide)

theorem repeat6 : Certified 6 3072 9 [6144,9216] := by
  have h := of_bound (j := 8) (by decide) bound_6_3072
  exact ⟨by decide,double (j := 0) (by decide) h (by decide) (by decide),
    by decide,triple (j := 1) (by decide) h (by decide) face6,trivial⟩

end MasterThesis.Simplex.Repeat
