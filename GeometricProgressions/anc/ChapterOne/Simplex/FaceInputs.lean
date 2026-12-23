module
public import ChapterOne.Simplex.FaceScan
public import ChapterOne.Simplex.ShortPropagation
public import ChapterOne.Smooth.PropagationTables

/-! Mixed intervals used on either of the two coordinate faces. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation.Adaptive
open Exponents SmoothProof

def U3 := [3,6,7,8,10,12,15,16,18]
def U4 := [4,7,11,12,14,16,18,22,25,28]
def U5 := [5,10,15,20,21,22,27]
def U6 := [6,11,16,21,27,30]

theorem axis3 : Ranks 2 3 0 (powers 2 U3) := by
  have hk : 3 ≤ 3 := by decide
  have a : mixed 3 0 ≤ 2 := (mixed_le_cutoff hk _).trans
    (by rw [cutoff,Nat.prime_three.minFac_eq]; decide)
  have b : mixed 3 1 ≤ 5 := (mixed_le_cutoff hk _).trans
    (by rw [cutoff,Nat.prime_three.minFac_eq]; decide)
  have c : mixed 3 2 ≤ 6 := (mixed_le_cutoff hk _).trans
    (by rw [cutoff,Nat.prime_three.minFac_eq]; decide)
  have d : mixed 3 3 ≤ 7 := by have := odd_next hk (by decide); omega
  exact ⟨dyadic hk a,dyadic hk b,dyadic hk c,dyadic hk d,
    dyadic hk Scan.three_five,dyadic hk Scan.three_six,dyadic hk (join hk c d),
    dyadic hk (join hk d d),dyadic hk (join hk d Scan.three_five),trivial⟩

theorem axis4 : Ranks 2 4 0 (powers 2 U4) := by
  have hk : 3 ≤ 4 := by decide
  obtain ⟨a,b,c,d,_⟩ := ranks4
  have x := Scan.four_seven
  have y := Scan.four_six
  have a' : mixed 4 0 ≤ 3 := (mixed_le_cutoff hk _).trans (by decide)
  have b' : mixed 4 1 ≤ 6 := (mixed_le_cutoff hk _).trans (by decide)
  have z := join hk x a'
  exact ⟨a,b,c,d,dyadic hk Scan.four_five,dyadic hk y,dyadic hk x,
    dyadic hk z,dyadic hk (join hk x b'),dyadic hk (join hk Scan.four_five Scan.four_five),trivial⟩

theorem axis5 : Ranks 2 5 0 (powers 2 U5) := ranks5

theorem axis6 : Ranks 2 6 0 (powers 2 U6) := by
  obtain ⟨a,b,_,_,e,f,_⟩ := ranks6
  exact ⟨a,b,dyadic (by decide) Scan.six_three,dyadic (by decide) Scan.six_four,e,f,trivial⟩

theorem certify {k : ℕ} {U K L : List ℕ} (hk : 3 ≤ k)
    (a : Ranks 2 k 0 (powers 2 U)) (base : Lower 6 k (cost K))
    (h : passes 2 3 (powers 2 U) (powers 3 U) K L = true) :
    Lower 6 k (cost L) :=
  two_faces Nat.prime_two Nat.prime_three (by decide) (by omega)
    (a.lower (by decide) (by omega))
    ((change_base Nat.prime_two Nat.prime_three hk a).lower (by decide) (by omega)) base h

theorem short {k t : ℕ} {U L : List ℕ} (hk : 3 ≤ k)
    (a : Ranks 2 k 0 (powers 2 U)) (b : Lower 6 k (cost L))
    (hK : ∀ x ∈ powers 2 U, 0 < x) (hL : ∀ x ∈ L, 0 < x)
    (balance : L.length = cost (powers 2 U) t + cost L (t/3)) :
    (two_loss t (powers 2 U) L : ℝ) ≤ Density.weight 6 * series (PrimeSet.tau 6 k) := by
  have ha := a.lower (by decide) (by omega)
  have h := propagate (p := 3) (M := 2) (t := t) (by decide) (by decide) (by decide) (by omega)
    ha (fun _ _ => rfl) b hK hL balance
  have hu := upper (by decide) (by omega) (splice_lower (t := t) (by omega) b)
  rw [← from_table (by decide) (by omega) ha hK] at h
  rw [show Density.weight 6 = 1/3 by norm_num [Density.weight,show Nat.totient 6 = 2 by decide]]
  norm_num only [Nat.cast_ofNat,show 3*2 = (6:ℕ) by decide] at h
  simp only [two_loss,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  linarith only [h,hu]

end MasterThesis.Simplex.Propagation.Adaptive
