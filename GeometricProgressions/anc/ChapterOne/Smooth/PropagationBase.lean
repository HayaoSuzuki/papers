module
public import ChapterOne.Simplex.PropagationRanks
public import ChapterOne.Smooth.Fibres
public import ChapterOne.Section1_3.«1_4».Gaps

/-! Translate the triple certificates to the minimum cost on an unrestricted
smooth grid. Start on the axis of powers of three. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Propagation
open Finset SmoothProof Exponents

theorem of_valid {M : ℕ} {L : List ℕ} (h : Valid (M^16) L) :
    Lower M 3 (cost L) := by
  classical
  refine ⟨cost_mono L,fun t => ?_⟩
  obtain ⟨A,hf,he⟩ := PrimeSet.attained M t (by decide : 0 < 3)
  let B : Set ℕ := {x | PrimeSet.Smooth M x ∧ x ∈ A}
  have free : GPFree B 3 := by
    intro u r hr h₀ hu
    by_contra! all
    obtain ⟨i,hi,miss⟩ := hf u r ⟨u 1,u 0,(all 1 (by decide)).1,(all 0 (by decide)).1,
      hu 0 (by decide)⟩ hr h₀ hu
    exact miss (all i hi).2
  rw [← he]
  refine (h t B (avoid_of_free free)).trans (card_le_card ?_)
  intro x hx
  have unpack {C : Set ℕ} {s : Finset ℕ} (hh : x ∈ SmoothProof.holes C s) : x ∈ s ∧ x ∉ C :=
    mem_filter.mp hh
  obtain ⟨hx,miss⟩ := unpack hx
  obtain ⟨hxt,hd⟩ := mem_box.mp hx
  have hs : PrimeSet.Smooth M x := ⟨16,hd⟩
  exact mem_filter.mpr ⟨PrimeSet.grid_mem.mpr ⟨hxt,hs⟩,fun ha => miss ⟨hs,ha⟩⟩

def axis := [9,243,729,2187,59049,1594323,4782969,14348907,387420489]

private lemma ternary {j t : ℕ} (h : mixed 3 j ≤ t) : W (PrimeSet.tau 3 3) j ≤ 3^t := by
  rw [PrimeSet.W_prime Nat.prime_three (by decide)]
  exact Nat.pow_le_pow_right (by decide) h

theorem axis_lower : Lower 3 3 (cost axis) := by
  apply Ranks.lower (by decide) (by decide)
  have hk : 3 ≤ 3 := by decide
  have a : mixed 3 0 ≤ 2 := (mixed_le_cutoff hk _).trans
    (by rw [cutoff,Nat.prime_three.minFac_eq]; decide)
  have b : mixed 3 1 ≤ 5 := (mixed_le_cutoff hk _).trans
    (by rw [cutoff,Nat.prime_three.minFac_eq]; decide)
  have c : mixed 3 2 ≤ 6 := (mixed_le_cutoff hk _).trans
    (by rw [cutoff,Nat.prime_three.minFac_eq]; decide)
  have d : mixed 3 3 ≤ 7 := by have := odd_next hk (by decide); omega
  have e := join hk d a
  exact ⟨ternary a,ternary b,ternary c,ternary d,ternary e,
    ternary (join hk d b),ternary (join hk d c),ternary (join hk d d),
    ternary (join hk d e),trivial⟩

end MasterThesis.Simplex.Propagation
