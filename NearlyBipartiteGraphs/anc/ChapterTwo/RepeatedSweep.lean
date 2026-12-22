module
public import ChapterTwo.NearCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m q L : ℕ} {C : ℤ → V}

lemma early_room (hm : 41 ≤ m) : Room m 2 35 ∧ Room m 3 40 := by
  constructor
  · refine ⟨by decide,by omega,?_⟩
    intro j _ short
    have hj : 4 ≤ j := by omega
    have : 4*j ≤ j^2 := by simpa [sq] using Nat.mul_le_mul_right j hj
    omega
  · refine ⟨by decide,by omega,?_⟩
    intro j _ short
    have hj : 4 ≤ j := by omega
    have : 4*j ≤ j^2 := by simpa [sq] using Nat.mul_le_mul_right j hj
    omega

lemma sixth_room (hm : 221 ≤ m) : Room m (m/6) 35 ∧ Room m (m/6+1) 40 := by
  constructor
  · refine ⟨by decide,by omega,?_⟩
    intro j _ short
    by_cases small : j ≤ 9
    · have eq : j = 9 := by omega
      subst j
      omega
    have hj : 10 ≤ j := by omega
    have : 10*j ≤ j^2 := by simpa [sq] using Nat.mul_le_mul_right j hj
    omega
  · refine ⟨by decide,by omega,?_⟩
    intro j _ short
    have hj : 9 ≤ j := by omega
    have : 9*j ≤ j^2 := by simpa [sq] using Nat.mul_le_mul_right j hj
    omega

lemma Room.lower {K r : ℕ} (room : Room m r K) (le : q ≤ r) : Room m q K :=
  ⟨room.1,by have := room.2.1; omega,fun j hj h => room.2.2 j hj (by omega)⟩

variable [Fintype V] [NeZero m]

lemma scaled_sweep (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) {K : ℕ} (space : Room m q K)
    (size : 53*m*leftOver G C m q ≤ 56*Fintype.card V)
    (allow : 53*m*(40*leftOver G C m q + K*leftOver G C m (q+1)) ≤
      53*m*(40*leftOver G C m (q+1)) + 1960*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  let D := (Fintype.card V:ℝ)/m
  have step : 53*(leftOver G C m q:ℝ) ≤ 56*D := by
    unfold D
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have e : 53*(m:ℝ)*leftOver G C m q ≤ 56*Fintype.card V := by exact_mod_cast size
    linarith
  apply priced_sweep h hg ho hm space (by positivity : (0:ℝ) ≤ (45/53)*D)
  · change _ ≤ D^2
    linarith only [pow_le_pow_left₀ (by positivity) step 2]
  have e : 53*(m:ℝ)*(40*leftOver G C m q + K*leftOver G C m (q+1)) ≤
      53*(m:ℝ)*(40*leftOver G C m (q+1)) + 1960*Fintype.card V := by exact_mod_cast allow
  change _ ≤ _ + 20*(D+_)
  have eq : D*m = Fintype.card V := div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
  linarith only [e,eq]

/-- A failed test incurs a deficit at the next depth that is eight times as large. -/
theorem repeated_sweep (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (steps : ∀ i < L, Room m (q+i) 35) (last : Room m (q+L) 40)
    (few : 53*m*leftOver G C m q*8^L + 7*Fintype.card V ≤ 56*Fintype.card V*8^L) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  induction L generalizing q with
  | zero =>
    simp only [pow_zero,mul_one] at few
    exact scaled_sweep (q:=q) h hg ho hm last (by omega) (by linarith only [few])
  | succ L ih =>
    have size : 53*m*leftOver G C m q ≤ 56*Fintype.card V :=
      le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) few) (by positivity)
    by_cases test : 424*m*leftOver G C m q ≤ 53*m*leftOver G C m (q+1) + 392*Fintype.card V
    · exact scaled_sweep (q:=q) h hg ho hm (steps 0 (by omega)) size (by linarith only [test])
    apply ih (q:=q+1)
    · intro i hi
      rw [show q+1+i = q+(i+1) by omega]
      exact steps _ (by omega)
    · rwa [show q+1+L = q+(L+1) by omega]
    · rw [pow_succ] at few
      linarith only [few,Nat.mul_lt_mul_of_pos_right (not_le.mp test) (by positivity : 0 < 8^L)]

theorem two_depths (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (space : Room m q 35 ∧ Room m (q+1) 40)
    (few : 424*m*leftOver G C m q ≤ 441*Fintype.card V) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) := by
  apply repeated_sweep h hg ho hm _ space.2
  · norm_num
    linarith only [few]
  intro i hi
  obtain rfl : i = 0 := by omega
  exact space.1

theorem long_sweep (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 221 ≤ m) (depth : q+L ≤ m/6+1)
    (few : 53*m*leftOver G C m q*8^L + 7*Fintype.card V ≤ 56*Fintype.card V*8^L) :
    Covered G true (((Fintype.card V:ℝ)/m)^2) :=
  repeated_sweep h hg ho (by omega) (fun _ hi => (sixth_room hm).1.lower (by omega))
    ((sixth_room hm).2.lower depth) few

end MasterThesis.Layers.Bridge.Rim
