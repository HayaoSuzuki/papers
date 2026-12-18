module
public import ChapterOne.Simplex.Quiet
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Across
open Finset Density

def fiveSeven : PrimeSupport.Outside 6 :=
  ⟨5,7,by decide,by decide,by decide,by decide,by decide,by decide⟩

def four : Labels := {(1,8),(2,8),(3,24),(6,24),(9,27)}
def five : Labels := {(1,16),(2,16),(3,48),(4,16),(6,48),(9,81),(12,48),(18,144)}
def six : Labels :=
  {(1,32),(2,32),(3,96),(4,32),(6,96),(9,243),(12,96),(18,288),(27,243),(36,288),(54,486)}

private theorem phi6 : Nat.totient 6 = 2 := by decide
private theorem phi30 : Nat.totient 30 = 8 := by decide

variable {A : Set ℕ}

set_option maxHeartbeats 2000000 in
theorem bound_four (hf : GPFree A 4) : upperDensity A ≤ 22032796003/24004512000 := by
  have hv : Valid fiveSeven 3 four := valid_of_pow (e := 16) (by decide +kernel) (by decide +kernel)
  have ht : ∀ l ∈ four, test 3 l.1 l.2 3 = true := by decide +kernel
  refine (table_boost (by decide) hf table4 hv (fun l hl => quiet_of_test (ht l hl))).trans ?_
  norm_num [Numeric.mass,weight,gain,mass,fiveSeven,four,Finset.sum_insert,phi6,phi30]

set_option maxHeartbeats 2000000 in
theorem bound_five (hf : GPFree A 5) : upperDensity A ≤ 900290585597/933508800000 := by
  have hv : Valid fiveSeven 4 five := valid_of_pow (e := 16) (by decide +kernel) (by decide +kernel)
  have ht : ∀ l ∈ five, test 4 l.1 l.2 4 = true := by decide +kernel
  refine (table_boost (by decide) hf table5 hv (fun l hl => quiet_of_test (ht l hl))).trans ?_
  norm_num [Numeric.mass,weight,gain,mass,fiveSeven,five,Finset.sum_insert,phi6,phi30]

set_option maxHeartbeats 2000000 in
theorem bound_six (hf : GPFree A 6) : upperDensity A ≤ 48173488048969/49009212000000 := by
  have hv : Valid fiveSeven 5 six := valid_of_pow (e := 16) (by decide +kernel) (by decide +kernel)
  have ht : ∀ l ∈ six, test 5 l.1 l.2 4 = true := by decide +kernel
  refine (table_boost (by decide) hf table6 hv (fun l hl => quiet_of_test (ht l hl))).trans ?_
  norm_num [Numeric.mass,weight,gain,mass,fiveSeven,six,Finset.sum_insert,phi6,phi30]

theorem decimals :
    (22032796003/24004512000 : ℝ) < 0.917860609 ∧
    (900290585597/933508800000 : ℝ) < 0.964415746 ∧
    (48173488048969/49009212000000 : ℝ) < 0.982947616 := by norm_num

end MasterThesis.Simplex.Across
