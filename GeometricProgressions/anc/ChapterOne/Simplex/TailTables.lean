module
public import ChapterOne.Simplex.Tail

/-! Certificates beyond the last threshold of each finite table. -/
@[expose] public section
namespace MasterThesis.Simplex.Tail
open SmoothProof

def lines3 : List Line := [
  ⟨48,8,9⟩,⟨64,8,9⟩,⟨729,2,3⟩,⟨96,8,9⟩,⟨128,8,9⟩,
  ⟨1458,2,3⟩,⟨192,8,9⟩,⟨256,8,9⟩,⟨2916,2,3⟩,⟨27,27,32⟩,
  ⟨6,64,81⟩,⟨512,8,9⟩,⟨729,8,9⟩,⟨768,8,9⟩,⟨1024,8,9⟩,
  ⟨108,27,32⟩,⟨34992,1,2⟩,⟨144,27,32⟩,⟨3,243,256⟩]

set_option maxHeartbeats 2000000 in
theorem pack3 : Packing 2 (6^16) 2592 lines3 := by decide +kernel

def longer3 := steps3 ++ lines3.map (last 2)
def longer5 := replace 486 (extend 5 longer3 7) steps5
def longer7 := replace 224 (extend 7 longer5 6) steps7

theorem valid3 : Valid (6^16) longer3 :=
  triples SmoothProof.table3.valid (by decide +kernel) pack3

theorem valid5 : Valid (30^16) longer5 := by
  have h := valid3.extend_prime (by decide : Nat.Prime 5)
    (by decide : Nat.Coprime 5 (6^16)) (by decide : 7 ≤ 16)
  rw [show 6^16*5^16 = (30:ℕ)^16 by decide] at h
  exact h.replace_prefix SmoothProof.table5.valid (by decide +kernel)

set_option maxRecDepth 6000 in
theorem valid7 : Valid (210^16) longer7 := by
  have h := valid5.extend_prime (by decide : Nat.Prime 7)
    (by decide : Nat.Coprime 7 (30^16)) (by decide : 6 ≤ 16)
  rw [show 30^16*7^16 = (210:ℕ)^16 by decide] at h
  exact h.replace_prefix SmoothProof.table7.valid (by decide +kernel)

def lines4 : List Line := [
  ⟨2,8,9⟩,⟨3,8,9⟩,⟨4,8,9⟩,⟨6,8,9⟩,⟨8,8,9⟩,
  ⟨12,8,9⟩,⟨18,8,9⟩,⟨24,8,9⟩,⟨36,8,9⟩,⟨54,8,9⟩,
  ⟨72,8,9⟩,⟨108,8,9⟩,⟨162,8,9⟩,⟨216,8,9⟩,⟨6561,1,3⟩]

set_option maxHeartbeats 2000000 in
theorem pack4 : Packing 3 (6^12) 972 lines4 := by decide +kernel

theorem extended4 : Numeric.Table 4 0
    ([8,24,48,54,81,128,192,243,384,486,729,768,972] ++ lines4.map (last 3)) :=
  longer Simplex.table4 (by decide +kernel) pack4 (by decide +kernel) (by decide +kernel)

def lines5 : List Line := [
  ⟨12,3,4⟩,⟨18,3,4⟩,⟨27,3,4⟩,⟨54,3,4⟩,⟨81,3,4⟩,
  ⟨162,3,4⟩,⟨243,3,4⟩,⟨486,3,4⟩,⟨2048,1,3⟩,⟨729,3,4⟩]

set_option maxHeartbeats 2000000 in
theorem pack5 : Packing 4 (6^12) 768 lines5 := by decide +kernel

theorem extended5 : Numeric.Table 5 0
    ([16,48,96,162,324,512,768] ++ lines5.map (last 4)) :=
  longer Simplex.table5 (by decide +kernel) pack5 (by decide +kernel) (by decide +kernel)

def lines6 : List Line := [
  ⟨18,3,4⟩,⟨27,3,4⟩,⟨54,3,4⟩,⟨81,3,4⟩,⟨162,3,4⟩]

set_option maxHeartbeats 2000000 in
theorem pack6 : Packing 5 (6^12) 3072 lines6 := by decide +kernel

theorem extended6 : Numeric.Table 6 0
    ([32,96,243,486,972,1024,1944,2592,3072] ++ lines6.map (last 5)) :=
  longer Simplex.table6 (by decide +kernel) pack6 (by decide +kernel) (by decide +kernel)

end MasterThesis.Simplex.Tail
