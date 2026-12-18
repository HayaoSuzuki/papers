module
public import ChapterOne.Smooth.Schedule
public import ChapterOne.Smooth.Table7

@[expose] public section
namespace MasterThesis.SmoothProof

theorem table3 : Table (6^16) 0 steps3 := by
  simp only [steps3, Table]
  exact ⟨bound_3_4, bound_3_9, bound_3_16, bound_3_18, bound_3_32,
    bound_3_36, bound_3_64, bound_3_81, bound_3_96, bound_3_128,
    bound_3_144, bound_3_192, bound_3_243, bound_3_256, bound_3_288,
    bound_3_384, bound_3_486, bound_3_512, bound_3_576, bound_3_729,
    bound_3_864, bound_3_972, bound_3_1024, bound_3_1296, bound_3_1458,
    bound_3_1728, bound_3_1944, bound_3_2048, bound_3_2304, bound_3_2592, trivial⟩

theorem table5 : Table (30^16) 0 steps5 := by
  simp only [steps5, Table]
  exact ⟨bound_5_4, bound_5_9, bound_5_16, bound_5_18, bound_5_20,
    bound_5_25, bound_5_32, bound_5_36, bound_5_50, bound_5_60,
    bound_5_64, bound_5_75, bound_5_80, bound_5_96, bound_5_100,
    bound_5_108, bound_5_128, bound_5_144, bound_5_150, bound_5_160,
    bound_5_192, bound_5_200, bound_5_225, bound_5_240, bound_5_243,
    bound_5_256, bound_5_300, bound_5_320, bound_5_324, bound_5_384, trivial⟩

theorem table7 : Table (210^16) 0 steps7 := by
  simp only [steps7, Table]
  exact ⟨bound_7_4, bound_7_9, bound_7_16, bound_7_18, bound_7_20,
    bound_7_25, bound_7_28, bound_7_32, bound_7_36, bound_7_49,
    bound_7_50, bound_7_60, bound_7_64, bound_7_72, bound_7_75,
    bound_7_81, bound_7_96, bound_7_98, bound_7_100, bound_7_108,
    bound_7_112, bound_7_126, bound_7_128, bound_7_144, bound_7_147,
    bound_7_150, bound_7_160, bound_7_175, bound_7_192, bound_7_196, trivial⟩

def five := replace 486 (extend 5 steps3 7) steps5
def seven := replace 224 (extend 7 five 6) steps7

theorem valid_five : Valid (30^16) five := by
  have h := table3.valid.extend_prime (by decide : Nat.Prime 5)
    (by decide : Nat.Coprime 5 (6^16)) (by decide : 7 ≤ 16)
  rw [show 6^16*5^16 = (30:ℕ)^16 by decide] at h
  exact h.replace_prefix table5.valid (by decide +kernel)

set_option maxRecDepth 5000 in
theorem valid_seven : Valid (210^16) seven := by
  have h := valid_five.extend_prime (by decide : Nat.Prime 7)
    (by decide : Nat.Coprime 7 (30^16)) (by decide : 6 ≤ 16)
  rw [show 30^16*7^16 = (210:ℕ)^16 by decide] at h
  exact h.replace_prefix table7.valid (by decide +kernel)

end MasterThesis.SmoothProof
