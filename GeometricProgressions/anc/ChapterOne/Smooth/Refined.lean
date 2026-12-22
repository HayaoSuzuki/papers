module
public import ChapterOne.Simplex.TailTables
public import ChapterOne.Smooth.Rank7At225

/-! Replace more of the lifted thresholds using certified ranks on the larger support. -/
@[expose] public section
namespace MasterThesis.Simplex.Tail
open SmoothProof

private theorem append_table {D j : ℕ} {l t : List ℕ} (h : Table D j l)
    (hn : Table D (j+l.length) t) : Table D j (l ++ t) := by
  induction l generalizing j with
  | nil => simpa using hn
  | cons x l ih =>
    rw [Table] at h
    simp only [List.length_cons, show j + (l.length+1) = j+1+l.length by omega] at hn
    exact ⟨h.1, ih h.2 hn⟩

def list5 := steps5 ++ [400,432,480,500]
def list7 := steps7 ++ [200,225]
def refined5 := replace 640 (extend 5 longer3 7) list5
def refined7 := replace 240 (extend 7 refined5 6) list7

theorem valid_refined5 : Valid (30^16) refined5 := by
  have h := valid3.extend_prime (by decide : Nat.Prime 5)
    (by decide : Nat.Coprime 5 (6^16)) (by decide : 7 ≤ 16)
  rw [show 6^16*5^16 = (30:ℕ)^16 by decide] at h
  have ht : Table (30^16) 0 list5 :=
    append_table SmoothProof.table5 ⟨bound_5_400,bound_5_432,bound_5_480,bound_5_500,trivial⟩
  exact h.replace_prefix ht.valid (by decide +kernel)

set_option maxRecDepth 6000 in
theorem valid_refined7 : Valid (210^16) refined7 := by
  have h := valid_refined5.extend_prime (by decide : Nat.Prime 7)
    (by decide : Nat.Coprime 7 (30^16)) (by decide : 6 ≤ 16)
  rw [show 30^16*7^16 = (210:ℕ)^16 by decide] at h
  have ht : Table (210^16) 0 list7 :=
    append_table SmoothProof.table7 ⟨bound_7_200,bound_7_225,trivial⟩
  exact h.replace_prefix ht.valid (by decide +kernel)

end MasterThesis.Simplex.Tail
