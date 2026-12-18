module
public import ChapterOne.Smooth.GeneralBound
public import ChapterOne.Simplex.Chains.LiftBounds

@[expose] public section
namespace MasterThesis.Simplex

theorem small_lengths :
    alpha 3 < 0.768932912 ∧ alpha 4 < 0.917404225 ∧
    alpha 5 < 0.964369817 ∧ alpha 6 < 0.982942381 :=
  ⟨Chains.Lift.alpha3, Chains.Lift.alpha4, Chains.Lift.alpha5, Chains.Lift.alpha6⟩

end MasterThesis.Simplex
