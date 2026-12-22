module
public import ChapterOne.Smooth.GeneralBound
public import ChapterOne.Simplex.Chains.ExtendedBounds
public import ChapterOne.Simplex.Chains.Comparison

@[expose] public section
namespace MasterThesis.Simplex

theorem small_lengths :
    alpha 3 < 0.767829666 ∧ alpha 4 < 0.916415177 ∧
    alpha 5 < 0.963827280 ∧ alpha 6 < 0.982806748 :=
  ⟨Chains.Lift.Extended.alpha3, Chains.Lift.Extended.alpha4,
   Chains.Lift.Extended.alpha5, Chains.Lift.Extended.alpha6⟩

end MasterThesis.Simplex
