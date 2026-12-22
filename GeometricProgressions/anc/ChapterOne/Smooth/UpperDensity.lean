module
public import ChapterOne.Smooth.GeneralBound
public import ChapterOne.Simplex.Chains.PropagatedShort
public import ChapterOne.Simplex.Chains.SeparateBounds
public import ChapterOne.Simplex.Chains.ExtendedBounds
public import ChapterOne.Simplex.Chains.Comparison

@[expose] public section
namespace MasterThesis.Simplex

theorem small_lengths :
    alpha 3 < 0.764790213 ∧ alpha 4 < 0.916396370 ∧
    alpha 5 < 0.963795053 ∧ alpha 6 < 0.982798870 :=
  ⟨Chains.Lift.Separate.alpha3, Chains.Lift.Separate.alpha4,
   Chains.Lift.Separate.alpha5, Chains.Lift.Separate.alpha6⟩

end MasterThesis.Simplex
