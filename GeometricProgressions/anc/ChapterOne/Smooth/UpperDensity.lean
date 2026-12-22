module
public import ChapterOne.Smooth.GeneralBound
public import ChapterOne.Simplex.Chains.PropagatedShort
public import ChapterOne.Simplex.Chains.ExtendedBounds
public import ChapterOne.Simplex.Chains.Comparison

@[expose] public section
namespace MasterThesis.Simplex

theorem small_lengths :
    alpha 3 < 0.764844850 ∧ alpha 4 < 0.916397828 ∧
    alpha 5 < 0.963795086 ∧ alpha 6 < 0.982798871 :=
  ⟨Chains.Lift.Propagated.alpha3, Chains.Lift.Propagated.alpha4,
   Chains.Lift.Propagated.alpha5, Chains.Lift.Propagated.alpha6⟩

end MasterThesis.Simplex
