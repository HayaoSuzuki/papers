module
public import MixedVanDerWaerden.StarTrace
meta import MixedVanDerWaerden.StarReplay

namespace MixedVanDerWaerden.Eight

set_option maxRecDepth 40000
set_option maxHeartbeats 0

public theorem separated_centres (D : StarData) (h : RowRules true D)
    (first : D.tag 0 0 0) (second : D.tag 0 1 2) : False := by
  star_conflict 1

public theorem separated_alternate (D : StarData) (h : RowRules true D)
    (first : ∀ i, D.tag 0 i 0) (second : D.tag 1 0 2) : False := by
  star_conflict 2

public theorem opposite_alternates (D : StarData) (h : RowRules true D)
    (first : ∀ i, D.tag 0 i 0) (second : ∀ i, D.tag 1 i 1) : False := by
  star_conflict 3

public theorem one_change (D : StarData) (h : RowRules false D)
    (first : Aligned D 1) : False := by
  star_conflict 4

public theorem two_changes (D : StarData) (h : RowRules false D)
    (first : Aligned D 2) : False := by
  star_conflict 5

end MixedVanDerWaerden.Eight
