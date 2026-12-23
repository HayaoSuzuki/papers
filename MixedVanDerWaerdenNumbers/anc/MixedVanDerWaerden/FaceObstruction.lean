module
public import MixedVanDerWaerden.FaceTrace
meta import MixedVanDerWaerden.FaceReplay

namespace MixedVanDerWaerden.Eight
-- The long chains of lets are kernel-checked ordinary proof terms.
set_option maxRecDepth 20000
set_option maxHeartbeats 0

public theorem obstructionOne (P : ℕ → Prop) (h : Rules P)
    (p0 : P 0) (p1 : P 1171) : False := by
  face_conflict "Eight1.rup"

public theorem obstructionTwo (P : ℕ → Prop) (h : Rules P)
    (p0 : P 0) (p1 : P 1179) : False := by
  face_conflict "Eight3.rup"

end MixedVanDerWaerden.Eight
