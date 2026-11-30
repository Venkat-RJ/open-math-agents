import Replay

namespace PegCross
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A complete center-to-center play. Each integer encodes its start and direction. -/
def moves1 : List Move :=
  ([
  40,62,8,19,71,58,73,83,93,8,86,93,103,111,101,16,121,36,114,127,
  157,139,177,92,187,177,118,126,72,135,153
  ] : List ℕ).map (unpack 1)

theorem win1 : Relation.ReflTransGen (BoardJump 1) (start 1) {(0,0)} := by
  apply central_win (moves := moves1)
  decide +kernel

#print axioms win1
end PegCross
