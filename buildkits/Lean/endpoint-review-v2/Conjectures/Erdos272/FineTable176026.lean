module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1760 to 1799 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy176026 : Policy := ⟨1760, 1799, 26710, 197000, 15000, 95015, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c176026_26 : Covers policy176026 26 26 := by
  refine ⟨[(95423,4,1),
    (67451,5,1),
    (56187,6,1),
    (49857,6,1),
    (45637,6,1),
    (42831,6,1),
    (40315,6,1),
    (38325,6,1),
    (36839,6,1),
    (35768,6,1),
    (34684,6,1),
    (33543,6,1),
    (32650,6,1),
    (32163,6,1),
    (31607,6,1),
    (31000,6,1),
    (30361,6,1),
    (29709,6,1),
    (28741,5,1),
    (26932,5,1),
    (22510,5,1),
    (12423,5,1),
    (0,3,1)],?_⟩
  decide +kernel

theorem table176026 : Table policy176026 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,c176026_26⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

