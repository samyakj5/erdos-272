module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1760 to 1769 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy176027 : Policy := ⟨1760, 1769, 26710, 197000, 15000, 95461, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c176027_27 : Covers policy176027 27 27 := by
  refine ⟨[(91809,5,1),
    (66344,6,1),
    (55690,6,1),
    (49782,6,1),
    (46200,6,1),
    (43469,6,1),
    (41801,6,1),
    (40532,6,1),
    (39484,6,1),
    (38990,6,1),
    (38223,6,1),
    (37143,5,1),
    (35099,5,1),
    (31460,5,1),
    (24361,5,1),
    (9657,5,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem table176027 : Table policy176027 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,c176027_27⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

