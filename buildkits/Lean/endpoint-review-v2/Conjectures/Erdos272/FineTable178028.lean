module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1780 to 1799 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy178028 : Policy := ⟨1780, 1799, 26710, 197000, 15000, 95666, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c178028_28 : Covers policy178028 28 28 := by
  refine ⟨[(93918,5,1),
    (68188,6,1),
    (57817,6,1),
    (52644,6,1),
    (49542,6,1),
    (47323,7,1),
    (45438,7,1),
    (44417,5,1),
    (42018,5,1),
    (38234,5,1),
    (31592,5,1),
    (19410,5,1),
    (0,4,1)],?_⟩
  decide +kernel

theorem c178028_29 : Covers policy178028 29 29 := by
  refine ⟨[(97692,5,1),
    (71871,6,1),
    (61980,7,1),
    (56653,7,1),
    (53627,7,1),
    (50676,5,1),
    (45906,5,1),
    (38334,5,1),
    (25794,5,1),
    (3145,5,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem table178028 : Table policy178028 28 29 := by
  intro h hh hm
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,c178028_28⟩
  exact ⟨_,_,by omega,by omega,c178028_29⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

