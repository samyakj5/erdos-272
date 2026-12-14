module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1760 to 1779 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy176028 : Policy := ⟨1760, 1779, 26710, 197000, 15000, 95689, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c176028_28 : Covers policy176028 28 28 := by
  refine ⟨[(95516,5,1),
    (70044,6,1),
    (59780,6,1),
    (54761,6,1),
    (51778,6,1),
    (49752,7,1),
    (48259,7,1),
    (47184,7,1),
    (46437,7,1),
    (45490,5,1),
    (43527,5,1),
    (40362,5,1),
    (34798,5,1),
    (24949,5,1),
    (5791,5,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem c176028_29 : Covers policy176028 29 29 := by
  refine ⟨[(99123,5,1),
    (73697,6,1),
    (63762,7,1),
    (59072,7,1),
    (56546,7,1),
    (54121,5,1),
    (51006,5,1),
    (45826,5,1),
    (37921,5,1),
    (24905,5,1),
    (1339,5,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem table176028 : Table policy176028 28 29 := by
  intro h hh hm
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,c176028_28⟩
  exact ⟨_,_,by omega,by omega,c176028_29⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

