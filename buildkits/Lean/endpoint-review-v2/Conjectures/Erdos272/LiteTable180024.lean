module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1800 to 1849 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy180024 : Policy := ⟨1800, 1849, 26500, 192000, 15000, 94000, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c180024_24 : Covers policy180024 24 24 := by
  refine ⟨[(87320,4,1),
    (59447,5,1),
    (46849,5,1),
    (39347,5,1),
    (33381,5,1),
    (28540,5,1),
    (24255,6,1),
    (19809,6,1),
    (13988,6,1),
    (2754,4,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem c180024_25 : Covers policy180024 25 25 := by
  refine ⟨[(90663,4,1),
    (62541,5,1),
    (50662,5,1),
    (44176,5,1),
    (39714,6,1),
    (35649,6,1),
    (32169,6,1),
    (29065,6,1),
    (26072,6,1),
    (23289,6,1),
    (20183,6,1),
    (15164,4,1),
    (1105,4,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem c180024_26 : Covers policy180024 26 26 := by
  refine ⟨[(94681,4,1),
    (66607,5,1),
    (55049,6,1),
    (48574,6,1),
    (44193,6,1),
    (41307,6,1),
    (38714,6,1),
    (36414,6,1),
    (34700,6,1),
    (33250,6,1),
    (31909,6,1),
    (30904,6,1),
    (29786,6,1),
    (28567,6,1),
    (27814,6,1),
    (27283,5,1),
    (25619,5,1),
    (22043,5,1),
    (13477,5,1),
    (0,3,1)],?_⟩
  decide +kernel

theorem table180024 : Table policy180024 24 26 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,c180024_24⟩
  by_cases h25 : h ≤ 25
  · exact ⟨_,_,by omega,h25,c180024_25⟩
  exact ⟨_,_,by omega, by omega,c180024_26⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
