module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1900 to 1999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy190024 : Policy := ⟨1900, 1999, 26500, 192000, 15000, 93500, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c190024_24 : Covers policy190024 24 24 := by
  refine ⟨[(84293,4,1),
    (56640,4,1),
    (43001,5,1),
    (34027,5,1),
    (26860,5,1),
    (20368,5,1),
    (13097,6,1),
    (3611,4,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem c190024_25 : Covers policy190024 25 25 := by
  refine ⟨[(87397,4,1),
    (58876,5,1),
    (46014,5,1),
    (38484,5,1),
    (33073,6,1),
    (27827,6,1),
    (22988,6,1),
    (17445,6,1),
    (11069,6,1),
    (0,3,1)],?_⟩
  decide +kernel

theorem c190024_26 : Covers policy190024 26 26 := by
  refine ⟨[(90767,4,1),
    (62050,5,1),
    (50166,5,1),
    (43319,6,1),
    (37810,6,1),
    (33653,6,1),
    (29911,6,1),
    (26460,6,1),
    (23260,6,1),
    (20037,6,1),
    (12643,5,1),
    (0,3,1)],?_⟩
  decide +kernel

theorem table190024 : Table policy190024 24 26 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,c190024_24⟩
  by_cases h25 : h ≤ 25
  · exact ⟨_,_,by omega,h25,c190024_25⟩
  exact ⟨_,_,by omega, by omega,c190024_26⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
