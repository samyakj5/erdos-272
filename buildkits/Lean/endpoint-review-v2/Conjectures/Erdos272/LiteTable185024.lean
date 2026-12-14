module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1850 to 1899 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy185024 : Policy := ⟨1850, 1899, 26500, 192000, 15000, 94000, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c185024_24 : Covers policy185024 24 24 := by
  refine ⟨[(84365,4,1),
    (55964,5,1),
    (42735,5,1),
    (33990,5,1),
    (27078,5,1),
    (21109,6,1),
    (14173,6,1),
    (4145,4,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem c185024_25 : Covers policy185024 25 25 := by
  refine ⟨[(87455,4,1),
    (58765,5,1),
    (46323,5,1),
    (39186,5,1),
    (33155,6,1),
    (28026,6,1),
    (23061,6,1),
    (17754,6,1),
    (9467,4,1),
    (0,3,1)],?_⟩
  decide +kernel

theorem c185024_26 : Covers policy185024 26 26 := by
  refine ⟨[(91492,4,1),
    (62694,5,1),
    (50986,6,1),
    (43621,6,1),
    (38506,6,1),
    (34321,6,1),
    (30885,6,1),
    (27886,6,1),
    (25010,6,1),
    (21587,5,1),
    (13256,5,1),
    (0,3,1)],?_⟩
  decide +kernel

theorem table185024 : Table policy185024 24 26 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,c185024_24⟩
  by_cases h25 : h ≤ 25
  · exact ⟨_,_,by omega,h25,c185024_25⟩
  exact ⟨_,_,by omega, by omega,c185024_26⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
