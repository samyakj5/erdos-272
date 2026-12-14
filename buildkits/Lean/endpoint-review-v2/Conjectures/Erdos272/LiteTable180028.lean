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

def policy180028 : Policy := ⟨1800, 1849, 26500, 192000, 15000, 95300, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c180028_28 : Covers policy180028 28 28 := by
  refine ⟨[(94779,5,1),
    (69273,6,1),
    (59085,6,1),
    (53890,6,1),
    (51121,6,1),
    (48951,6,1),
    (47611,7,1),
    (46357,7,1),
    (45342,7,1),
    (44643,7,1),
    (44334,7,1),
    (44186,7,1),
    (44109,7,1),
    (44078,7,1),
    (43851,7,1),
    (43524,7,1),
    (43113,7,1),
    (42217,5,1),
    (40876,5,1),
    (38615,5,1),
    (34509,5,1),
    (26758,5,1),
    (11691,5,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem c180028_29 : Covers policy180028 29 29 := by
  refine ⟨[(98395,5,1),
    (72702,6,1),
    (63249,6,1),
    (57828,7,1),
    (54931,7,1),
    (52706,7,1),
    (51362,7,1),
    (49925,5,1),
    (47086,5,1),
    (42992,5,1),
    (36075,5,1),
    (23994,5,1),
    (1667,5,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem table180028 : Table policy180028 28 29 := by
  intro h hh hm
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,c180028_28⟩
  exact ⟨_,_,by omega, by omega,c180028_29⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
