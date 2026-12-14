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

def policy185027 : Policy := ⟨1850, 1899, 26500, 192000, 15000, 94900, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c185027_27 : Covers policy185027 27 27 := by
  refine ⟨[(89048,5,1),
    (62819,6,1),
    (51249,6,1),
    (44470,6,1),
    (39794,6,1),
    (36268,6,1),
    (33561,6,1),
    (31619,6,1),
    (28493,5,1),
    (22265,5,1),
    (8495,5,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem c185027_28 : Covers policy185027 28 28 := by
  refine ⟨[(91963,5,1),
    (65654,6,1),
    (54823,6,1),
    (49161,6,1),
    (45707,6,1),
    (43152,6,1),
    (41411,7,1),
    (39466,7,1),
    (37614,5,1),
    (34089,5,1),
    (27524,5,1),
    (14785,5,1),
    (0,3,1)],?_⟩
  decide +kernel

theorem c185027_29 : Covers policy185027 29 29 := by
  refine ⟨[(95363,5,1),
    (69201,6,1),
    (59039,6,1),
    (53317,7,1),
    (49676,7,1),
    (47509,7,1),
    (44730,5,1),
    (40222,5,1),
    (32549,5,1),
    (19260,5,1),
    (0,4,1)],?_⟩
  decide +kernel

theorem table185027 : Table policy185027 27 29 := by
  intro h hh hm
  by_cases h27 : h ≤ 27
  · exact ⟨_,_,by omega,h27,c185027_27⟩
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,c185027_28⟩
  exact ⟨_,_,by omega, by omega,c185027_29⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
