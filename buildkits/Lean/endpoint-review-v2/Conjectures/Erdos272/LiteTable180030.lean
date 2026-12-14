module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1800 to 1999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy180030 : Policy := ⟨1800, 1999, 26500, 192000, 15000, 95000, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c180030_30 : Covers policy180030 30 30 := by
  refine ⟨[(128298,5,3),
    (106585,6,5),
    (89417,6,9),
    (79225,6,16),
    (72454,7,24),
    (68597,7,27),
    (65955,7,35),
    (64077,7,44),
    (63349,6,44),
    (62755,6,44),
    (62035,6,44),
    (61420,6,44),
    (60914,6,44),
    (60465,6,39),
    (60083,6,39),
    (58980,6,44),
    (58009,6,44),
    (57040,6,39),
    (56202,6,39),
    (54954,6,44),
    (53888,6,39),
    (52655,6,39),
    (50953,6,44),
    (49360,5,39),
    (47379,5,31),
    (43645,5,44),
    (39108,5,24),
    (33820,5,16),
    (26347,5,10),
    (12187,4,14),
    (0,3,6)],?_⟩
  decide +kernel

theorem c180030_31 : Covers policy180030 31 32 := by
  refine ⟨[(139798,5,3),
    (117950,6,5),
    (99995,7,10),
    (90911,7,14),
    (85185,7,21),
    (81148,7,35),
    (77896,6,44),
    (75100,6,44),
    (72476,6,44),
    (70037,6,44),
    (67950,6,44),
    (65314,6,44),
    (62825,6,35),
    (59969,6,31),
    (57421,5,24),
    (53372,5,31),
    (47841,5,27),
    (42474,5,14),
    (35294,5,14),
    (23404,5,10),
    (3991,4,12),
    (0,1,2)],?_⟩
  decide +kernel

theorem c180030_33 : Covers policy180030 33 41 := by
  refine ⟨[(183366,6,3),
    (168791,6,5),
    (153888,7,9),
    (143744,7,9),
    (134459,6,14),
    (126328,6,16),
    (118590,6,21),
    (108605,6,16),
    (98996,6,16),
    (89403,6,16),
    (80006,6,16),
    (70973,6,14),
    (63315,5,10),
    (53744,6,10),
    (41599,5,12),
    (24833,5,9),
    (1006,4,10),
    (0,1,2)],?_⟩
  decide +kernel

theorem c180030_42 : Covers policy180030 42 50 := by
  refine ⟨[(114088,6,3),
    (67627,6,3),
    (25156,5,5),
    (0,3,4)],?_⟩
  decide +kernel

theorem c180030_51 : Covers policy180030 51 79 := by
  refine ⟨[(95720,5,2),
    (29339,5,3),
    (356,2,3),
    (0,1,2)],?_⟩
  decide +kernel

theorem table180030 : Table policy180030 30 79 := by
  intro h hh hm
  by_cases h30 : h ≤ 30
  · exact ⟨_,_,by omega,h30,c180030_30⟩
  by_cases h31 : h ≤ 32
  · exact ⟨_,_,by omega,h31,c180030_31⟩
  by_cases h33 : h ≤ 41
  · exact ⟨_,_,by omega,h33,c180030_33⟩
  by_cases h42 : h ≤ 50
  · exact ⟨_,_,by omega,h42,c180030_42⟩
  exact ⟨_,_,by omega, by omega,c180030_51⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
