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

def policy180021 : Policy := ⟨1800, 1999, 26500, 192000, 15000, 92500, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c180021_21 : Covers policy180021 21 21 := by
  refine ⟨[(105882,2,5),
    (76633,3,6),
    (63120,3,9),
    (53307,4,14),
    (45614,4,18),
    (39799,4,21),
    (34748,4,24),
    (30130,4,31),
    (26398,4,31),
    (23358,4,24),
    (20198,4,27),
    (17025,5,27),
    (14655,5,16),
    (12258,5,16),
    (9773,5,16),
    (7091,5,16),
    (4184,5,16),
    (0,3,12)],?_⟩
  decide +kernel

theorem c180021_22 : Covers policy180021 22 22 := by
  refine ⟨[(115040,2,5),
    (80842,3,8),
    (62997,4,12),
    (55295,4,14),
    (48782,4,18),
    (43668,4,21),
    (39043,4,31),
    (35430,4,35),
    (32423,4,39),
    (29279,5,35),
    (25821,5,39),
    (22756,5,39),
    (20371,5,27),
    (16909,5,31),
    (14873,5,18),
    (12686,5,18),
    (10412,5,18),
    (8075,5,18),
    (6165,4,16),
    (327,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem c180021_23 : Covers policy180021 23 23 := by
  refine ⟨[(103920,3,5),
    (80088,4,6),
    (65542,4,12),
    (57770,4,16),
    (52059,4,24),
    (47597,4,31),
    (42579,5,39),
    (38331,5,44),
    (35569,5,39),
    (33040,5,44),
    (31391,5,35),
    (29468,5,44),
    (27865,5,39),
    (26106,5,44),
    (24332,5,44),
    (22490,5,44),
    (21199,5,44),
    (19494,5,44),
    (18151,5,39),
    (16332,5,35),
    (13885,5,39),
    (12237,6,35),
    (10221,5,24),
    (8266,4,16),
    (3499,4,14),
    (0,2,6)],?_⟩
  decide +kernel

theorem table180021 : Table policy180021 21 23 := by
  intro h hh hm
  by_cases h21 : h ≤ 21
  · exact ⟨_,_,by omega,h21,c180021_21⟩
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,c180021_22⟩
  exact ⟨_,_,by omega, by omega,c180021_23⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
