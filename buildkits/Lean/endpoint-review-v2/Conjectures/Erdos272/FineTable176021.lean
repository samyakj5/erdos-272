module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1760 to 1799 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy176021 : Policy := ⟨1760, 1799, 26710, 197000, 15000, 93444, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c176021_21 : Covers policy176021 21 21 := by
  refine ⟨[(108005,2,5),
    (78330,3,6),
    (64940,3,9),
    (54764,4,14),
    (46981,4,18),
    (41196,4,21),
    (36182,4,24),
    (31641,4,31),
    (28066,4,31),
    (25180,4,24),
    (22244,4,27),
    (19381,5,27),
    (16867,5,27),
    (13962,5,18),
    (11992,5,16),
    (9892,5,16),
    (7653,5,16),
    (5243,5,16),
    (0,3,12)],?_⟩
  decide +kernel

theorem c176021_22 : Covers policy176021 22 22 := by
  refine ⟨[(117453,2,5),
    (83017,3,8),
    (65835,4,12),
    (57241,4,14),
    (50863,4,21),
    (44674,4,31),
    (39751,4,44),
    (36231,5,39),
    (33205,5,44),
    (30081,5,44),
    (27744,5,39),
    (24658,5,44),
    (21846,5,44),
    (19373,5,35),
    (16715,5,31),
    (14484,5,31),
    (11777,5,21),
    (10105,5,18),
    (7992,4,18),
    (3985,3,14),
    (0,2,7)],?_⟩
  decide +kernel

theorem c176021_23 : Covers policy176021 23 23 := by
  refine ⟨[(105605,3,5),
    (81694,4,6),
    (67134,4,12),
    (59436,4,16),
    (52440,4,31),
    (47065,5,35),
    (43205,5,39),
    (39427,5,44),
    (36993,5,44),
    (35320,5,44),
    (33707,5,44),
    (32248,5,44),
    (30754,5,44),
    (29903,5,44),
    (29405,5,44),
    (28630,5,39),
    (27940,5,44),
    (26936,5,44),
    (26318,5,39),
    (25269,5,44),
    (24579,5,44),
    (23933,5,39),
    (22990,5,44),
    (22326,5,44),
    (21845,5,44),
    (20712,5,44),
    (19915,5,44),
    (19227,5,39),
    (18714,5,39),
    (17807,5,44),
    (16406,5,44),
    (14545,5,44),
    (12465,6,39),
    (10859,4,16),
    (7700,4,14),
    (0,3,12)],?_⟩
  decide +kernel

theorem table176021 : Table policy176021 21 23 := by
  intro h hh hm
  by_cases h21 : h ≤ 21
  · exact ⟨_,_,by omega,h21,c176021_21⟩
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,c176021_22⟩
  exact ⟨_,_,by omega,by omega,c176021_23⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

