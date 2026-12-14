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

def policy176017 : Policy := ⟨1760, 1799, 26710, 197000, 15000, 92046, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c176017_17 : Covers policy176017 17 17 := by
  refine ⟨[(77128,1,2),
    (50045,2,9),
    (39762,2,12),
    (33997,3,8),
    (26764,3,10),
    (20505,3,12),
    (13713,3,14),
    (8271,3,14),
    (3686,3,14),
    (0,3,14)],?_⟩
  decide +kernel

theorem c176017_18 : Covers policy176017 18 18 := by
  refine ⟨[(97546,1,2),
    (63779,2,7),
    (49268,3,10),
    (39593,3,14),
    (32707,3,16),
    (28881,3,10),
    (25076,3,12),
    (20767,3,14),
    (17422,3,14),
    (14077,4,14),
    (10684,4,14),
    (7277,4,14),
    (3729,4,14),
    (0,4,14)],?_⟩
  decide +kernel

theorem c176017_19 : Covers policy176017 19 19 := by
  refine ⟨[(93582,2,5),
    (69424,2,9),
    (55474,3,9),
    (47005,3,12),
    (41755,3,14),
    (34960,3,24),
    (30750,4,18),
    (28066,3,21),
    (24210,4,21),
    (19350,4,24),
    (16714,4,14),
    (14303,4,14),
    (12113,4,14),
    (10088,4,14),
    (8185,4,14),
    (6391,4,14),
    (4651,4,14),
    (2940,4,14),
    (0,2,12)],?_⟩
  decide +kernel

theorem c176017_20 : Covers policy176017 20 20 := by
  refine ⟨[(100962,2,5),
    (68601,3,10),
    (57560,3,10),
    (50757,3,16),
    (45099,4,18),
    (39807,4,21),
    (34753,4,24),
    (30541,4,27),
    (27325,4,21),
    (23318,4,24),
    (20634,4,24),
    (18189,4,16),
    (16032,4,16),
    (14063,4,16),
    (12279,4,16),
    (10708,4,16),
    (8921,5,16),
    (6793,5,16),
    (4298,5,16),
    (0,3,14)],?_⟩
  decide +kernel

theorem table176017 : Table policy176017 17 20 := by
  intro h hh hm
  by_cases h17 : h ≤ 17
  · exact ⟨_,_,by omega,h17,c176017_17⟩
  by_cases h18 : h ≤ 18
  · exact ⟨_,_,by omega,h18,c176017_18⟩
  by_cases h19 : h ≤ 19
  · exact ⟨_,_,by omega,h19,c176017_19⟩
  exact ⟨_,_,by omega,by omega,c176017_20⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

