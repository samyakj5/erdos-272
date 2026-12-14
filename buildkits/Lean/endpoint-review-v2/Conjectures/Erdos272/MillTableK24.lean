module

public import Conjectures.Erdos272.MillCheck

/-! Kernel certificate for the upper covering estimate on 2000 to 2199 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mill
open Mid (Policy)

def policyK24 : Policy := ⟨2000, 2199, 36000, 173000, 13900, 93000, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem cK24_24 : Covers policyK24 24 24 := by
  refine ⟨[(99186,3,5),
    (71866,4,7),
    (56633,4,14),
    (51004,4,12),
    (44461,5,18),
    (38854,5,21),
    (34227,5,24),
    (29298,5,31),
    (26351,5,24),
    (23295,5,24),
    (20143,5,27),
    (18548,5,16),
    (16357,5,18),
    (13746,6,18),
    (12125,6,16),
    (9296,4,16),
    (1856,4,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cK24_25 : Covers policyK24 25 25 := by
  refine ⟨[(104485,3,5),
    (78355,4,6),
    (62992,4,14),
    (54758,5,14),
    (47612,5,18),
    (41977,5,27),
    (36774,5,39),
    (33215,5,39),
    (30017,5,44),
    (27012,6,39),
    (23757,6,44),
    (21065,6,44),
    (18566,6,35),
    (16210,6,31),
    (13657,5,18),
    (10213,4,14),
    (0,4,14)],?_⟩
  decide +kernel

theorem cK24_26 : Covers policyK24 26 26 := by
  refine ⟨[(110492,3,5),
    (83283,4,6),
    (66320,5,12),
    (58036,5,14),
    (51662,5,21),
    (45844,5,35),
    (41457,6,39),
    (37552,6,44),
    (35036,6,39),
    (32602,6,44),
    (30802,6,44),
    (29307,6,44),
    (28376,6,39),
    (26912,6,44),
    (25559,6,44),
    (24232,6,44),
    (23346,6,44),
    (22204,6,44),
    (20972,5,31),
    (18884,5,31),
    (16104,5,18),
    (11773,4,14),
    (0,4,14)],?_⟩
  decide +kernel

theorem tableK24 : Table policyK24 24 26 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,cK24_24⟩
  by_cases h25 : h ≤ 25
  · exact ⟨_,_,by omega,h25,cK24_25⟩
  exact ⟨_,_,by omega, by omega,cK24_26⟩

end ShortBound.Mill

end
end Conjectures.Erdos272
