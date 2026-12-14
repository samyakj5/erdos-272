module

public import Conjectures.Erdos272.ReduceFineCheck

/-! Kernel certificate for the upper covering estimate on 2200 to 2399 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Finer
open Mid (Policy)

def policyHigh : Policy := ⟨2200, 2399, 35000, 157000, 13000, 91900, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

theorem cHigh_24 : Covers policyHigh 24 25 := by
  refine ⟨[(97976,3,5),
    (70002,4,7),
    (54837,4,14),
    (49381,4,12),
    (43749,5,14),
    (37684,5,21),
    (32796,5,24),
    (29429,5,21),
    (26138,5,21),
    (22508,5,24),
    (18877,5,27),
    (16944,5,16),
    (14831,6,16),
    (12784,6,16),
    (10749,6,16),
    (9236,4,14),
    (3998,4,14),
    (0,3,6)],?_⟩
  decide +kernel

theorem cHigh_26 : Covers policyHigh 26 27 := by
  refine ⟨[(108229,3,5),
    (80617,4,6),
    (62611,5,12),
    (55148,5,14),
    (48756,5,18),
    (43753,5,27),
    (38551,6,35),
    (34978,6,35),
    (31270,6,44),
    (28306,6,44),
    (25626,6,44),
    (23067,6,44),
    (20853,6,44),
    (18729,6,44),
    (15748,5,35),
    (13359,5,14),
    (7229,4,14),
    (0,3,8)],?_⟩
  decide +kernel

theorem cHigh_28 : Covers policyHigh 28 28 := by
  refine ⟨[(113242,4,3),
    (77815,5,6),
    (60907,5,12),
    (52960,6,12),
    (45192,6,18),
    (39976,6,21),
    (35836,6,24),
    (32412,6,27),
    (28670,6,39),
    (25760,6,39),
    (23018,5,27),
    (19742,5,14),
    (12469,5,14),
    (368,4,10),
    (0,1,2)],?_⟩
  decide +kernel

theorem cHigh_29 : Covers policyHigh 29 29 := by
  refine ⟨[(116522,4,3),
    (83985,5,5),
    (65350,5,12),
    (56956,6,12),
    (49637,6,18),
    (44453,6,24),
    (40603,6,27),
    (37029,6,39),
    (34397,7,31),
    (31191,7,44),
    (27635,6,39),
    (24403,5,21),
    (17609,5,14),
    (5167,4,14),
    (0,2,4)],?_⟩
  decide +kernel

theorem cHigh_30 : Covers policyHigh 30 30 := by
  refine ⟨[(120394,4,3),
    (88173,5,5),
    (67514,6,12),
    (58987,6,14),
    (52809,6,18),
    (47296,7,27),
    (42448,7,39),
    (38901,7,44),
    (35920,6,39),
    (32912,6,27),
    (28728,5,21),
    (22516,5,12),
    (9040,5,14),
    (0,2,9)],?_⟩
  decide +kernel

theorem cHigh_31 : Covers policyHigh 31 31 := by
  refine ⟨[(124811,4,3),
    (92109,5,5),
    (72742,6,10),
    (63711,6,14),
    (56046,7,21),
    (50922,7,27),
    (46975,7,35),
    (43907,6,31),
    (40172,6,31),
    (35371,6,27),
    (31522,5,10),
    (24953,5,10),
    (9580,5,14),
    (0,3,5)],?_⟩
  decide +kernel

theorem cHigh_32 : Covers policyHigh 32 33 := by
  refine ⟨[(125146,5,3),
    (101239,6,5),
    (84016,6,10),
    (74360,7,14),
    (67411,7,21),
    (62651,7,35),
    (60053,7,35),
    (57033,6,44),
    (54337,6,35),
    (51138,6,31),
    (46888,6,27),
    (41570,6,21),
    (36075,6,14),
    (27797,5,10),
    (11989,5,12),
    (0,4,5)],?_⟩
  decide +kernel

theorem cHigh_34 : Covers policyHigh 34 42 := by
  refine ⟨[(164333,7,3),
    (142168,8,9),
    (134747,7,16),
    (128363,8,21),
    (123758,8,27),
    (118656,7,21),
    (112883,7,21),
    (107916,7,16),
    (101848,7,21),
    (95851,7,21),
    (90944,7,16),
    (84877,7,21),
    (80026,6,16),
    (73713,6,21),
    (67958,6,14),
    (60332,6,16),
    (52835,6,12),
    (42606,6,12),
    (30019,6,8),
    (9766,5,10),
    (0,3,4)],?_⟩
  decide +kernel

theorem cHigh_43 : Covers policyHigh 43 51 := by
  refine ⟨[(118812,6,3),
    (78753,7,3),
    (40981,6,4),
    (5336,5,5),
    (0,1,2)],?_⟩
  decide +kernel

theorem cHigh_52 : Covers policyHigh 52 95 := by
  refine ⟨[(93550,6,2),
    (31232,6,3),
    (0,3,3)],?_⟩
  decide +kernel

theorem tableHigh : Table policyHigh 24 95 := by
  intro h hh hm
  by_cases h24 : h ≤ 25
  · exact ⟨_,_,by omega,h24,cHigh_24⟩
  by_cases h26 : h ≤ 27
  · exact ⟨_,_,by omega,h26,cHigh_26⟩
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,cHigh_28⟩
  by_cases h29 : h ≤ 29
  · exact ⟨_,_,by omega,h29,cHigh_29⟩
  by_cases h30 : h ≤ 30
  · exact ⟨_,_,by omega,h30,cHigh_30⟩
  by_cases h31 : h ≤ 31
  · exact ⟨_,_,by omega,h31,cHigh_31⟩
  by_cases h32 : h ≤ 33
  · exact ⟨_,_,by omega,h32,cHigh_32⟩
  by_cases h34 : h ≤ 42
  · exact ⟨_,_,by omega,h34,cHigh_34⟩
  by_cases h43 : h ≤ 51
  · exact ⟨_,_,by omega,h43,cHigh_43⟩
  exact ⟨_,_,by omega, by omega,cHigh_52⟩

end ShortBound.Finer

end
end Conjectures.Erdos272
