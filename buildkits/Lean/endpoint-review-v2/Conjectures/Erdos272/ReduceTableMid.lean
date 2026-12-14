module

public import Conjectures.Erdos272.ReduceRange

/-! Kernel certificate for the joint covering estimate on 3200 to 3999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mid

def policyMid : Policy := ⟨3200, 3999, 35000, 108000, 10860, 85000, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem cMid_2 : Covers policyMid 2 16 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cMid_17 : Covers policyMid 17 18 := by
  refine ⟨[(20118,1,2),
    (5412,2,12),
    (0,2,9)],?_⟩
  decide +kernel

theorem cMid_19 : Covers policyMid 19 20 := by
  refine ⟨[(44699,1,2),
    (27541,2,12),
    (19094,2,10),
    (9477,3,12),
    (0,3,12)],?_⟩
  decide +kernel

theorem cMid_21 : Covers policyMid 21 22 := by
  refine ⟨[(71868,1,2),
    (45630,2,9),
    (31238,3,14),
    (24666,3,9),
    (18936,3,10),
    (12155,3,14),
    (2550,4,14),
    (0,4,9)],?_⟩
  decide +kernel

theorem cMid_23 : Covers policyMid 23 24 := by
  refine ⟨[(101624,1,2),
    (62922,2,9),
    (46050,3,8),
    (35573,3,14),
    (28085,4,14),
    (23307,4,14),
    (18048,4,14),
    (11920,4,14),
    (4776,4,14),
    (0,4,12)],?_⟩
  decide +kernel

theorem cMid_25 : Covers policyMid 25 26 := by
  refine ⟨[(98852,2,4),
    (64365,3,6),
    (49529,4,8),
    (38529,4,14),
    (32319,4,14),
    (28343,5,14),
    (23932,5,16),
    (20979,5,14),
    (17129,5,14),
    (12382,5,14),
    (6550,5,14),
    (0,5,14)],?_⟩
  decide +kernel

theorem cMid_27 : Covers policyMid 27 28 := by
  refine ⟨[(111372,2,4),
    (72764,3,7),
    (56845,4,7),
    (46088,4,14),
    (38022,5,14),
    (33352,5,14),
    (29163,5,16),
    (25580,5,18),
    (21563,5,21),
    (18341,5,21),
    (16526,5,14),
    (13931,6,14),
    (10624,6,14),
    (6348,6,14),
    (0,4,14)],?_⟩
  decide +kernel

theorem cMid_29 : Covers policyMid 29 30 := by
  refine ⟨[(110874,3,3),
    (75483,4,5),
    (59852,5,7),
    (47952,5,14),
    (42361,5,14),
    (37068,6,18),
    (32927,6,21),
    (29182,6,24),
    (25376,6,27),
    (22480,6,24),
    (19787,6,24),
    (17278,6,24),
    (14822,6,24),
    (13106,6,16),
    (11217,5,14),
    (6600,5,14),
    (0,4,9)],?_⟩
  decide +kernel

theorem cMid_31 : Covers policyMid 31 32 := by
  refine ⟨[(118667,3,3),
    (80959,4,6),
    (64399,5,7),
    (51181,6,14),
    (45540,6,14),
    (39976,6,21),
    (35881,6,27),
    (32335,6,35),
    (29297,7,35),
    (26221,7,44),
    (23427,7,44),
    (20811,7,44),
    (18306,6,44),
    (15942,6,24),
    (12639,6,14),
    (6234,5,14),
    (0,4,6)],?_⟩
  decide +kernel

theorem cMid_33 : Covers policyMid 33 33 := by
  refine ⟨[(106733,4,3),
    (72365,5,5),
    (53938,6,12),
    (46354,6,12),
    (40594,7,16),
    (35797,7,21),
    (31332,7,27),
    (27612,7,31),
    (24202,7,35),
    (21144,6,21),
    (17536,6,14),
    (10564,6,14),
    (449,4,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem cMid_34 : Covers policyMid 34 35 := by
  refine ⟨[(115786,4,3),
    (82879,6,4),
    (65373,6,10),
    (56643,7,12),
    (50483,7,16),
    (45776,7,24),
    (42308,7,31),
    (39309,7,44),
    (37540,7,44),
    (36375,7,44),
    (35387,8,44),
    (34469,7,44),
    (33204,7,44),
    (31449,7,44),
    (29303,6,44),
    (26660,6,35),
    (23646,6,24),
    (20824,6,18),
    (16196,6,14),
    (5636,5,14),
    (0,3,5)],?_⟩
  decide +kernel

theorem cMid_36 : Covers policyMid 36 38 := by
  refine ⟨[(117476,5,3),
    (91171,6,4),
    (74336,7,9),
    (66703,7,12),
    (60024,8,21),
    (55547,8,31),
    (52543,8,44),
    (50853,7,44),
    (48990,7,44),
    (47065,7,44),
    (44985,7,44),
    (42619,7,44),
    (39762,7,44),
    (36335,7,44),
    (32933,7,31),
    (28951,7,27),
    (25376,6,16),
    (19217,6,12),
    (7334,5,12),
    (0,3,5)],?_⟩
  decide +kernel

theorem cMid_39 : Covers policyMid 39 47 := by
  refine ⟨[(142014,7,3),
    (130235,8,5),
    (122314,8,16),
    (113073,8,10),
    (106043,8,10),
    (97867,8,16),
    (92002,8,16),
    (86465,8,21),
    (82304,8,21),
    (79053,8,21),
    (75684,8,27),
    (72567,8,31),
    (69565,8,35),
    (66657,7,35),
    (63873,7,27),
    (60605,7,27),
    (57019,7,24),
    (52480,7,24),
    (47819,7,18),
    (42749,7,14),
    (35782,7,14),
    (28441,6,10),
    (15693,6,10),
    (0,5,6)],?_⟩
  decide +kernel

theorem cMid_48 : Covers policyMid 48 159 := by
  refine ⟨[(140181,7,2),
    (108214,8,3),
    (75036,8,4),
    (48072,7,4),
    (21620,6,5),
    (434,4,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMid : Table policyMid := by
  intro h hh hm
  change 25*h ≤ 3999 at hm
  by_cases h2 : h ≤ 16
  · exact ⟨_,_,by omega,h2,cMid_2⟩
  by_cases h17 : h ≤ 18
  · exact ⟨_,_,by omega,h17,cMid_17⟩
  by_cases h19 : h ≤ 20
  · exact ⟨_,_,by omega,h19,cMid_19⟩
  by_cases h21 : h ≤ 22
  · exact ⟨_,_,by omega,h21,cMid_21⟩
  by_cases h23 : h ≤ 24
  · exact ⟨_,_,by omega,h23,cMid_23⟩
  by_cases h25 : h ≤ 26
  · exact ⟨_,_,by omega,h25,cMid_25⟩
  by_cases h27 : h ≤ 28
  · exact ⟨_,_,by omega,h27,cMid_27⟩
  by_cases h29 : h ≤ 30
  · exact ⟨_,_,by omega,h29,cMid_29⟩
  by_cases h31 : h ≤ 32
  · exact ⟨_,_,by omega,h31,cMid_31⟩
  by_cases h33 : h ≤ 33
  · exact ⟨_,_,by omega,h33,cMid_33⟩
  by_cases h34 : h ≤ 35
  · exact ⟨_,_,by omega,h34,cMid_34⟩
  by_cases h36 : h ≤ 38
  · exact ⟨_,_,by omega,h36,cMid_36⟩
  by_cases h39 : h ≤ 47
  · exact ⟨_,_,by omega,h39,cMid_39⟩
  exact ⟨_,_,by omega, by omega,cMid_48⟩

end ShortBound.Mid

end
end Conjectures.Erdos272
