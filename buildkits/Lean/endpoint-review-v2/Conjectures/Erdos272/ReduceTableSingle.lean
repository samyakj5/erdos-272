module

public import Conjectures.Erdos272.ReduceRange

/-! Kernel certificate for the separated covering estimate on 2200 to 4999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mid

def policySingle : Policy := ⟨2200, 4999, 157000, 157000, 13000, 84500, true⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem cSingle_2 : Covers policySingle 2 22 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSingle_23 : Covers policySingle 23 25 := by
  refine ⟨[(2595,1,2),
    (0,2,6)],?_⟩
  decide +kernel

theorem cSingle_26 : Covers policySingle 26 27 := by
  refine ⟨[(16652,1,2),
    (0,2,12)],?_⟩
  decide +kernel

theorem cSingle_28 : Covers policySingle 28 31 := by
  refine ⟨[(47921,1,2),
    (31150,2,7),
    (19064,3,12),
    (9201,3,14),
    (299,4,12),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSingle_32 : Covers policySingle 32 33 := by
  refine ⟨[(65133,1,2),
    (38906,3,5),
    (27617,3,7),
    (16425,4,12),
    (6899,4,14),
    (0,4,9)],?_⟩
  decide +kernel

theorem cSingle_34 : Covers policySingle 34 35 := by
  refine ⟨[(83398,1,2),
    (51346,3,4),
    (35170,3,12),
    (26590,4,10),
    (20029,4,12),
    (13944,5,12),
    (7461,4,14),
    (0,4,9)],?_⟩
  decide +kernel

theorem cSingle_36 : Covers policySingle 36 37 := by
  refine ⟨[(82426,2,3),
    (56587,3,4),
    (44248,4,5),
    (33777,4,14),
    (28823,5,10),
    (24795,5,12),
    (21664,5,12),
    (17592,5,14),
    (11026,5,14),
    (900,4,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSingle_38 : Covers policySingle 38 39 := by
  refine ⟨[(91542,2,3),
    (63986,3,5),
    (47451,4,10),
    (38088,5,14),
    (33906,5,14),
    (30141,5,18),
    (26768,6,16),
    (23736,5,12),
    (19381,5,12),
    (12932,5,12),
    (2766,5,12),
    (0,3,5)],?_⟩
  decide +kernel

theorem cSingle_40 : Covers policySingle 40 41 := by
  refine ⟨[(101559,2,3),
    (67201,4,5),
    (51244,5,10),
    (44153,5,14),
    (39343,6,16),
    (34436,6,16),
    (30337,6,14),
    (26492,6,10),
    (21612,6,10),
    (14979,5,12),
    (5074,5,12),
    (0,3,7)],?_⟩
  decide +kernel

theorem cSingle_42 : Covers policySingle 42 45 := by
  refine ⟨[(107689,3,3),
    (79701,5,5),
    (68161,6,8),
    (61046,6,14),
    (54924,6,16),
    (49357,6,18),
    (43654,6,21),
    (39436,6,16),
    (34761,6,18),
    (30436,6,16),
    (27313,6,10),
    (23441,6,10),
    (18515,6,10),
    (11151,5,14),
    (482,5,12),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSingle_46 : Covers policySingle 46 51 := by
  refine ⟨[(132711,4,2),
    (112433,6,4),
    (92111,6,7),
    (80016,6,7),
    (70438,6,8),
    (62178,7,9),
    (55307,7,10),
    (48954,7,12),
    (43084,7,14),
    (37854,7,14),
    (33647,6,14),
    (29633,6,14),
    (25806,6,10),
    (21217,6,10),
    (14782,6,12),
    (6385,5,14),
    (0,4,6)],?_⟩
  decide +kernel

theorem cSingle_52 : Covers policySingle 52 61 := by
  refine ⟨[(136480,6,2),
    (113901,7,3),
    (94506,7,4),
    (79534,7,6),
    (67398,7,8),
    (57993,7,10),
    (50463,7,12),
    (44631,7,12),
    (39127,7,14),
    (34408,7,14),
    (30576,7,10),
    (25546,7,10),
    (18814,7,10),
    (9812,6,10),
    (263,4,8),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSingle_62 : Covers policySingle 62 199 := by
  refine ⟨[(139989,7,2),
    (114528,9,3),
    (92188,8,5),
    (78475,9,3),
    (64084,8,7),
    (51337,8,10),
    (43185,8,7),
    (36242,7,7),
    (29526,7,7),
    (21674,7,9),
    (13790,6,9),
    (4785,5,10),
    (13,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSingle : Table policySingle := by
  intro h hh hm
  change 25*h ≤ 4999 at hm
  by_cases h2 : h ≤ 22
  · exact ⟨_,_,by omega,h2,cSingle_2⟩
  by_cases h23 : h ≤ 25
  · exact ⟨_,_,by omega,h23,cSingle_23⟩
  by_cases h26 : h ≤ 27
  · exact ⟨_,_,by omega,h26,cSingle_26⟩
  by_cases h28 : h ≤ 31
  · exact ⟨_,_,by omega,h28,cSingle_28⟩
  by_cases h32 : h ≤ 33
  · exact ⟨_,_,by omega,h32,cSingle_32⟩
  by_cases h34 : h ≤ 35
  · exact ⟨_,_,by omega,h34,cSingle_34⟩
  by_cases h36 : h ≤ 37
  · exact ⟨_,_,by omega,h36,cSingle_36⟩
  by_cases h38 : h ≤ 39
  · exact ⟨_,_,by omega,h38,cSingle_38⟩
  by_cases h40 : h ≤ 41
  · exact ⟨_,_,by omega,h40,cSingle_40⟩
  by_cases h42 : h ≤ 45
  · exact ⟨_,_,by omega,h42,cSingle_42⟩
  by_cases h46 : h ≤ 51
  · exact ⟨_,_,by omega,h46,cSingle_46⟩
  by_cases h52 : h ≤ 61
  · exact ⟨_,_,by omega,h52,cSingle_52⟩
  exact ⟨_,_,by omega, by omega,cSingle_62⟩

end ShortBound.Mid

end
end Conjectures.Erdos272
