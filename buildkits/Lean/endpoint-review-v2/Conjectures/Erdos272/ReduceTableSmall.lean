module

public import Conjectures.Erdos272.ReduceFineCheck

/-! Kernel certificate for the lower covering estimate on 2200 to 2999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Finer
open Mid (Policy)

def policySmall : Policy := ⟨2200, 2999, 35000, 157000, 13000, 84100, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

theorem cSmall_2 : Covers policySmall 2 13 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSmall_14 : Covers policySmall 14 15 := by
  refine ⟨[(22223,1,2),
    (7661,2,14),
    (0,2,14)],?_⟩
  decide +kernel

theorem cSmall_16 : Covers policySmall 16 16 := by
  refine ⟨[(36807,1,2),
    (18936,2,10),
    (7569,2,14),
    (0,3,12)],?_⟩
  decide +kernel

theorem cSmall_17 : Covers policySmall 17 17 := by
  refine ⟨[(52332,1,2),
    (30325,2,12),
    (19515,2,12),
    (9119,3,14),
    (527,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSmall_18 : Covers policySmall 18 18 := by
  refine ⟨[(68798,1,2),
    (41756,2,10),
    (32889,2,9),
    (23271,3,10),
    (14224,3,14),
    (7738,3,14),
    (2582,3,14),
    (0,4,12)],?_⟩
  decide +kernel

theorem cSmall_19 : Covers policySmall 19 19 := by
  refine ⟨[(86205,1,2),
    (54893,2,8),
    (39385,3,12),
    (30698,3,9),
    (24682,3,10),
    (18025,3,14),
    (12455,4,14),
    (7580,4,14),
    (3057,4,14),
    (0,4,14)],?_⟩
  decide +kernel

theorem cSmall_20 : Covers policySmall 20 21 := by
  refine ⟨[(95710,2,5),
    (67947,3,7),
    (54273,3,10),
    (48182,3,16),
    (41808,3,21),
    (38324,3,24),
    (33415,4,31),
    (29213,4,35),
    (26042,4,31),
    (23428,4,24),
    (20193,4,27),
    (16313,4,31),
    (14169,4,18),
    (12202,4,18),
    (10439,4,18),
    (8767,4,18),
    (7240,4,18),
    (5406,5,18),
    (3243,5,18),
    (728,5,18),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSmall_22 : Covers policySmall 22 22 := by
  refine ⟨[(98919,2,5),
    (66504,3,7),
    (54927,3,10),
    (46080,4,12),
    (39920,4,14),
    (35064,4,16),
    (30919,4,18),
    (26882,4,21),
    (22910,4,24),
    (19855,5,24),
    (15945,5,27),
    (13367,5,16),
    (11027,5,16),
    (8798,5,16),
    (6632,5,16),
    (4513,5,16),
    (3310,4,14),
    (372,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSmall_23 : Covers policySmall 23 23 := by
  refine ⟨[(106774,2,5),
    (74160,3,7),
    (60017,4,8),
    (51561,4,12),
    (44535,4,18),
    (39703,4,21),
    (35673,4,24),
    (32215,4,31),
    (27774,5,35),
    (24429,5,35),
    (21430,5,31),
    (18620,5,27),
    (15243,5,31),
    (12920,5,18),
    (10785,5,18),
    (8753,5,18),
    (6853,5,18),
    (4649,4,18),
    (1326,4,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSmall : Table policySmall 2 23 := by
  intro h hh hm
  by_cases h2 : h ≤ 13
  · exact ⟨_,_,by omega,h2,cSmall_2⟩
  by_cases h14 : h ≤ 15
  · exact ⟨_,_,by omega,h14,cSmall_14⟩
  by_cases h16 : h ≤ 16
  · exact ⟨_,_,by omega,h16,cSmall_16⟩
  by_cases h17 : h ≤ 17
  · exact ⟨_,_,by omega,h17,cSmall_17⟩
  by_cases h18 : h ≤ 18
  · exact ⟨_,_,by omega,h18,cSmall_18⟩
  by_cases h19 : h ≤ 19
  · exact ⟨_,_,by omega,h19,cSmall_19⟩
  by_cases h20 : h ≤ 21
  · exact ⟨_,_,by omega,h20,cSmall_20⟩
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,cSmall_22⟩
  exact ⟨_,_,by omega, by omega,cSmall_23⟩

end ShortBound.Finer

end
end Conjectures.Erdos272
