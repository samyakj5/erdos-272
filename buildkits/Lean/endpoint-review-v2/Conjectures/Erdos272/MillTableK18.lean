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

def policyK18 : Policy := ⟨2000, 2199, 36000, 173000, 13900, 91400, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem cK18_18 : Covers policyK18 18 18 := by
  refine ⟨[(76950,1,2),
    (45969,2,9),
    (31212,3,14),
    (21283,3,10),
    (11429,3,14),
    (4208,3,14),
    (0,4,12)],?_⟩
  decide +kernel

theorem cK18_19 : Covers policyK18 19 19 := by
  refine ⟨[(96116,1,2),
    (59881,2,7),
    (42655,3,10),
    (33734,3,8),
    (25772,3,10),
    (18135,3,14),
    (10563,4,14),
    (3770,4,14),
    (2,4,12),
    (0,1,2)],?_⟩
  decide +kernel

theorem cK18_20 : Covers policyK18 20 21 := by
  refine ⟨[(99650,2,5),
    (66574,3,10),
    (55463,3,10),
    (49459,3,16),
    (43855,4,18),
    (38894,4,21),
    (34136,4,24),
    (29963,4,27),
    (25790,4,31),
    (22474,4,24),
    (18625,4,27),
    (15388,4,18),
    (12327,4,18),
    (9490,4,18),
    (8111,5,16),
    (6599,5,16),
    (4855,5,16),
    (2830,5,16),
    (129,2,10),
    (0,1,2)],?_⟩
  decide +kernel

theorem cK18_22 : Covers policyK18 22 22 := by
  refine ⟨[(103926,2,5),
    (71541,3,7),
    (58303,3,10),
    (49124,4,12),
    (43257,4,14),
    (38749,4,14),
    (34349,4,16),
    (30415,4,18),
    (26351,4,21),
    (23071,5,21),
    (18616,5,24),
    (16294,5,14),
    (14196,5,14),
    (12328,5,14),
    (10657,5,14),
    (9139,5,14),
    (7681,5,14),
    (6336,5,14),
    (3331,3,14),
    (0,2,8)],?_⟩
  decide +kernel

theorem cK18_23 : Covers policyK18 23 23 := by
  refine ⟨[(112898,2,5),
    (79821,3,6),
    (62792,4,8),
    (52716,4,14),
    (45780,4,18),
    (39866,4,24),
    (34427,5,24),
    (30234,5,27),
    (25803,5,31),
    (22162,5,24),
    (18393,5,27),
    (16034,5,16),
    (13945,5,16),
    (12180,5,16),
    (10514,5,16),
    (9023,5,16),
    (7966,4,14),
    (4179,4,14),
    (0,2,8)],?_⟩
  decide +kernel

theorem tableK18 : Table policyK18 18 23 := by
  intro h hh hm
  by_cases h18 : h ≤ 18
  · exact ⟨_,_,by omega,h18,cK18_18⟩
  by_cases h19 : h ≤ 19
  · exact ⟨_,_,by omega,h19,cK18_19⟩
  by_cases h20 : h ≤ 21
  · exact ⟨_,_,by omega,h20,cK18_20⟩
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,cK18_22⟩
  exact ⟨_,_,by omega, by omega,cK18_23⟩

end ShortBound.Mill

end
end Conjectures.Erdos272
