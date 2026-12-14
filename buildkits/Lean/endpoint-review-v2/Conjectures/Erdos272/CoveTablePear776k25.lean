module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 776 through 799 with witness sizes from 25 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear776k25 : Mid.Policy := ⟨776, 799, 2, 1, 11139, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear776k25_25 : Covers policyPear776k25 25 26 := by
  refine ⟨[(105934,1,1),
    (57517,2,998),
    (33611,3,998),
    (19532,4,998),
    (10382,4,998),
    (1073,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem cPear776k25_27 : Covers policyPear776k25 27 28 := by
  refine ⟨[(138151,1,1),
    (87482,2,1),
    (69373,2,998),
    (47676,3,998),
    (33953,4,998),
    (24984,5,998),
    (19511,5,998),
    (13480,4,0),
    (6339,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem cPear776k25_29 : Covers policyPear776k25 29 30 := by
  refine ⟨[(172944,1,1),
    (105795,2,1),
    (68422,3,998),
    (49839,4,998),
    (40212,5,998),
    (35750,5,998),
    (31842,5,0),
    (27101,5,0),
    (22491,4,0),
    (15233,4,0),
    (4931,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem cPear776k25_31 : Covers policyPear776k25 31 31 := by
  refine ⟨[(209027,1,1),
    (123839,2,1),
    (90383,3,1),
    (64644,4,998),
    (52411,5,998),
    (45086,5,0),
    (37399,5,0),
    (31031,4,0),
    (23443,4,0),
    (13256,4,0),
    (1083,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tablePear776k25 : Table policyPear776k25 25 31 := by
  intro h hh hm
  by_cases h25 : h ≤ 26
  · exact ⟨_,_,by omega,h25,cPear776k25_25⟩
  by_cases h27 : h ≤ 28
  · exact ⟨_,_,by omega,h27,cPear776k25_27⟩
  by_cases h29 : h ≤ 30
  · exact ⟨_,_,by omega,h29,cPear776k25_29⟩
  exact ⟨_,_,by omega,by omega,cPear776k25_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
