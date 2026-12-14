module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 40 to 49. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k40 : Mid.Policy := ⟨850, 899, 7, 5, 12483, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak850k40_40 : Covers policyOak850k40 40 46 := by
  refine ⟨[(158827,4,2),
    (135471,5,2),
    (124530,5,2),
    (115764,5,2),
    (107624,5,2),
    (102707,5,2),
    (99701,5,2),
    (85802,4,4),
    (72815,4,4),
    (60464,5,4),
    (52101,5,4),
    (46469,5,4),
    (42622,5,4),
    (35065,4,6),
    (28164,4,6),
    (22045,4,6),
    (16461,4,6),
    (10896,4,6),
    (5432,3,6),
    (3788,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem cOak850k40_47 : Covers policyOak850k40 47 49 := by
  refine ⟨[(145900,3,2),
    (110020,4,2),
    (86931,4,2),
    (73503,4,2),
    (64728,5,2),
    (60625,5,2),
    (42468,4,4),
    (30971,4,4),
    (23193,4,4),
    (17325,4,4),
    (13752,3,4),
    (10315,3,4),
    (6776,3,4),
    (2702,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableOak850k40 : Table policyOak850k40 40 49 := by
  intro h hh hm
  by_cases h40 : h ≤ 46
  · exact ⟨_,_,by omega,h40,cOak850k40_40⟩
  exact ⟨_,_,by omega,by omega,cOak850k40_47⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
