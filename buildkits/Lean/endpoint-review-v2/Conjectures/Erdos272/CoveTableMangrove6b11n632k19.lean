module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b11n632k19 : Mid.Policy := ⟨632, 689, 19, 12, 10774, 88979, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b11n632k19_19 : Covers policyMangrove6b11n632k19 19 19 := by
  refine ⟨[(99313,1,1),
    (60742,2,998),
    (49608,2,998),
    (36669,3,998),
    (30315,3,998),
    (26565,3,998),
    (21135,4,998),
    (16121,4,998),
    (10981,4,998),
    (6053,4,998),
    (1890,2,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove6b11n632k19 : Table policyMangrove6b11n632k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b11n632k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
