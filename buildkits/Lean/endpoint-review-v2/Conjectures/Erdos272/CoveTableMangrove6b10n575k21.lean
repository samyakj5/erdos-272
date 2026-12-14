module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b10n575k21 : Mid.Policy := ⟨575, 631, 21, 11, 12635, 88996, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b10n575k21_21 : Covers policyMangrove6b10n575k21 21 21 := by
  refine ⟨[(88396,1,1),
    (52546,2,998),
    (43390,2,998),
    (31652,3,998),
    (24980,3,998),
    (18790,4,998),
    (13222,4,998),
    (8401,4,998),
    (2710,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b10n575k21 : Table policyMangrove6b10n575k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b10n575k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
