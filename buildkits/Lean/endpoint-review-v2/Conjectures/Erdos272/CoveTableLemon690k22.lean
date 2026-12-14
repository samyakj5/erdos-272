module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 706 with witness sizes from 22 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon690k22 : Mid.Policy := ⟨690, 706, 9, 5, 10942, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLemon690k22_22 : Covers policyLemon690k22 22 23 := by
  refine ⟨[(120697,1,1),
    (80427,2,1),
    (61514,2,998),
    (42714,3,998),
    (30727,4,998),
    (23557,4,998),
    (19368,4,998),
    (14044,5,998),
    (10226,4,0),
    (1876,3,0),
    (0,1,1)],?_⟩
  decide +kernel

private theorem partLemon690k22_24_0 : entry policyLemon690k22 24 24 254000 155479 1 1 = true := by decide +kernel

private theorem partLemon690k22_24_1 : entry policyLemon690k22 24 24 155479 102533 2 1 = true := by decide +kernel

private theorem partLemon690k22_24_2 : entry policyLemon690k22 24 24 102533 81992 2 998 = true := by decide +kernel

private theorem partLemon690k22_24_3 : entry policyLemon690k22 24 24 81992 58932 3 998 = true := by decide +kernel

private theorem partLemon690k22_24_4 : entry policyLemon690k22 24 24 58932 45040 4 998 = true := by decide +kernel

private theorem partLemon690k22_24_5 : entry policyLemon690k22 24 24 45040 38944 4 998 = true := by decide +kernel

private theorem partLemon690k22_24_6 : entry policyLemon690k22 24 24 38944 34289 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_7 : entry policyLemon690k22 24 24 34289 30852 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_8 : entry policyLemon690k22 24 24 30852 28608 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_9 : entry policyLemon690k22 24 24 28608 27509 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_10 : entry policyLemon690k22 24 24 27509 26964 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_11 : entry policyLemon690k22 24 24 26964 26617 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_12 : entry policyLemon690k22 24 24 26617 25856 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_13 : entry policyLemon690k22 24 24 25856 24883 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_14 : entry policyLemon690k22 24 24 24883 24369 5 998 = true := by decide +kernel

private theorem partLemon690k22_24_15 : entry policyLemon690k22 24 24 24369 23822 4 0 = true := by decide +kernel

private theorem partLemon690k22_24_16 : entry policyLemon690k22 24 24 23822 22981 4 0 = true := by decide +kernel

private theorem partLemon690k22_24_17 : entry policyLemon690k22 24 24 22981 20909 4 0 = true := by decide +kernel

private theorem partLemon690k22_24_18 : entry policyLemon690k22 24 24 20909 17554 4 0 = true := by decide +kernel

private theorem partLemon690k22_24_19 : entry policyLemon690k22 24 24 17554 11174 4 0 = true := by decide +kernel

private theorem partLemon690k22_24_20 : entry policyLemon690k22 24 24 11174 0 3 0 = true := by decide +kernel

theorem cLemon690k22_24 : Covers policyLemon690k22 24 24 :=
  ChainAt.cons partLemon690k22_24_0 (ChainAt.cons partLemon690k22_24_1 (ChainAt.cons partLemon690k22_24_2 (ChainAt.cons partLemon690k22_24_3 (ChainAt.cons partLemon690k22_24_4 (ChainAt.cons partLemon690k22_24_5 (ChainAt.cons partLemon690k22_24_6 (ChainAt.cons partLemon690k22_24_7 (ChainAt.cons partLemon690k22_24_8 (ChainAt.cons partLemon690k22_24_9 (ChainAt.cons partLemon690k22_24_10 (ChainAt.cons partLemon690k22_24_11 (ChainAt.cons partLemon690k22_24_12 (ChainAt.cons partLemon690k22_24_13 (ChainAt.cons partLemon690k22_24_14 (ChainAt.cons partLemon690k22_24_15 (ChainAt.cons partLemon690k22_24_16 (ChainAt.cons partLemon690k22_24_17 (ChainAt.cons partLemon690k22_24_18 (ChainAt.cons partLemon690k22_24_19 (ChainAt.endAt partLemon690k22_24_20))))))))))))))))))))

theorem tableLemon690k22 : Table policyLemon690k22 22 24 := by
  intro h hh hm
  by_cases h22 : h ≤ 23
  · exact ⟨_,_,by omega,h22,cLemon690k22_22⟩
  exact ⟨_,_,by omega,by omega,cLemon690k22_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
