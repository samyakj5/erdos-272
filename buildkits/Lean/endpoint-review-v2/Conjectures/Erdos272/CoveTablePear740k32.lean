module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 32 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear740k32 : Mid.Policy := ⟨740, 799, 2, 1, 12879, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partPear740k32_32_0 : entry policyPear740k32 32 33 254000 154981 2 1 = true := by decide +kernel

private theorem partPear740k32_32_1 : entry policyPear740k32 32 33 154981 122422 3 1 = true := by decide +kernel

private theorem partPear740k32_32_2 : entry policyPear740k32 32 33 122422 101131 4 1 = true := by decide +kernel

private theorem partPear740k32_32_3 : entry policyPear740k32 32 33 101131 82140 5 998 = true := by decide +kernel

private theorem partPear740k32_32_4 : entry policyPear740k32 32 33 82140 75974 5 998 = true := by decide +kernel

private theorem partPear740k32_32_5 : entry policyPear740k32 32 33 75974 71425 5 0 = true := by decide +kernel

private theorem partPear740k32_32_6 : entry policyPear740k32 32 33 71425 67342 5 0 = true := by decide +kernel

private theorem partPear740k32_32_7 : entry policyPear740k32 32 33 67342 63925 5 0 = true := by decide +kernel

private theorem partPear740k32_32_8 : entry policyPear740k32 32 33 63925 60812 5 0 = true := by decide +kernel

private theorem partPear740k32_32_9 : entry policyPear740k32 32 33 60812 57703 5 0 = true := by decide +kernel

private theorem partPear740k32_32_10 : entry policyPear740k32 32 33 57703 54865 5 0 = true := by decide +kernel

private theorem partPear740k32_32_11 : entry policyPear740k32 32 33 54865 52371 5 0 = true := by decide +kernel

private theorem partPear740k32_32_12 : entry policyPear740k32 32 33 52371 49715 5 0 = true := by decide +kernel

private theorem partPear740k32_32_13 : entry policyPear740k32 32 33 49715 46929 5 0 = true := by decide +kernel

private theorem partPear740k32_32_14 : entry policyPear740k32 32 33 46929 44255 5 0 = true := by decide +kernel

private theorem partPear740k32_32_15 : entry policyPear740k32 32 33 44255 41311 5 0 = true := by decide +kernel

private theorem partPear740k32_32_16 : entry policyPear740k32 32 33 41311 38012 5 0 = true := by decide +kernel

private theorem partPear740k32_32_17 : entry policyPear740k32 32 33 38012 34828 5 0 = true := by decide +kernel

private theorem partPear740k32_32_18 : entry policyPear740k32 32 33 34828 31233 5 0 = true := by decide +kernel

private theorem partPear740k32_32_19 : entry policyPear740k32 32 33 31233 27058 5 0 = true := by decide +kernel

private theorem partPear740k32_32_20 : entry policyPear740k32 32 33 27058 22546 4 0 = true := by decide +kernel

private theorem partPear740k32_32_21 : entry policyPear740k32 32 33 22546 17102 4 0 = true := by decide +kernel

private theorem partPear740k32_32_22 : entry policyPear740k32 32 33 17102 10215 4 0 = true := by decide +kernel

private theorem partPear740k32_32_23 : entry policyPear740k32 32 33 10215 395 3 0 = true := by decide +kernel

private theorem partPear740k32_32_24 : entry policyPear740k32 32 33 395 0 1 1 = true := by decide +kernel

theorem cPear740k32_32 : Covers policyPear740k32 32 33 :=
  ChainAt.cons partPear740k32_32_0 (ChainAt.cons partPear740k32_32_1 (ChainAt.cons partPear740k32_32_2 (ChainAt.cons partPear740k32_32_3 (ChainAt.cons partPear740k32_32_4 (ChainAt.cons partPear740k32_32_5 (ChainAt.cons partPear740k32_32_6 (ChainAt.cons partPear740k32_32_7 (ChainAt.cons partPear740k32_32_8 (ChainAt.cons partPear740k32_32_9 (ChainAt.cons partPear740k32_32_10 (ChainAt.cons partPear740k32_32_11 (ChainAt.cons partPear740k32_32_12 (ChainAt.cons partPear740k32_32_13 (ChainAt.cons partPear740k32_32_14 (ChainAt.cons partPear740k32_32_15 (ChainAt.cons partPear740k32_32_16 (ChainAt.cons partPear740k32_32_17 (ChainAt.cons partPear740k32_32_18 (ChainAt.cons partPear740k32_32_19 (ChainAt.cons partPear740k32_32_20 (ChainAt.cons partPear740k32_32_21 (ChainAt.cons partPear740k32_32_22 (ChainAt.cons partPear740k32_32_23 (ChainAt.endAt partPear740k32_32_24))))))))))))))))))))))))

private theorem partPear740k32_34_0 : entry policyPear740k32 34 36 254000 177335 2 1 = true := by decide +kernel

private theorem partPear740k32_34_1 : entry policyPear740k32 34 36 177335 138252 3 1 = true := by decide +kernel

private theorem partPear740k32_34_2 : entry policyPear740k32 34 36 138252 120935 4 1 = true := by decide +kernel

private theorem partPear740k32_34_3 : entry policyPear740k32 34 36 120935 105526 5 1 = true := by decide +kernel

private theorem partPear740k32_34_4 : entry policyPear740k32 34 36 105526 91538 5 0 = true := by decide +kernel

private theorem partPear740k32_34_5 : entry policyPear740k32 34 36 91538 80577 5 0 = true := by decide +kernel

private theorem partPear740k32_34_6 : entry policyPear740k32 34 36 80577 71760 5 0 = true := by decide +kernel

private theorem partPear740k32_34_7 : entry policyPear740k32 34 36 71760 64575 5 0 = true := by decide +kernel

private theorem partPear740k32_34_8 : entry policyPear740k32 34 36 64575 58458 5 0 = true := by decide +kernel

private theorem partPear740k32_34_9 : entry policyPear740k32 34 36 58458 53010 5 0 = true := by decide +kernel

private theorem partPear740k32_34_10 : entry policyPear740k32 34 36 53010 48103 5 0 = true := by decide +kernel

private theorem partPear740k32_34_11 : entry policyPear740k32 34 36 48103 43385 5 0 = true := by decide +kernel

private theorem partPear740k32_34_12 : entry policyPear740k32 34 36 43385 38840 5 0 = true := by decide +kernel

private theorem partPear740k32_34_13 : entry policyPear740k32 34 36 38840 34289 5 0 = true := by decide +kernel

private theorem partPear740k32_34_14 : entry policyPear740k32 34 36 34289 29649 5 0 = true := by decide +kernel

private theorem partPear740k32_34_15 : entry policyPear740k32 34 36 29649 25263 4 0 = true := by decide +kernel

private theorem partPear740k32_34_16 : entry policyPear740k32 34 36 25263 20462 4 0 = true := by decide +kernel

private theorem partPear740k32_34_17 : entry policyPear740k32 34 36 20462 14948 4 0 = true := by decide +kernel

private theorem partPear740k32_34_18 : entry policyPear740k32 34 36 14948 6236 4 0 = true := by decide +kernel

private theorem partPear740k32_34_19 : entry policyPear740k32 34 36 6236 0 2 0 = true := by decide +kernel

theorem cPear740k32_34 : Covers policyPear740k32 34 36 :=
  ChainAt.cons partPear740k32_34_0 (ChainAt.cons partPear740k32_34_1 (ChainAt.cons partPear740k32_34_2 (ChainAt.cons partPear740k32_34_3 (ChainAt.cons partPear740k32_34_4 (ChainAt.cons partPear740k32_34_5 (ChainAt.cons partPear740k32_34_6 (ChainAt.cons partPear740k32_34_7 (ChainAt.cons partPear740k32_34_8 (ChainAt.cons partPear740k32_34_9 (ChainAt.cons partPear740k32_34_10 (ChainAt.cons partPear740k32_34_11 (ChainAt.cons partPear740k32_34_12 (ChainAt.cons partPear740k32_34_13 (ChainAt.cons partPear740k32_34_14 (ChainAt.cons partPear740k32_34_15 (ChainAt.cons partPear740k32_34_16 (ChainAt.cons partPear740k32_34_17 (ChainAt.cons partPear740k32_34_18 (ChainAt.endAt partPear740k32_34_19)))))))))))))))))))

theorem cPear740k32_37 : Covers policyPear740k32 37 38 := by
  refine ⟨[(198507,2,1),
    (154482,3,1),
    (122960,5,1),
    (100846,5,0),
    (79425,5,0),
    (63906,5,0),
    (52024,5,0),
    (42275,5,0),
    (33636,5,0),
    (26439,4,0),
    (19412,4,0),
    (11527,4,0),
    (3065,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tablePear740k32 : Table policyPear740k32 32 38 := by
  intro h hh hm
  by_cases h32 : h ≤ 33
  · exact ⟨_,_,by omega,h32,cPear740k32_32⟩
  by_cases h34 : h ≤ 36
  · exact ⟨_,_,by omega,h34,cPear740k32_34⟩
  exact ⟨_,_,by omega,by omega,cPear740k32_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
