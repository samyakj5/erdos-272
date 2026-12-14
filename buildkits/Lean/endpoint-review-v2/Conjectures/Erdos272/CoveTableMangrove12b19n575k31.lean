module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove12b19n575k31 : Mid.Policy := ⟨575, 631, 31, 20, 15237, 97412, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove12b19n575k31_31_0 : entry policyMangrove12b19n575k31 31 31 254000 187782 3 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_1 : entry policyMangrove12b19n575k31 31 31 187782 161429 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_2 : entry policyMangrove12b19n575k31 31 31 161429 145900 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_3 : entry policyMangrove12b19n575k31 31 31 145900 137210 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_4 : entry policyMangrove12b19n575k31 31 31 137210 132036 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_5 : entry policyMangrove12b19n575k31 31 31 132036 128917 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_6 : entry policyMangrove12b19n575k31 31 31 128917 127019 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_7 : entry policyMangrove12b19n575k31 31 31 127019 125973 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_8 : entry policyMangrove12b19n575k31 31 31 125973 125387 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_9 : entry policyMangrove12b19n575k31 31 31 125387 125061 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_10 : entry policyMangrove12b19n575k31 31 31 125061 124881 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_11 : entry policyMangrove12b19n575k31 31 31 124881 116909 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_12 : entry policyMangrove12b19n575k31 31 31 116909 107390 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_13 : entry policyMangrove12b19n575k31 31 31 107390 95229 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_14 : entry policyMangrove12b19n575k31 31 31 95229 85104 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_15 : entry policyMangrove12b19n575k31 31 31 85104 76499 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_16 : entry policyMangrove12b19n575k31 31 31 76499 71239 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_17 : entry policyMangrove12b19n575k31 31 31 71239 64655 5 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_18 : entry policyMangrove12b19n575k31 31 31 64655 59833 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_19 : entry policyMangrove12b19n575k31 31 31 59833 55543 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_20 : entry policyMangrove12b19n575k31 31 31 55543 51376 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_21 : entry policyMangrove12b19n575k31 31 31 51376 46737 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_22 : entry policyMangrove12b19n575k31 31 31 46737 41584 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_23 : entry policyMangrove12b19n575k31 31 31 41584 36493 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_24 : entry policyMangrove12b19n575k31 31 31 36493 29830 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_25 : entry policyMangrove12b19n575k31 31 31 29830 21817 4 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_26 : entry policyMangrove12b19n575k31 31 31 21817 15467 3 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_27 : entry policyMangrove12b19n575k31 31 31 15467 4120 3 0 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_28 : entry policyMangrove12b19n575k31 31 31 4120 1887 1 1 = true := by decide +kernel

private theorem partMangrove12b19n575k31_31_29 : entry policyMangrove12b19n575k31 31 31 1887 0 1 1 = true := by decide +kernel

theorem cMangrove12b19n575k31_31 : Covers policyMangrove12b19n575k31 31 31 :=
  ChainAt.cons partMangrove12b19n575k31_31_0 (ChainAt.cons partMangrove12b19n575k31_31_1 (ChainAt.cons partMangrove12b19n575k31_31_2 (ChainAt.cons partMangrove12b19n575k31_31_3 (ChainAt.cons partMangrove12b19n575k31_31_4 (ChainAt.cons partMangrove12b19n575k31_31_5 (ChainAt.cons partMangrove12b19n575k31_31_6 (ChainAt.cons partMangrove12b19n575k31_31_7 (ChainAt.cons partMangrove12b19n575k31_31_8 (ChainAt.cons partMangrove12b19n575k31_31_9 (ChainAt.cons partMangrove12b19n575k31_31_10 (ChainAt.cons partMangrove12b19n575k31_31_11 (ChainAt.cons partMangrove12b19n575k31_31_12 (ChainAt.cons partMangrove12b19n575k31_31_13 (ChainAt.cons partMangrove12b19n575k31_31_14 (ChainAt.cons partMangrove12b19n575k31_31_15 (ChainAt.cons partMangrove12b19n575k31_31_16 (ChainAt.cons partMangrove12b19n575k31_31_17 (ChainAt.cons partMangrove12b19n575k31_31_18 (ChainAt.cons partMangrove12b19n575k31_31_19 (ChainAt.cons partMangrove12b19n575k31_31_20 (ChainAt.cons partMangrove12b19n575k31_31_21 (ChainAt.cons partMangrove12b19n575k31_31_22 (ChainAt.cons partMangrove12b19n575k31_31_23 (ChainAt.cons partMangrove12b19n575k31_31_24 (ChainAt.cons partMangrove12b19n575k31_31_25 (ChainAt.cons partMangrove12b19n575k31_31_26 (ChainAt.cons partMangrove12b19n575k31_31_27 (ChainAt.cons partMangrove12b19n575k31_31_28 (ChainAt.endAt partMangrove12b19n575k31_31_29)))))))))))))))))))))))))))))

theorem tableMangrove12b19n575k31 : Table policyMangrove12b19n575k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove12b19n575k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
