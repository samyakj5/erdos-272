module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 660 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove13b13n632k23 : Mid.Policy := ⟨632, 660, 23, 14, 11808, 97130, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove13b13n632k23_23_0 : entry policyMangrove13b13n632k23 23 23 254000 167112 1 1 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_1 : entry policyMangrove13b13n632k23 23 23 167112 109142 2 1 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_2 : entry policyMangrove13b13n632k23 23 23 109142 88326 2 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_3 : entry policyMangrove13b13n632k23 23 23 88326 64132 3 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_4 : entry policyMangrove13b13n632k23 23 23 64132 49437 4 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_5 : entry policyMangrove13b13n632k23 23 23 49437 42462 4 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_6 : entry policyMangrove13b13n632k23 23 23 42462 38114 5 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_7 : entry policyMangrove13b13n632k23 23 23 38114 35282 5 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_8 : entry policyMangrove13b13n632k23 23 23 35282 33819 5 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_9 : entry policyMangrove13b13n632k23 23 23 33819 31832 5 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_10 : entry policyMangrove13b13n632k23 23 23 31832 30810 5 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_11 : entry policyMangrove13b13n632k23 23 23 30810 30240 5 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_12 : entry policyMangrove13b13n632k23 23 23 30240 29289 5 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_13 : entry policyMangrove13b13n632k23 23 23 29289 28813 5 998 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_14 : entry policyMangrove13b13n632k23 23 23 28813 28368 4 0 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_15 : entry policyMangrove13b13n632k23 23 23 28368 27703 4 0 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_16 : entry policyMangrove13b13n632k23 23 23 27703 26624 4 0 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_17 : entry policyMangrove13b13n632k23 23 23 26624 24947 4 0 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_18 : entry policyMangrove13b13n632k23 23 23 24947 21500 4 0 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_19 : entry policyMangrove13b13n632k23 23 23 21500 15055 4 0 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_20 : entry policyMangrove13b13n632k23 23 23 15055 5411 3 0 = true := by decide +kernel

private theorem partMangrove13b13n632k23_23_21 : entry policyMangrove13b13n632k23 23 23 5411 0 2 0 = true := by decide +kernel

theorem cMangrove13b13n632k23_23 : Covers policyMangrove13b13n632k23 23 23 :=
  ChainAt.cons partMangrove13b13n632k23_23_0 (ChainAt.cons partMangrove13b13n632k23_23_1 (ChainAt.cons partMangrove13b13n632k23_23_2 (ChainAt.cons partMangrove13b13n632k23_23_3 (ChainAt.cons partMangrove13b13n632k23_23_4 (ChainAt.cons partMangrove13b13n632k23_23_5 (ChainAt.cons partMangrove13b13n632k23_23_6 (ChainAt.cons partMangrove13b13n632k23_23_7 (ChainAt.cons partMangrove13b13n632k23_23_8 (ChainAt.cons partMangrove13b13n632k23_23_9 (ChainAt.cons partMangrove13b13n632k23_23_10 (ChainAt.cons partMangrove13b13n632k23_23_11 (ChainAt.cons partMangrove13b13n632k23_23_12 (ChainAt.cons partMangrove13b13n632k23_23_13 (ChainAt.cons partMangrove13b13n632k23_23_14 (ChainAt.cons partMangrove13b13n632k23_23_15 (ChainAt.cons partMangrove13b13n632k23_23_16 (ChainAt.cons partMangrove13b13n632k23_23_17 (ChainAt.cons partMangrove13b13n632k23_23_18 (ChainAt.cons partMangrove13b13n632k23_23_19 (ChainAt.cons partMangrove13b13n632k23_23_20 (ChainAt.endAt partMangrove13b13n632k23_23_21)))))))))))))))))))))

theorem tableMangrove13b13n632k23 : Table policyMangrove13b13n632k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove13b13n632k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
