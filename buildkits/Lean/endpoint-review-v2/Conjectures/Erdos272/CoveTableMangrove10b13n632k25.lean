module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 646 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove10b13n632k25 : Mid.Policy := ⟨632, 646, 25, 14, 12297, 94143, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove10b13n632k25_25_0 : entry policyMangrove10b13n632k25 25 25 254000 173263 1 1 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_1 : entry policyMangrove10b13n632k25 25 25 173263 108624 2 1 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_2 : entry policyMangrove10b13n632k25 25 25 108624 71787 3 998 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_3 : entry policyMangrove10b13n632k25 25 25 71787 53432 4 998 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_4 : entry policyMangrove10b13n632k25 25 25 53432 46297 4 998 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_5 : entry policyMangrove10b13n632k25 25 25 46297 40918 5 998 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_6 : entry policyMangrove10b13n632k25 25 25 40918 37835 5 998 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_7 : entry policyMangrove10b13n632k25 25 25 37835 35895 5 998 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_8 : entry policyMangrove10b13n632k25 25 25 35895 34979 5 998 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_9 : entry policyMangrove10b13n632k25 25 25 34979 33757 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_10 : entry policyMangrove10b13n632k25 25 25 33757 32149 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_11 : entry policyMangrove10b13n632k25 25 25 32149 30003 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_12 : entry policyMangrove10b13n632k25 25 25 30003 27110 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_13 : entry policyMangrove10b13n632k25 25 25 27110 22357 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_14 : entry policyMangrove10b13n632k25 25 25 22357 13958 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_15 : entry policyMangrove10b13n632k25 25 25 13958 1898 3 0 = true := by decide +kernel

private theorem partMangrove10b13n632k25_25_16 : entry policyMangrove10b13n632k25 25 25 1898 0 1 1 = true := by decide +kernel

theorem cMangrove10b13n632k25_25 : Covers policyMangrove10b13n632k25 25 25 :=
  ChainAt.cons partMangrove10b13n632k25_25_0 (ChainAt.cons partMangrove10b13n632k25_25_1 (ChainAt.cons partMangrove10b13n632k25_25_2 (ChainAt.cons partMangrove10b13n632k25_25_3 (ChainAt.cons partMangrove10b13n632k25_25_4 (ChainAt.cons partMangrove10b13n632k25_25_5 (ChainAt.cons partMangrove10b13n632k25_25_6 (ChainAt.cons partMangrove10b13n632k25_25_7 (ChainAt.cons partMangrove10b13n632k25_25_8 (ChainAt.cons partMangrove10b13n632k25_25_9 (ChainAt.cons partMangrove10b13n632k25_25_10 (ChainAt.cons partMangrove10b13n632k25_25_11 (ChainAt.cons partMangrove10b13n632k25_25_12 (ChainAt.cons partMangrove10b13n632k25_25_13 (ChainAt.cons partMangrove10b13n632k25_25_14 (ChainAt.cons partMangrove10b13n632k25_25_15 (ChainAt.endAt partMangrove10b13n632k25_25_16))))))))))))))))

theorem tableMangrove10b13n632k25 : Table policyMangrove10b13n632k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove10b13n632k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
