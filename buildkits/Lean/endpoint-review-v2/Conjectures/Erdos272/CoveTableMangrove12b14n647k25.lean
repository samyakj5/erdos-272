module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 647 through 660 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove12b14n647k25 : Mid.Policy := ⟨647, 660, 25, 15, 11996, 95989, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove12b14n647k25_25_0 : entry policyMangrove12b14n647k25 25 25 254000 203857 1 1 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_1 : entry policyMangrove12b14n647k25 25 25 203857 123941 2 1 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_2 : entry policyMangrove12b14n647k25 25 25 123941 93178 3 1 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_3 : entry policyMangrove12b14n647k25 25 25 93178 75447 3 998 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_4 : entry policyMangrove12b14n647k25 25 25 75447 60545 4 998 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_5 : entry policyMangrove12b14n647k25 25 25 60545 54800 4 998 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_6 : entry policyMangrove12b14n647k25 25 25 54800 49908 5 998 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_7 : entry policyMangrove12b14n647k25 25 25 49908 47217 5 998 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_8 : entry policyMangrove12b14n647k25 25 25 47217 46102 5 998 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_9 : entry policyMangrove12b14n647k25 25 25 46102 45057 5 998 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_10 : entry policyMangrove12b14n647k25 25 25 45057 44407 5 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_11 : entry policyMangrove12b14n647k25 25 25 44407 43690 5 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_12 : entry policyMangrove12b14n647k25 25 25 43690 42857 5 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_13 : entry policyMangrove12b14n647k25 25 25 42857 41753 5 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_14 : entry policyMangrove12b14n647k25 25 25 41753 40434 5 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_15 : entry policyMangrove12b14n647k25 25 25 40434 38499 5 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_16 : entry policyMangrove12b14n647k25 25 25 38499 36304 4 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_17 : entry policyMangrove12b14n647k25 25 25 36304 33419 4 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_18 : entry policyMangrove12b14n647k25 25 25 33419 28984 4 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_19 : entry policyMangrove12b14n647k25 25 25 28984 22232 4 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_20 : entry policyMangrove12b14n647k25 25 25 22232 11036 4 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_21 : entry policyMangrove12b14n647k25 25 25 11036 1039 2 0 = true := by decide +kernel

private theorem partMangrove12b14n647k25_25_22 : entry policyMangrove12b14n647k25 25 25 1039 0 1 1 = true := by decide +kernel

theorem cMangrove12b14n647k25_25 : Covers policyMangrove12b14n647k25 25 25 :=
  ChainAt.cons partMangrove12b14n647k25_25_0 (ChainAt.cons partMangrove12b14n647k25_25_1 (ChainAt.cons partMangrove12b14n647k25_25_2 (ChainAt.cons partMangrove12b14n647k25_25_3 (ChainAt.cons partMangrove12b14n647k25_25_4 (ChainAt.cons partMangrove12b14n647k25_25_5 (ChainAt.cons partMangrove12b14n647k25_25_6 (ChainAt.cons partMangrove12b14n647k25_25_7 (ChainAt.cons partMangrove12b14n647k25_25_8 (ChainAt.cons partMangrove12b14n647k25_25_9 (ChainAt.cons partMangrove12b14n647k25_25_10 (ChainAt.cons partMangrove12b14n647k25_25_11 (ChainAt.cons partMangrove12b14n647k25_25_12 (ChainAt.cons partMangrove12b14n647k25_25_13 (ChainAt.cons partMangrove12b14n647k25_25_14 (ChainAt.cons partMangrove12b14n647k25_25_15 (ChainAt.cons partMangrove12b14n647k25_25_16 (ChainAt.cons partMangrove12b14n647k25_25_17 (ChainAt.cons partMangrove12b14n647k25_25_18 (ChainAt.cons partMangrove12b14n647k25_25_19 (ChainAt.cons partMangrove12b14n647k25_25_20 (ChainAt.cons partMangrove12b14n647k25_25_21 (ChainAt.endAt partMangrove12b14n647k25_25_22))))))))))))))))))))))

theorem tableMangrove12b14n647k25 : Table policyMangrove12b14n647k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove12b14n647k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
