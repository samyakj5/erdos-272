module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove9b12n604k25 : Mid.Policy := ⟨604, 631, 25, 13, 12980, 93486, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove9b12n604k25_25_0 : entry policyMangrove9b12n604k25 25 25 254000 148237 1 1 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_1 : entry policyMangrove9b12n604k25 25 25 148237 97642 2 1 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_2 : entry policyMangrove9b12n604k25 25 25 97642 78524 2 998 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_3 : entry policyMangrove9b12n604k25 25 25 78524 57402 3 998 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_4 : entry policyMangrove9b12n604k25 25 25 57402 44438 4 998 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_5 : entry policyMangrove9b12n604k25 25 25 44438 38527 4 998 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_6 : entry policyMangrove9b12n604k25 25 25 38527 34226 5 998 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_7 : entry policyMangrove9b12n604k25 25 25 34226 31431 5 998 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_8 : entry policyMangrove9b12n604k25 25 25 31431 29398 5 998 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_9 : entry policyMangrove9b12n604k25 25 25 29398 27808 5 998 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_10 : entry policyMangrove9b12n604k25 25 25 27808 26861 4 0 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_11 : entry policyMangrove9b12n604k25 25 25 26861 24798 4 0 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_12 : entry policyMangrove9b12n604k25 25 25 24798 21795 4 0 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_13 : entry policyMangrove9b12n604k25 25 25 21795 16539 4 0 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_14 : entry policyMangrove9b12n604k25 25 25 16539 10854 3 0 = true := by decide +kernel

private theorem partMangrove9b12n604k25_25_15 : entry policyMangrove9b12n604k25 25 25 10854 0 3 0 = true := by decide +kernel

theorem cMangrove9b12n604k25_25 : Covers policyMangrove9b12n604k25 25 25 :=
  ChainAt.cons partMangrove9b12n604k25_25_0 (ChainAt.cons partMangrove9b12n604k25_25_1 (ChainAt.cons partMangrove9b12n604k25_25_2 (ChainAt.cons partMangrove9b12n604k25_25_3 (ChainAt.cons partMangrove9b12n604k25_25_4 (ChainAt.cons partMangrove9b12n604k25_25_5 (ChainAt.cons partMangrove9b12n604k25_25_6 (ChainAt.cons partMangrove9b12n604k25_25_7 (ChainAt.cons partMangrove9b12n604k25_25_8 (ChainAt.cons partMangrove9b12n604k25_25_9 (ChainAt.cons partMangrove9b12n604k25_25_10 (ChainAt.cons partMangrove9b12n604k25_25_11 (ChainAt.cons partMangrove9b12n604k25_25_12 (ChainAt.cons partMangrove9b12n604k25_25_13 (ChainAt.cons partMangrove9b12n604k25_25_14 (ChainAt.endAt partMangrove9b12n604k25_25_15)))))))))))))))

theorem tableMangrove9b12n604k25 : Table policyMangrove9b12n604k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove9b12n604k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
