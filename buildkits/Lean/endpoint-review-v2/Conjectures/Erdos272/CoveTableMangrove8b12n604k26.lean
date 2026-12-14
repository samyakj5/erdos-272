module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove8b12n604k26 : Mid.Policy := ⟨604, 631, 26, 13, 13076, 92345, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove8b12n604k26_26_0 : entry policyMangrove8b12n604k26 26 26 254000 151034 1 1 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_1 : entry policyMangrove8b12n604k26 26 26 151034 98643 2 1 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_2 : entry policyMangrove8b12n604k26 26 26 98643 80382 2 998 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_3 : entry policyMangrove8b12n604k26 26 26 80382 58950 3 998 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_4 : entry policyMangrove8b12n604k26 26 26 58950 46042 4 998 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_5 : entry policyMangrove8b12n604k26 26 26 46042 40538 4 998 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_6 : entry policyMangrove8b12n604k26 26 26 40538 36244 5 998 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_7 : entry policyMangrove8b12n604k26 26 26 36244 33717 5 998 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_8 : entry policyMangrove8b12n604k26 26 26 33717 31823 5 998 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_9 : entry policyMangrove8b12n604k26 26 26 31823 30346 5 998 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_10 : entry policyMangrove8b12n604k26 26 26 30346 29416 4 0 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_11 : entry policyMangrove8b12n604k26 26 26 29416 28237 4 0 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_12 : entry policyMangrove8b12n604k26 26 26 28237 25850 4 0 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_13 : entry policyMangrove8b12n604k26 26 26 25850 21892 4 0 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_14 : entry policyMangrove8b12n604k26 26 26 21892 16266 4 0 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_15 : entry policyMangrove8b12n604k26 26 26 16266 9414 3 0 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_16 : entry policyMangrove8b12n604k26 26 26 9414 2175 2 0 = true := by decide +kernel

private theorem partMangrove8b12n604k26_26_17 : entry policyMangrove8b12n604k26 26 26 2175 0 1 1 = true := by decide +kernel

theorem cMangrove8b12n604k26_26 : Covers policyMangrove8b12n604k26 26 26 :=
  ChainAt.cons partMangrove8b12n604k26_26_0 (ChainAt.cons partMangrove8b12n604k26_26_1 (ChainAt.cons partMangrove8b12n604k26_26_2 (ChainAt.cons partMangrove8b12n604k26_26_3 (ChainAt.cons partMangrove8b12n604k26_26_4 (ChainAt.cons partMangrove8b12n604k26_26_5 (ChainAt.cons partMangrove8b12n604k26_26_6 (ChainAt.cons partMangrove8b12n604k26_26_7 (ChainAt.cons partMangrove8b12n604k26_26_8 (ChainAt.cons partMangrove8b12n604k26_26_9 (ChainAt.cons partMangrove8b12n604k26_26_10 (ChainAt.cons partMangrove8b12n604k26_26_11 (ChainAt.cons partMangrove8b12n604k26_26_12 (ChainAt.cons partMangrove8b12n604k26_26_13 (ChainAt.cons partMangrove8b12n604k26_26_14 (ChainAt.cons partMangrove8b12n604k26_26_15 (ChainAt.cons partMangrove8b12n604k26_26_16 (ChainAt.endAt partMangrove8b12n604k26_26_17)))))))))))))))))

theorem tableMangrove8b12n604k26 : Table policyMangrove8b12n604k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove8b12n604k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
