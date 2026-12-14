module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove17b18n575k30 : Mid.Policy := ⟨575, 631, 30, 19, 14864, 102163, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove17b18n575k30_30_0 : entry policyMangrove17b18n575k30 30 30 254000 190251 3 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_1 : entry policyMangrove17b18n575k30 30 30 190251 162144 5 1 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_2 : entry policyMangrove17b18n575k30 30 30 162144 146734 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_3 : entry policyMangrove17b18n575k30 30 30 146734 137542 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_4 : entry policyMangrove17b18n575k30 30 30 137542 132031 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_5 : entry policyMangrove17b18n575k30 30 30 132031 128646 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_6 : entry policyMangrove17b18n575k30 30 30 128646 126666 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_7 : entry policyMangrove17b18n575k30 30 30 126666 125275 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_8 : entry policyMangrove17b18n575k30 30 30 125275 124450 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_9 : entry policyMangrove17b18n575k30 30 30 124450 115566 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_10 : entry policyMangrove17b18n575k30 30 30 115566 105032 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_11 : entry policyMangrove17b18n575k30 30 30 105032 91748 5 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_12 : entry policyMangrove17b18n575k30 30 30 91748 82978 4 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_13 : entry policyMangrove17b18n575k30 30 30 82978 74852 4 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_14 : entry policyMangrove17b18n575k30 30 30 74852 67119 4 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_15 : entry policyMangrove17b18n575k30 30 30 67119 59739 4 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_16 : entry policyMangrove17b18n575k30 30 30 59739 52252 4 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_17 : entry policyMangrove17b18n575k30 30 30 52252 44874 4 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_18 : entry policyMangrove17b18n575k30 30 30 44874 36059 4 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_19 : entry policyMangrove17b18n575k30 30 30 36059 26085 4 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_20 : entry policyMangrove17b18n575k30 30 30 26085 16745 3 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_21 : entry policyMangrove17b18n575k30 30 30 16745 1422 3 0 = true := by decide +kernel

private theorem partMangrove17b18n575k30_30_22 : entry policyMangrove17b18n575k30 30 30 1422 0 1 1 = true := by decide +kernel

theorem cMangrove17b18n575k30_30 : Covers policyMangrove17b18n575k30 30 30 :=
  ChainAt.cons partMangrove17b18n575k30_30_0 (ChainAt.cons partMangrove17b18n575k30_30_1 (ChainAt.cons partMangrove17b18n575k30_30_2 (ChainAt.cons partMangrove17b18n575k30_30_3 (ChainAt.cons partMangrove17b18n575k30_30_4 (ChainAt.cons partMangrove17b18n575k30_30_5 (ChainAt.cons partMangrove17b18n575k30_30_6 (ChainAt.cons partMangrove17b18n575k30_30_7 (ChainAt.cons partMangrove17b18n575k30_30_8 (ChainAt.cons partMangrove17b18n575k30_30_9 (ChainAt.cons partMangrove17b18n575k30_30_10 (ChainAt.cons partMangrove17b18n575k30_30_11 (ChainAt.cons partMangrove17b18n575k30_30_12 (ChainAt.cons partMangrove17b18n575k30_30_13 (ChainAt.cons partMangrove17b18n575k30_30_14 (ChainAt.cons partMangrove17b18n575k30_30_15 (ChainAt.cons partMangrove17b18n575k30_30_16 (ChainAt.cons partMangrove17b18n575k30_30_17 (ChainAt.cons partMangrove17b18n575k30_30_18 (ChainAt.cons partMangrove17b18n575k30_30_19 (ChainAt.cons partMangrove17b18n575k30_30_20 (ChainAt.cons partMangrove17b18n575k30_30_21 (ChainAt.endAt partMangrove17b18n575k30_30_22))))))))))))))))))))))

theorem tableMangrove17b18n575k30 : Table policyMangrove17b18n575k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove17b18n575k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
