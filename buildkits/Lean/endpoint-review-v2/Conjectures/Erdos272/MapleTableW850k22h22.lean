module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k22h22 : Mid.Policy := ⟨850, 899, 7, 5, 8600, 98167, false⟩

private theorem gainW850k22h22 : WorstPoint.Gram.checkGain false 22 48955 850 50 = true := by
  decide +kernel

private theorem tollW850k22h22 : WorstPoint.hitToll policyW850k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k22h22_0 : entry false policyW850k22h22 22 22 254000 136210 5 999 = true := by
  decide +kernel

private theorem partW850k22h22_1 : entry false policyW850k22h22 22 22 136210 117410 5 999 = true := by
  decide +kernel

private theorem partW850k22h22_2 : entry false policyW850k22h22 22 22 117410 102716 5 999 = true := by
  decide +kernel

private theorem partW850k22h22_3 : entry false policyW850k22h22 22 22 102716 94512 5 999 = true := by
  decide +kernel

private theorem partW850k22h22_4 : entry false policyW850k22h22 22 22 94512 90027 6 999 = true := by
  decide +kernel

private theorem partW850k22h22_5 : entry false policyW850k22h22 22 22 90027 87437 6 999 = true := by
  decide +kernel

private theorem partW850k22h22_6 : entry false policyW850k22h22 22 22 87437 86088 6 999 = true := by
  decide +kernel

private theorem partW850k22h22_7 : entry false policyW850k22h22 22 22 86088 85280 6 999 = true := by
  decide +kernel

private theorem partW850k22h22_8 : entry false policyW850k22h22 22 22 85280 84706 6 999 = true := by
  decide +kernel

private theorem partW850k22h22_9 : entry false policyW850k22h22 22 22 84706 83927 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_10 : entry false policyW850k22h22 22 22 83927 82890 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_11 : entry false policyW850k22h22 22 22 82890 81454 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_12 : entry false policyW850k22h22 22 22 81454 79556 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_13 : entry false policyW850k22h22 22 22 79556 77019 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_14 : entry false policyW850k22h22 22 22 77019 73475 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_15 : entry false policyW850k22h22 22 22 73475 68592 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_16 : entry false policyW850k22h22 22 22 68592 61642 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_17 : entry false policyW850k22h22 22 22 61642 51777 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_18 : entry false policyW850k22h22 22 22 51777 37372 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_19 : entry false policyW850k22h22 22 22 37372 15371 5 0 = true := by
  decide +kernel

private theorem partW850k22h22_20 : entry false policyW850k22h22 22 22 15371 0 2 0 = true := by
  decide +kernel

private theorem coverW850k22h22 : Covers false policyW850k22h22 22 22 :=
  ChainAt.cons partW850k22h22_0 (ChainAt.cons partW850k22h22_1 (ChainAt.cons partW850k22h22_2 (ChainAt.cons partW850k22h22_3 (ChainAt.cons partW850k22h22_4 (ChainAt.cons partW850k22h22_5 (ChainAt.cons partW850k22h22_6 (ChainAt.cons partW850k22h22_7 (ChainAt.cons partW850k22h22_8 (ChainAt.cons partW850k22h22_9 (ChainAt.cons partW850k22h22_10 (ChainAt.cons partW850k22h22_11 (ChainAt.cons partW850k22h22_12 (ChainAt.cons partW850k22h22_13 (ChainAt.cons partW850k22h22_14 (ChainAt.cons partW850k22h22_15 (ChainAt.cons partW850k22h22_16 (ChainAt.cons partW850k22h22_17 (ChainAt.cons partW850k22h22_18 (ChainAt.cons partW850k22h22_19 (ChainAt.endAt partW850k22h22_20))))))))))))))))))))

theorem rangeW850k22h22 : Section false 850 899 22 22 :=
  section_of (p:=8600) (u:=98167) (P:=48955) coverW850k22h22 tollW850k22h22 gainW850k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
