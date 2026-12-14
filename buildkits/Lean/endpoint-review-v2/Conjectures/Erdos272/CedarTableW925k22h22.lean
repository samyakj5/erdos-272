module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 925 to 949, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW925k22h22 : Mid.Policy := ⟨925, 949, 8, 5, 7831, 97779, false⟩

private theorem gainW925k22h22 : WorstPoint.Gram.checkGain false 22 49914 925 25 = true := by
  decide +kernel

private theorem tollW925k22h22 : WorstPoint.hitToll policyW925k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW925k22h22_0 : entry false policyW925k22h22 22 22 254000 141578 5 999 = true := by
  decide +kernel

private theorem partW925k22h22_1 : entry false policyW925k22h22 22 22 141578 121500 5 999 = true := by
  decide +kernel

private theorem partW925k22h22_2 : entry false policyW925k22h22 22 22 121500 108741 5 999 = true := by
  decide +kernel

private theorem partW925k22h22_3 : entry false policyW925k22h22 22 22 108741 86927 5 999 = true := by
  decide +kernel

private theorem partW925k22h22_4 : entry false policyW925k22h22 22 22 86927 75977 6 999 = true := by
  decide +kernel

private theorem partW925k22h22_5 : entry false policyW925k22h22 22 22 75977 69899 6 999 = true := by
  decide +kernel

private theorem partW925k22h22_6 : entry false policyW925k22h22 22 22 69899 63184 5 0 = true := by
  decide +kernel

private theorem partW925k22h22_7 : entry false policyW925k22h22 22 22 63184 53554 5 0 = true := by
  decide +kernel

private theorem partW925k22h22_8 : entry false policyW925k22h22 22 22 53554 39523 5 0 = true := by
  decide +kernel

private theorem partW925k22h22_9 : entry false policyW925k22h22 22 22 39523 18208 5 0 = true := by
  decide +kernel

private theorem partW925k22h22_10 : entry false policyW925k22h22 22 22 18208 0 3 0 = true := by
  decide +kernel

private theorem coverW925k22h22 : Covers false policyW925k22h22 22 22 :=
  ChainAt.cons partW925k22h22_0 (ChainAt.cons partW925k22h22_1 (ChainAt.cons partW925k22h22_2 (ChainAt.cons partW925k22h22_3 (ChainAt.cons partW925k22h22_4 (ChainAt.cons partW925k22h22_5 (ChainAt.cons partW925k22h22_6 (ChainAt.cons partW925k22h22_7 (ChainAt.cons partW925k22h22_8 (ChainAt.cons partW925k22h22_9 (ChainAt.endAt partW925k22h22_10))))))))))

theorem rangeW925k22h22 : Section false 925 949 22 22 :=
  section_of (p:=7831) (u:=97779) (P:=49914) coverW925k22h22 tollW925k22h22 gainW925k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
