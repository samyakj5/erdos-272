module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 690 to 739, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP690k16h16 : Mid.Policy := ⟨690, 739, 8, 5, 8744, 95895, false⟩

private theorem gainP690k16h16 : WorstPoint.Gram.checkGain false 16 34450 690 50 = true := by
  decide +kernel

private theorem tollP690k16h16 : WorstPoint.hitToll policyP690k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP690k16h16_0 : entry false policyP690k16h16 16 16 254000 142879 3 999 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_1 : entry false policyP690k16h16 16 16 142879 112786 3 1515175 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_2 : entry false policyP690k16h16 16 16 112786 91320 3 1346547 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_3 : entry false policyP690k16h16 16 16 91320 78124 3 1211969 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_4 : entry false policyP690k16h16 16 16 78124 68809 4 1121229 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_5 : entry false policyP690k16h16 16 16 68809 61356 4 1052461 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_6 : entry false policyP690k16h16 16 16 61356 55293 4 994007 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_7 : entry false policyP690k16h16 16 16 55293 50283 4 943781 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_8 : entry false policyP690k16h16 16 16 50283 46227 4 900157 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_9 : entry false policyP690k16h16 16 16 46227 42892 4 863221 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_10 : entry false policyP690k16h16 16 16 42892 40119 4 831617 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_11 : entry false policyP690k16h16 16 16 40119 37704 4 804391 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_12 : entry false policyP690k16h16 16 16 37704 35721 4 779903 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_13 : entry false policyP690k16h16 16 16 35721 33938 4 759203 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_14 : entry false policyP690k16h16 16 16 33938 32364 4 740093 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_15 : entry false policyP690k16h16 16 16 32364 31052 4 722801 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_16 : entry false policyP690k16h16 16 16 31052 29818 4 708065 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_17 : entry false policyP690k16h16 16 16 29818 28782 4 693917 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_18 : entry false policyP690k16h16 16 16 28782 27834 4 681813 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_19 : entry false policyP690k16h16 16 16 27834 26986 4 670543 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_20 : entry false policyP690k16h16 16 16 26986 26159 4 660299 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_21 : entry false policyP690k16h16 16 16 26159 24188 4 650150 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_22 : entry false policyP690k16h16 16 16 24188 19060 4 625300 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_23 : entry false policyP690k16h16 16 16 19060 5303 4 555432 0 1000000 = true := by
  decide +kernel

private theorem partP690k16h16_24 : entry false policyP690k16h16 16 16 5303 0 2 294488 0 1000000 = true := by
  decide +kernel

private theorem chainP690k16h16_13 : ChainAt false policyP690k16h16 16 16 35721 0 1000000 :=
  ChainAt.cons partP690k16h16_13 (ChainAt.cons partP690k16h16_14 (ChainAt.cons partP690k16h16_15 (ChainAt.cons partP690k16h16_16 (ChainAt.cons partP690k16h16_17 (ChainAt.cons partP690k16h16_18 (ChainAt.cons partP690k16h16_19 (ChainAt.cons partP690k16h16_20 (ChainAt.cons partP690k16h16_21 (ChainAt.cons partP690k16h16_22 (ChainAt.cons partP690k16h16_23 (ChainAt.endAt partP690k16h16_24)))))))))))

private theorem coverP690k16h16 : Covers false policyP690k16h16 16 16 :=
  ChainAt.cons partP690k16h16_0 (ChainAt.cons partP690k16h16_1 (ChainAt.cons partP690k16h16_2 (ChainAt.cons partP690k16h16_3 (ChainAt.cons partP690k16h16_4 (ChainAt.cons partP690k16h16_5 (ChainAt.cons partP690k16h16_6 (ChainAt.cons partP690k16h16_7 (ChainAt.cons partP690k16h16_8 (ChainAt.cons partP690k16h16_9 (ChainAt.cons partP690k16h16_10 (ChainAt.cons partP690k16h16_11 (ChainAt.cons partP690k16h16_12 (chainP690k16h16_13)))))))))))))

theorem rangeP690k16h16 : Section false 690 739 16 16 :=
  section_of (p:=8744) (u:=95895) (P:=34450) coverP690k16h16 tollP690k16h16 gainP690k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
