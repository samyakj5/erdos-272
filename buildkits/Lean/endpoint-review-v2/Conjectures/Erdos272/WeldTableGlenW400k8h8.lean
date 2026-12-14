module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 400 to 449, witness sizes 8 to 8. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyGlenW400k8h8 : Mid.Policy := ⟨400, 449, 16, 8, 9023, 89231, false⟩

private theorem gainGlenW400k8h8 : WorstPoint.Gram.checkGain false 8 11004 400 50 = true := by
  decide +kernel

private theorem tollGlenW400k8h8 : WorstPoint.crestToll policyGlenW400k8h8 8 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partGlenW400k8h8_0 : entry false policyGlenW400k8h8 8 8 254000 73269 1 1 0 1000000 = true := by
  decide +kernel

private theorem partGlenW400k8h8_2 : entry false policyGlenW400k8h8 8 8 73269 64337 2 1087731 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_3 : entry false policyGlenW400k8h8 8 8 64337 54665 2 1019591 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_4 : entry false policyGlenW400k8h8 8 8 54665 45530 2 940223 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_5 : entry false policyGlenW400k8h8 8 8 45530 37616 2 858513 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_6 : entry false policyGlenW400k8h8 8 8 37616 31723 2 780795 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_7 : entry false policyGlenW400k8h8 8 8 31723 25931 2 717441 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_8 : entry false policyGlenW400k8h8 8 8 25931 20146 2 649127 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_9 : entry false policyGlenW400k8h8 8 8 20146 14524 2 572749 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_10 : entry false policyGlenW400k8h8 8 8 14524 9485 2 487065 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_11 : entry false policyGlenW400k8h8 8 8 9485 5653 2 394565 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_12 : entry false policyGlenW400k8h8 8 8 5653 2732 2 305747 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_13 : entry false policyGlenW400k8h8 8 8 2732 0 3 214077 0 79606 = true := by
  decide +kernel

private theorem partGlenW400k8h8_14 : entry false policyGlenW400k8h8 8 8 73269 60251 2 913083 79606 1000000 = true := by
  decide +kernel

private theorem partGlenW400k8h8_15 : entry false policyGlenW400k8h8 8 8 60251 43955 2 757945 79606 1000000 = true := by
  decide +kernel

private theorem partGlenW400k8h8_16 : entry false policyGlenW400k8h8 8 8 43955 23712 2 467167 79606 1000000 = true := by
  decide +kernel

private theorem chainGlenW400k8h8_17 : ChainAt false policyGlenW400k8h8 8 8 23712 79606 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23712) < 79606)

private theorem chainGlenW400k8h8_1 : ChainAt false policyGlenW400k8h8 8 8 73269 0 1000000 :=
  ChainAt.split (mid:=79606) (ChainAt.cons partGlenW400k8h8_2 (ChainAt.cons partGlenW400k8h8_3 (ChainAt.cons partGlenW400k8h8_4 (ChainAt.cons partGlenW400k8h8_5 (ChainAt.cons partGlenW400k8h8_6 (ChainAt.cons partGlenW400k8h8_7 (ChainAt.cons partGlenW400k8h8_8 (ChainAt.cons partGlenW400k8h8_9 (ChainAt.cons partGlenW400k8h8_10 (ChainAt.cons partGlenW400k8h8_11 (ChainAt.cons partGlenW400k8h8_12 (ChainAt.endAt partGlenW400k8h8_13)))))))))))) (ChainAt.cons partGlenW400k8h8_14 (ChainAt.cons partGlenW400k8h8_15 (ChainAt.cons partGlenW400k8h8_16 (chainGlenW400k8h8_17))))

private theorem coverGlenW400k8h8 : Covers false policyGlenW400k8h8 8 8 :=
  ChainAt.cons partGlenW400k8h8_0 (chainGlenW400k8h8_1)

theorem rangeGlenW400k8h8 : Section false 400 449 8 8 :=
  section_of (N:=400) (M:=449) (k:=8) (H:=8) (p:=9023) (u:=89231) (P:=11004) coverGlenW400k8h8 tollGlenW400k8h8 gainGlenW400k8h8
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
