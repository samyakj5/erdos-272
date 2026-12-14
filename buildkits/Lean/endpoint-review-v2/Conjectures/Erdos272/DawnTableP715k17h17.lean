module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 715 to 739, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP715k17h17 : Mid.Policy := ⟨715, 739, 8, 5, 8711, 96632, false⟩

private theorem gainP715k17h17 : WorstPoint.Gram.checkGain false 17 36630 715 25 = true := by
  decide +kernel

private theorem tollP715k17h17 : WorstPoint.hitToll policyP715k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP715k17h17_0 : entry false policyP715k17h17 17 17 254000 139341 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_1 : entry false policyP715k17h17 17 17 139341 110752 4 1496339 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_2 : entry false policyP715k17h17 17 17 110752 87999 4 1334379 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_3 : entry false policyP715k17h17 17 17 87999 73556 4 1189787 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_4 : entry false policyP715k17h17 17 17 73556 63820 4 1088051 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_5 : entry false policyP715k17h17 17 17 63820 56891 4 1013707 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_6 : entry false policyP715k17h17 17 17 56891 51860 4 957275 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_7 : entry false policyP715k17h17 17 17 51860 48312 4 914113 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_8 : entry false policyP715k17h17 17 17 48312 45735 4 882401 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_9 : entry false policyP715k17h17 17 17 45735 43831 4 858631 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_10 : entry false policyP715k17h17 17 17 43831 42421 4 840637 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_11 : entry false policyP715k17h17 17 17 42421 41416 4 827057 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_12 : entry false policyP715k17h17 17 17 41416 40571 4 817239 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_13 : entry false policyP715k17h17 17 17 40571 40002 4 808891 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_14 : entry false policyP715k17h17 17 17 40002 39603 4 803221 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_15 : entry false policyP715k17h17 17 17 39603 39298 4 799223 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_16 : entry false policyP715k17h17 17 17 39298 39076 4 796151 0 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_18 : entry false policyP715k17h17 17 17 39076 36682 4 793909 0 40736 = true := by
  decide +kernel

private theorem partP715k17h17_19 : entry false policyP715k17h17 17 17 36682 34207 4 769302 0 40736 = true := by
  decide +kernel

private theorem partP715k17h17_20 : entry false policyP715k17h17 17 17 34207 28833 4 743006 0 40736 = true := by
  decide +kernel

private theorem partP715k17h17_21 : entry false policyP715k17h17 17 17 28833 16915 4 682412 0 40736 = true := by
  decide +kernel

private theorem partP715k17h17_22 : entry false policyP715k17h17 17 17 16915 0 3 523432 0 40736 = true := by
  decide +kernel

private theorem partP715k17h17_23 : entry false policyP715k17h17 17 17 39076 36720 4 793908 40736 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_24 : entry false policyP715k17h17 17 17 36720 31326 4 769700 40736 1000000 = true := by
  decide +kernel

private theorem partP715k17h17_25 : entry false policyP715k17h17 17 17 31326 18444 4 711168 40736 1000000 = true := by
  decide +kernel

private theorem chainP715k17h17_26 : ChainAt false policyP715k17h17 17 17 18444 40736 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18444) < 40736)

private theorem chainP715k17h17_17 : ChainAt false policyP715k17h17 17 17 39076 0 1000000 :=
  ChainAt.split (mid:=40736) (ChainAt.cons partP715k17h17_18 (ChainAt.cons partP715k17h17_19 (ChainAt.cons partP715k17h17_20 (ChainAt.cons partP715k17h17_21 (ChainAt.endAt partP715k17h17_22))))) (ChainAt.cons partP715k17h17_23 (ChainAt.cons partP715k17h17_24 (ChainAt.cons partP715k17h17_25 (chainP715k17h17_26))))

private theorem chainP715k17h17_13 : ChainAt false policyP715k17h17 17 17 40571 0 1000000 :=
  ChainAt.cons partP715k17h17_13 (ChainAt.cons partP715k17h17_14 (ChainAt.cons partP715k17h17_15 (ChainAt.cons partP715k17h17_16 (chainP715k17h17_17))))

private theorem coverP715k17h17 : Covers false policyP715k17h17 17 17 :=
  ChainAt.cons partP715k17h17_0 (ChainAt.cons partP715k17h17_1 (ChainAt.cons partP715k17h17_2 (ChainAt.cons partP715k17h17_3 (ChainAt.cons partP715k17h17_4 (ChainAt.cons partP715k17h17_5 (ChainAt.cons partP715k17h17_6 (ChainAt.cons partP715k17h17_7 (ChainAt.cons partP715k17h17_8 (ChainAt.cons partP715k17h17_9 (ChainAt.cons partP715k17h17_10 (ChainAt.cons partP715k17h17_11 (ChainAt.cons partP715k17h17_12 (chainP715k17h17_13)))))))))))))

theorem rangeP715k17h17 : Section false 715 739 17 17 :=
  section_of (p:=8711) (u:=96632) (P:=36630) coverP715k17h17 tollP715k17h17 gainP715k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
