module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 728 to 739, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP728k19h19 : Mid.Policy := ⟨728, 739, 8, 5, 9125, 98252, false⟩

private theorem gainP728k19h19 : WorstPoint.Gram.checkGain false 19 41418 728 12 = true := by
  decide +kernel

private theorem tollP728k19h19 : WorstPoint.hitToll policyP728k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP728k19h19_0 : entry false policyP728k19h19 19 19 254000 142867 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_1 : entry false policyP728k19h19 19 19 142867 117111 4 1515113 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_2 : entry false policyP728k19h19 19 19 117111 99495 4 1372061 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_3 : entry false policyP728k19h19 19 19 99495 87943 5 1264915 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_4 : entry false policyP728k19h19 19 19 87943 80857 5 1189409 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_5 : entry false policyP728k19h19 19 19 80857 76109 5 1140617 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_6 : entry false policyP728k19h19 19 19 76109 72939 5 1106717 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_7 : entry false policyP728k19h19 19 19 72939 70827 5 1083491 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_8 : entry false policyP728k19h19 19 19 70827 69346 5 1067735 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_9 : entry false policyP728k19h19 19 19 69346 68345 5 1056547 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_10 : entry false policyP728k19h19 19 19 68345 67638 5 1048917 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_11 : entry false policyP728k19h19 19 19 67638 67134 5 1043495 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_12 : entry false policyP728k19h19 19 19 67134 66828 5 1039611 0 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_14 : entry false policyP728k19h19 19 19 66828 62887 5 1037247 0 72014 = true := by
  decide +kernel

private theorem partP728k19h19_15 : entry false policyP728k19h19 19 19 62887 60465 5 1006293 0 72014 = true := by
  decide +kernel

private theorem partP728k19h19_16 : entry false policyP728k19h19 19 19 60465 56951 4 986786 0 72014 = true := by
  decide +kernel

private theorem partP728k19h19_17 : entry false policyP728k19h19 19 19 56951 51208 4 957778 0 72014 = true := by
  decide +kernel

private theorem partP728k19h19_18 : entry false policyP728k19h19 19 19 51208 41795 4 908368 0 72014 = true := by
  decide +kernel

private theorem partP728k19h19_19 : entry false policyP728k19h19 19 19 41795 25957 4 820954 0 72014 = true := by
  decide +kernel

private theorem partP728k19h19_20 : entry false policyP728k19h19 19 19 25957 0 4 647648 0 72014 = true := by
  decide +kernel

private theorem partP728k19h19_21 : entry false policyP728k19h19 19 19 66828 65219 5 1037247 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_22 : entry false policyP728k19h19 19 19 65219 63784 5 1024723 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_23 : entry false policyP728k19h19 19 19 63784 62779 5 1013421 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_24 : entry false policyP728k19h19 19 19 62779 62040 5 1005431 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_25 : entry false policyP728k19h19 19 19 62040 61215 4 999514 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_26 : entry false policyP728k19h19 19 19 61215 59808 4 992868 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_27 : entry false policyP728k19h19 19 19 59808 57370 4 981428 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_28 : entry false policyP728k19h19 19 19 57370 53212 4 961282 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_29 : entry false policyP728k19h19 19 19 53212 45843 4 925910 72014 1000000 = true := by
  decide +kernel

private theorem partP728k19h19_30 : entry false policyP728k19h19 19 19 45843 32324 4 859640 72014 1000000 = true := by
  decide +kernel

private theorem chainP728k19h19_31 : ChainAt false policyP728k19h19 19 19 32324 72014 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 32324) < 72014)

private theorem chainP728k19h19_13 : ChainAt false policyP728k19h19 19 19 66828 0 1000000 :=
  ChainAt.split (mid:=72014) (ChainAt.cons partP728k19h19_14 (ChainAt.cons partP728k19h19_15 (ChainAt.cons partP728k19h19_16 (ChainAt.cons partP728k19h19_17 (ChainAt.cons partP728k19h19_18 (ChainAt.cons partP728k19h19_19 (ChainAt.endAt partP728k19h19_20))))))) (ChainAt.cons partP728k19h19_21 (ChainAt.cons partP728k19h19_22 (ChainAt.cons partP728k19h19_23 (ChainAt.cons partP728k19h19_24 (ChainAt.cons partP728k19h19_25 (ChainAt.cons partP728k19h19_26 (ChainAt.cons partP728k19h19_27 (ChainAt.cons partP728k19h19_28 (ChainAt.cons partP728k19h19_29 (ChainAt.cons partP728k19h19_30 (chainP728k19h19_31)))))))))))

private theorem coverP728k19h19 : Covers false policyP728k19h19 19 19 :=
  ChainAt.cons partP728k19h19_0 (ChainAt.cons partP728k19h19_1 (ChainAt.cons partP728k19h19_2 (ChainAt.cons partP728k19h19_3 (ChainAt.cons partP728k19h19_4 (ChainAt.cons partP728k19h19_5 (ChainAt.cons partP728k19h19_6 (ChainAt.cons partP728k19h19_7 (ChainAt.cons partP728k19h19_8 (ChainAt.cons partP728k19h19_9 (ChainAt.cons partP728k19h19_10 (ChainAt.cons partP728k19h19_11 (ChainAt.cons partP728k19h19_12 (chainP728k19h19_13)))))))))))))

theorem rangeP728k19h19 : Section false 728 739 19 19 :=
  section_of (p:=9125) (u:=98252) (P:=41418) coverP728k19h19 tollP728k19h19 gainP728k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
