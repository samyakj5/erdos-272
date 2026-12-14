module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 538 to 574, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP538k14h14 : Mid.Policy := ⟨538, 574, 37, 14, 9897, 95821, false⟩

private theorem gainP538k14h14 : WorstPoint.Gram.checkGain false 14 27751 538 37 = true := by
  decide +kernel

private theorem tollP538k14h14 : WorstPoint.crestToll policyP538k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP538k14h14_0 : entry false policyP538k14h14 14 14 254000 235348 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_1 : entry false policyP538k14h14 14 14 235348 220007 2 1945509 0 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_2 : entry false policyP538k14h14 14 14 220007 209615 2 1881199 0 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_3 : entry false policyP538k14h14 14 14 209615 202241 2 1836351 0 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_4 : entry false policyP538k14h14 14 14 202241 197937 2 1803851 0 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_5 : entry false policyP538k14h14 14 14 197937 195608 2 1784607 0 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_6 : entry false policyP538k14h14 14 14 195608 193961 2 1774105 0 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_8 : entry false policyP538k14h14 14 14 193961 180908 3 1766643 0 263275 = true := by
  decide +kernel

private theorem partP538k14h14_9 : entry false policyP538k14h14 14 14 180908 168747 3 1706333 0 263275 = true := by
  decide +kernel

private theorem partP538k14h14_10 : entry false policyP538k14h14 14 14 168747 160565 3 1648155 0 263275 = true := by
  decide +kernel

private theorem partP538k14h14_11 : entry false policyP538k14h14 14 14 160565 154255 3 1607825 0 263275 = true := by
  decide +kernel

private theorem partP538k14h14_12 : entry false policyP538k14h14 14 14 154255 149638 3 1576015 0 263275 = true := by
  decide +kernel

private theorem partP538k14h14_13 : entry false policyP538k14h14 14 14 149638 146405 3 1552325 0 263275 = true := by
  decide +kernel

private theorem partP538k14h14_14 : entry false policyP538k14h14 14 14 146405 144564 3 1535519 0 263275 = true := by
  decide +kernel

private theorem partP538k14h14_16 : entry false policyP538k14h14 14 14 144564 130003 3 1525865 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_17 : entry false policyP538k14h14 14 14 130003 118369 3 1447239 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_18 : entry false policyP538k14h14 14 14 118369 102633 3 1381193 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_19 : entry false policyP538k14h14 14 14 102633 89070 4 1286457 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_20 : entry false policyP538k14h14 14 14 89070 77193 4 1198785 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_21 : entry false policyP538k14h14 14 14 77193 68126 4 1116347 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_22 : entry false policyP538k14h14 14 14 68126 61615 4 1049041 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_23 : entry false policyP538k14h14 14 14 61615 56878 4 997897 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_24 : entry false policyP538k14h14 14 14 56878 52382 4 958967 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_25 : entry false policyP538k14h14 14 14 52382 48425 4 920487 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_26 : entry false policyP538k14h14 14 14 48425 45014 4 885229 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_27 : entry false policyP538k14h14 14 14 45014 42257 4 853663 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_28 : entry false policyP538k14h14 14 14 42257 39813 4 827263 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_29 : entry false policyP538k14h14 14 14 39813 37637 4 803129 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_30 : entry false policyP538k14h14 14 14 37637 36063 4 781013 0 131637 = true := by
  decide +kernel

private theorem partP538k14h14_32 : entry false policyP538k14h14 14 14 36063 30722 4 764613 0 37467 = true := by
  decide +kernel

private theorem partP538k14h14_33 : entry false policyP538k14h14 14 14 30722 27464 4 706109 0 37467 = true := by
  decide +kernel

private theorem partP538k14h14_34 : entry false policyP538k14h14 14 14 27464 25478 4 667893 0 37467 = true := by
  decide +kernel

private theorem partP538k14h14_36 : entry false policyP538k14h14 14 14 25478 21838 4 987731631204 0 18733 = true := by
  decide +kernel

private theorem partP538k14h14_37 : entry false policyP538k14h14 14 14 21838 14327 4 1005165601272 0 18733 = true := by
  decide +kernel

private theorem partP538k14h14_38 : entry false policyP538k14h14 14 14 14327 0 3 483782 0 18733 = true := by
  decide +kernel

private theorem partP538k14h14_39 : entry false policyP538k14h14 14 14 25478 19903 4 913391464962 18733 37467 = true := by
  decide +kernel

private theorem partP538k14h14_40 : entry false policyP538k14h14 14 14 19903 6027 4 454762 18733 37467 = true := by
  decide +kernel

private theorem chainP538k14h14_41 : ChainAt false policyP538k14h14 14 14 6027 18733 37467 :=
  ChainAt.close (by decide +kernel : min 37467 (Maple.exteriorCost 6027) < 18733)

private theorem chainP538k14h14_35 : ChainAt false policyP538k14h14 14 14 25478 0 37467 :=
  ChainAt.split (mid:=18733) (ChainAt.cons partP538k14h14_36 (ChainAt.cons partP538k14h14_37 (ChainAt.endAt partP538k14h14_38))) (ChainAt.cons partP538k14h14_39 (ChainAt.cons partP538k14h14_40 (chainP538k14h14_41)))

private theorem partP538k14h14_42 : entry false policyP538k14h14 14 14 36063 28810 4 611807 37467 131637 = true := by
  decide +kernel

private theorem partP538k14h14_43 : entry false policyP538k14h14 14 14 28810 21859 4 488395 37467 131637 = true := by
  decide +kernel

private theorem partP538k14h14_44 : entry false policyP538k14h14 14 14 21859 4147 4 315780 37467 131637 = true := by
  decide +kernel

private theorem chainP538k14h14_45 : ChainAt false policyP538k14h14 14 14 4147 37467 131637 :=
  ChainAt.close (by decide +kernel : min 131637 (Maple.exteriorCost 4147) < 37467)

private theorem chainP538k14h14_31 : ChainAt false policyP538k14h14 14 14 36063 0 131637 :=
  ChainAt.split (mid:=37467) (ChainAt.cons partP538k14h14_32 (ChainAt.cons partP538k14h14_33 (ChainAt.cons partP538k14h14_34 (chainP538k14h14_35)))) (ChainAt.cons partP538k14h14_42 (ChainAt.cons partP538k14h14_43 (ChainAt.cons partP538k14h14_44 (chainP538k14h14_45))))

private theorem chainP538k14h14_27 : ChainAt false policyP538k14h14 14 14 45014 0 131637 :=
  ChainAt.cons partP538k14h14_27 (ChainAt.cons partP538k14h14_28 (ChainAt.cons partP538k14h14_29 (ChainAt.cons partP538k14h14_30 (chainP538k14h14_31))))

private theorem partP538k14h14_46 : entry false policyP538k14h14 14 14 144564 116987 3 1421203 131637 263275 = true := by
  decide +kernel

private theorem partP538k14h14_47 : entry false policyP538k14h14 14 14 116987 95272 3 1210619 131637 263275 = true := by
  decide +kernel

private theorem partP538k14h14_48 : entry false policyP538k14h14 14 14 95272 71727 4 1003511 131637 263275 = true := by
  decide +kernel

private theorem partP538k14h14_49 : entry false policyP538k14h14 14 14 71727 45295 4 673059 131637 263275 = true := by
  decide +kernel

private theorem chainP538k14h14_50 : ChainAt false policyP538k14h14 14 14 45295 131637 263275 :=
  ChainAt.close (by decide +kernel : min 263275 (Maple.exteriorCost 45295) < 131637)

private theorem chainP538k14h14_15 : ChainAt false policyP538k14h14 14 14 144564 0 263275 :=
  ChainAt.split (mid:=131637) (ChainAt.cons partP538k14h14_16 (ChainAt.cons partP538k14h14_17 (ChainAt.cons partP538k14h14_18 (ChainAt.cons partP538k14h14_19 (ChainAt.cons partP538k14h14_20 (ChainAt.cons partP538k14h14_21 (ChainAt.cons partP538k14h14_22 (ChainAt.cons partP538k14h14_23 (ChainAt.cons partP538k14h14_24 (ChainAt.cons partP538k14h14_25 (ChainAt.cons partP538k14h14_26 (chainP538k14h14_27)))))))))))) (ChainAt.cons partP538k14h14_46 (ChainAt.cons partP538k14h14_47 (ChainAt.cons partP538k14h14_48 (ChainAt.cons partP538k14h14_49 (chainP538k14h14_50)))))

private theorem chainP538k14h14_13 : ChainAt false policyP538k14h14 14 14 149638 0 263275 :=
  ChainAt.cons partP538k14h14_13 (ChainAt.cons partP538k14h14_14 (chainP538k14h14_15))

private theorem partP538k14h14_51 : entry false policyP538k14h14 14 14 193961 170850 3 1660459 263275 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_52 : entry false policyP538k14h14 14 14 170850 135704 3 1482685 263275 1000000 = true := by
  decide +kernel

private theorem partP538k14h14_53 : entry false policyP538k14h14 14 14 135704 98494 3 1116633 263275 1000000 = true := by
  decide +kernel

private theorem chainP538k14h14_54 : ChainAt false policyP538k14h14 14 14 98494 263275 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 98494) < 263275)

private theorem chainP538k14h14_7 : ChainAt false policyP538k14h14 14 14 193961 0 1000000 :=
  ChainAt.split (mid:=263275) (ChainAt.cons partP538k14h14_8 (ChainAt.cons partP538k14h14_9 (ChainAt.cons partP538k14h14_10 (ChainAt.cons partP538k14h14_11 (ChainAt.cons partP538k14h14_12 (chainP538k14h14_13)))))) (ChainAt.cons partP538k14h14_51 (ChainAt.cons partP538k14h14_52 (ChainAt.cons partP538k14h14_53 (chainP538k14h14_54))))

private theorem coverP538k14h14 : Covers false policyP538k14h14 14 14 :=
  ChainAt.cons partP538k14h14_0 (ChainAt.cons partP538k14h14_1 (ChainAt.cons partP538k14h14_2 (ChainAt.cons partP538k14h14_3 (ChainAt.cons partP538k14h14_4 (ChainAt.cons partP538k14h14_5 (ChainAt.cons partP538k14h14_6 (chainP538k14h14_7)))))))

theorem rangeP538k14h14 : Section false 538 574 14 14 :=
  section_of (N:=538) (M:=574) (k:=14) (H:=14) (p:=9897) (u:=95821) (P:=27751) coverP538k14h14 tollP538k14h14 gainP538k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
