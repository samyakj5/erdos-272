module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 769, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k19h19 : Mid.Policy := ⟨740, 769, 8, 5, 9261, 100310, false⟩

private theorem gainS740k19h19 : WorstPoint.Gram.checkGain true 19 49218 740 30 = true := by
  decide +kernel

private theorem tollS740k19h19 : WorstPoint.hitToll policyS740k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k19h19_0 : entry true policyS740k19h19 19 19 254000 138689 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_1 : entry true policyS740k19h19 19 19 138689 118273 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_2 : entry true policyS740k19h19 19 19 118273 102428 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_3 : entry true policyS740k19h19 19 19 102428 92453 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_4 : entry true policyS740k19h19 19 19 92453 86805 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_5 : entry true policyS740k19h19 19 19 86805 83370 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_6 : entry true policyS740k19h19 19 19 83370 81550 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_7 : entry true policyS740k19h19 19 19 81550 78549 5 1254473 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_8 : entry true policyS740k19h19 19 19 78549 76431 5 1182917 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_9 : entry true policyS740k19h19 19 19 76431 75080 5 1148637 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_10 : entry true policyS740k19h19 19 19 75080 74243 5 1129805 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_11 : entry true policyS740k19h19 19 19 74243 73758 5 1118979 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_12 : entry true policyS740k19h19 19 19 73758 73403 5 1112951 0 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_14 : entry true policyS740k19h19 19 19 73403 69199 5 1108643 0 79766 = true := by
  decide +kernel

private theorem partS740k19h19_15 : entry true policyS740k19h19 19 19 69199 66569 5 1062845 0 79766 = true := by
  decide +kernel

private theorem partS740k19h19_16 : entry true policyS740k19h19 19 19 66569 63906 5 1037816 0 79766 = true := by
  decide +kernel

private theorem partS740k19h19_17 : entry true policyS740k19h19 19 19 63906 59896 5 1014486 0 79766 = true := by
  decide +kernel

private theorem partS740k19h19_18 : entry true policyS740k19h19 19 19 59896 53748 5 981748 0 79766 = true := by
  decide +kernel

private theorem partS740k19h19_19 : entry true policyS740k19h19 19 19 53748 44212 5 930146 0 79766 = true := by
  decide +kernel

private theorem partS740k19h19_20 : entry true policyS740k19h19 19 19 44212 28659 5 843866 0 79766 = true := by
  decide +kernel

private theorem partS740k19h19_21 : entry true policyS740k19h19 19 19 28659 0 4 679960 0 79766 = true := by
  decide +kernel

private theorem partS740k19h19_22 : entry true policyS740k19h19 19 19 73403 72035 5 1108643 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_23 : entry true policyS740k19h19 19 19 72035 71047 5 1092771 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_24 : entry true policyS740k19h19 19 19 71047 70021 5 1081937 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_25 : entry true policyS740k19h19 19 19 70021 69195 5 1071163 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_26 : entry true policyS740k19h19 19 19 69195 68616 5 1062807 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_27 : entry true policyS740k19h19 19 19 68616 68225 5 1057099 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_28 : entry true policyS740k19h19 19 19 68225 67936 5 1053313 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_29 : entry true policyS740k19h19 19 19 67936 67681 5 1050546 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_30 : entry true policyS740k19h19 19 19 67681 67258 5 1048128 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_31 : entry true policyS740k19h19 19 19 67258 66577 5 1044162 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_32 : entry true policyS740k19h19 19 19 66577 65451 5 1037888 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_33 : entry true policyS740k19h19 19 19 65451 63613 5 1027802 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_34 : entry true policyS740k19h19 19 19 63613 60547 5 1012022 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_35 : entry true policyS740k19h19 19 19 60547 55295 5 987054 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_36 : entry true policyS740k19h19 19 19 55295 46353 5 943396 79766 1000000 = true := by
  decide +kernel

private theorem partS740k19h19_37 : entry true policyS740k19h19 19 19 46353 29470 5 863990 79766 1000000 = true := by
  decide +kernel

private theorem chainS740k19h19_38 : ChainAt true policyS740k19h19 19 19 29470 79766 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 29470) < 79766)

private theorem chainS740k19h19_35 : ChainAt true policyS740k19h19 19 19 60547 79766 1000000 :=
  ChainAt.cons partS740k19h19_35 (ChainAt.cons partS740k19h19_36 (ChainAt.cons partS740k19h19_37 (chainS740k19h19_38)))

private theorem chainS740k19h19_13 : ChainAt true policyS740k19h19 19 19 73403 0 1000000 :=
  ChainAt.split (mid:=79766) (ChainAt.cons partS740k19h19_14 (ChainAt.cons partS740k19h19_15 (ChainAt.cons partS740k19h19_16 (ChainAt.cons partS740k19h19_17 (ChainAt.cons partS740k19h19_18 (ChainAt.cons partS740k19h19_19 (ChainAt.cons partS740k19h19_20 (ChainAt.endAt partS740k19h19_21)))))))) (ChainAt.cons partS740k19h19_22 (ChainAt.cons partS740k19h19_23 (ChainAt.cons partS740k19h19_24 (ChainAt.cons partS740k19h19_25 (ChainAt.cons partS740k19h19_26 (ChainAt.cons partS740k19h19_27 (ChainAt.cons partS740k19h19_28 (ChainAt.cons partS740k19h19_29 (ChainAt.cons partS740k19h19_30 (ChainAt.cons partS740k19h19_31 (ChainAt.cons partS740k19h19_32 (ChainAt.cons partS740k19h19_33 (ChainAt.cons partS740k19h19_34 (chainS740k19h19_35))))))))))))))

private theorem coverS740k19h19 : Covers true policyS740k19h19 19 19 :=
  ChainAt.cons partS740k19h19_0 (ChainAt.cons partS740k19h19_1 (ChainAt.cons partS740k19h19_2 (ChainAt.cons partS740k19h19_3 (ChainAt.cons partS740k19h19_4 (ChainAt.cons partS740k19h19_5 (ChainAt.cons partS740k19h19_6 (ChainAt.cons partS740k19h19_7 (ChainAt.cons partS740k19h19_8 (ChainAt.cons partS740k19h19_9 (ChainAt.cons partS740k19h19_10 (ChainAt.cons partS740k19h19_11 (ChainAt.cons partS740k19h19_12 (chainS740k19h19_13)))))))))))))

theorem rangeS740k19h19 : Section true 740 769 19 19 :=
  section_of (p:=9261) (u:=100310) (P:=49218) coverS740k19h19 tollS740k19h19 gainS740k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
