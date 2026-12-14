module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 728 to 739, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL728k19h19 : Mid.Policy := ⟨728, 739, 8, 5, 9125, 101309, false⟩

private theorem gainL728k19h19 : WorstPoint.Gram.checkGain true 18 46706 728 12 = true := by
  decide +kernel

private theorem tollL728k19h19 : WorstPoint.hitToll policyL728k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL728k19h19_0 : entry false policyL728k19h19 19 19 254000 139810 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_1 : entry false policyL728k19h19 19 19 139810 118869 4 1498849 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_2 : entry false policyL728k19h19 19 19 118869 102953 5 1382297 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_3 : entry false policyL728k19h19 19 19 102953 92297 5 1286653 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_4 : entry false policyL728k19h19 19 19 92297 85451 5 1218419 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_5 : entry false policyL728k19h19 19 19 85451 81005 5 1172483 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_6 : entry false policyL728k19h19 19 19 81005 78290 5 1141657 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_7 : entry false policyL728k19h19 19 19 78290 76452 5 1122417 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_8 : entry false policyL728k19h19 19 19 76452 75241 5 1109201 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_9 : entry false policyL728k19h19 19 19 75241 74510 5 1100405 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_10 : entry false policyL728k19h19 19 19 74510 73911 5 1095063 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_11 : entry false policyL728k19h19 19 19 73911 73530 5 1090665 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_12 : entry false policyL728k19h19 19 19 73530 73295 5 1087859 0 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_14 : entry false policyL728k19h19 19 19 73295 69010 5 1086123 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_15 : entry false policyL728k19h19 19 19 69010 66607 5 1053993 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_16 : entry false policyL728k19h19 19 19 66607 64471 4 1035534 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_17 : entry false policyL728k19h19 19 19 64471 60871 4 1018846 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_18 : entry false policyL728k19h19 19 19 60871 54941 4 990082 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_19 : entry false policyL728k19h19 19 19 54941 45295 4 940780 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_20 : entry false policyL728k19h19 19 19 45295 29352 4 854506 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_21 : entry false policyL728k19h19 19 19 29352 286 4 688498 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_22 : entry false policyL728k19h19 19 19 286 0 2 70848 0 79637 = true := by
  decide +kernel

private theorem partL728k19h19_23 : entry false policyL728k19h19 19 19 73295 71912 5 1086123 79637 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_24 : entry false policyL728k19h19 19 19 71912 70786 5 1075859 79637 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_25 : entry false policyL728k19h19 19 19 70786 70009 5 1067427 79637 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_26 : entry false policyL728k19h19 19 19 70009 69387 5 1061571 79637 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_27 : entry false policyL728k19h19 19 19 69387 68940 5 1056859 79637 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_28 : entry false policyL728k19h19 19 19 68940 68606 5 1053459 79637 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_29 : entry false policyL728k19h19 19 19 68606 68334 5 1050911 79637 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_31 : entry false policyL728k19h19 19 19 68334 66358 5 1048833 79637 113596 = true := by
  decide +kernel

private theorem partL728k19h19_32 : entry false policyL728k19h19 19 19 66358 64096 4 1033602 79637 113596 = true := by
  decide +kernel

private theorem partL728k19h19_33 : entry false policyL728k19h19 19 19 64096 60412 4 1015888 79637 113596 = true := by
  decide +kernel

private theorem partL728k19h19_34 : entry false policyL728k19h19 19 19 60412 54329 4 986356 79637 113596 = true := by
  decide +kernel

private theorem partL728k19h19_35 : entry false policyL728k19h19 19 19 54329 44347 4 935544 79637 113596 = true := by
  decide +kernel

private theorem partL728k19h19_36 : entry false policyL728k19h19 19 19 44347 25479 4 845550 79637 113596 = true := by
  decide +kernel

private theorem chainL728k19h19_37 : ChainAt false policyL728k19h19 19 19 25479 79637 113596 :=
  ChainAt.close (by decide +kernel : min 113596 (Maple.exteriorCost 25479) < 79637)

private theorem chainL728k19h19_36 : ChainAt false policyL728k19h19 19 19 44347 79637 113596 :=
  ChainAt.cons partL728k19h19_36 (chainL728k19h19_37)

private theorem partL728k19h19_38 : entry false policyL728k19h19 19 19 68334 66112 5 1048833 113596 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_39 : entry false policyL728k19h19 19 19 66112 63326 4 1031692 113596 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_40 : entry false policyL728k19h19 19 19 63326 58344 4 1009788 113596 1000000 = true := by
  decide +kernel

private theorem partL728k19h19_41 : entry false policyL728k19h19 19 19 58344 48872 4 969382 113596 1000000 = true := by
  decide +kernel

private theorem chainL728k19h19_42 : ChainAt false policyL728k19h19 19 19 48872 113596 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 48872) < 113596)

private theorem chainL728k19h19_30 : ChainAt false policyL728k19h19 19 19 68334 79637 1000000 :=
  ChainAt.split (mid:=113596) (ChainAt.cons partL728k19h19_31 (ChainAt.cons partL728k19h19_32 (ChainAt.cons partL728k19h19_33 (ChainAt.cons partL728k19h19_34 (ChainAt.cons partL728k19h19_35 (chainL728k19h19_36)))))) (ChainAt.cons partL728k19h19_38 (ChainAt.cons partL728k19h19_39 (ChainAt.cons partL728k19h19_40 (ChainAt.cons partL728k19h19_41 (chainL728k19h19_42)))))

private theorem chainL728k19h19_13 : ChainAt false policyL728k19h19 19 19 73295 0 1000000 :=
  ChainAt.split (mid:=79637) (ChainAt.cons partL728k19h19_14 (ChainAt.cons partL728k19h19_15 (ChainAt.cons partL728k19h19_16 (ChainAt.cons partL728k19h19_17 (ChainAt.cons partL728k19h19_18 (ChainAt.cons partL728k19h19_19 (ChainAt.cons partL728k19h19_20 (ChainAt.cons partL728k19h19_21 (ChainAt.endAt partL728k19h19_22))))))))) (ChainAt.cons partL728k19h19_23 (ChainAt.cons partL728k19h19_24 (ChainAt.cons partL728k19h19_25 (ChainAt.cons partL728k19h19_26 (ChainAt.cons partL728k19h19_27 (ChainAt.cons partL728k19h19_28 (ChainAt.cons partL728k19h19_29 (chainL728k19h19_30))))))))

private theorem coverL728k19h19 : Covers false policyL728k19h19 19 19 :=
  ChainAt.cons partL728k19h19_0 (ChainAt.cons partL728k19h19_1 (ChainAt.cons partL728k19h19_2 (ChainAt.cons partL728k19h19_3 (ChainAt.cons partL728k19h19_4 (ChainAt.cons partL728k19h19_5 (ChainAt.cons partL728k19h19_6 (ChainAt.cons partL728k19h19_7 (ChainAt.cons partL728k19h19_8 (ChainAt.cons partL728k19h19_9 (ChainAt.cons partL728k19h19_10 (ChainAt.cons partL728k19h19_11 (ChainAt.cons partL728k19h19_12 (chainL728k19h19_13)))))))))))))

theorem rangeL728k19h19 : Section 728 739 19 19 :=
  section_of (p:=9125) (u:=101309) (P:=46706) coverL728k19h19 tollL728k19h19 gainL728k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
