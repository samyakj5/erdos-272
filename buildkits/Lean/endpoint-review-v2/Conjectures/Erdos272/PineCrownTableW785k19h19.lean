module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 785 to 799, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW785k19h19 : Mid.Policy := ⟨785, 799, 8, 5, 8483, 97500, false⟩

private theorem gainW785k19h19 : WorstPoint.Gram.checkGain false 19 41955 785 15 = true := by
  decide +kernel

private theorem tollW785k19h19 : WorstPoint.hitToll policyW785k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW785k19h19_0 : entry false policyW785k19h19 19 19 254000 133094 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_1 : entry false policyW785k19h19 19 19 133094 111449 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_2 : entry false policyW785k19h19 19 19 111449 93923 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_3 : entry false policyW785k19h19 19 19 93923 83272 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_4 : entry false policyW785k19h19 19 19 83272 77071 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_5 : entry false policyW785k19h19 19 19 77071 70658 5 1158275 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_6 : entry false policyW785k19h19 19 19 70658 66148 5 1077797 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_7 : entry false policyW785k19h19 19 19 66148 62851 5 1034007 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_8 : entry false policyW785k19h19 19 19 62851 60621 5 1005707 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_9 : entry false policyW785k19h19 19 19 60621 58993 5 987655 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_10 : entry false policyW785k19h19 19 19 58993 57943 5 974341 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_11 : entry false policyW785k19h19 19 19 57943 57160 5 965657 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_12 : entry false policyW785k19h19 19 19 57160 56661 5 959129 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_13 : entry false policyW785k19h19 19 19 56661 56282 5 954945 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_14 : entry false policyW785k19h19 19 19 56282 55942 5 951755 0 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_16 : entry false policyW785k19h19 19 19 55942 52616 5 948885 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_17 : entry false policyW785k19h19 19 19 52616 50592 5 920329 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_18 : entry false policyW785k19h19 19 19 50592 49253 5 902509 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_19 : entry false policyW785k19h19 19 19 49253 48215 5 890522 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_20 : entry false policyW785k19h19 19 19 48215 46413 5 881118 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_21 : entry false policyW785k19h19 19 19 46413 43190 5 864548 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_22 : entry false policyW785k19h19 19 19 43190 37555 5 834090 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_23 : entry false policyW785k19h19 19 19 37555 26966 4 777966 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_24 : entry false policyW785k19h19 19 19 26966 5746 4 659654 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_25 : entry false policyW785k19h19 19 19 5746 0 2 306010 0 59480 = true := by
  decide +kernel

private theorem partW785k19h19_26 : entry false policyW785k19h19 19 19 55942 54292 5 948885 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_27 : entry false policyW785k19h19 19 19 54292 53085 5 934827 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_28 : entry false policyW785k19h19 19 19 53085 52070 5 924409 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_29 : entry false policyW785k19h19 19 19 52070 51236 5 915557 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_30 : entry false policyW785k19h19 19 19 51236 50475 5 908217 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_31 : entry false policyW785k19h19 19 19 50475 49841 5 901467 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_32 : entry false policyW785k19h19 19 19 49841 49315 5 895805 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_33 : entry false policyW785k19h19 19 19 49315 48827 5 891081 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_34 : entry false policyW785k19h19 19 19 48827 47886 5 886674 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_35 : entry false policyW785k19h19 19 19 47886 46094 5 878116 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_36 : entry false policyW785k19h19 19 19 46094 42596 5 861582 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_37 : entry false policyW785k19h19 19 19 42596 35621 5 828352 59480 1000000 = true := by
  decide +kernel

private theorem partW785k19h19_38 : entry false policyW785k19h19 19 19 35621 20800 5 757742 59480 1000000 = true := by
  decide +kernel

private theorem chainW785k19h19_39 : ChainAt false policyW785k19h19 19 19 20800 59480 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20800) < 59480)

private theorem chainW785k19h19_37 : ChainAt false policyW785k19h19 19 19 42596 59480 1000000 :=
  ChainAt.cons partW785k19h19_37 (ChainAt.cons partW785k19h19_38 (chainW785k19h19_39))

private theorem chainW785k19h19_15 : ChainAt false policyW785k19h19 19 19 55942 0 1000000 :=
  ChainAt.split (mid:=59480) (ChainAt.cons partW785k19h19_16 (ChainAt.cons partW785k19h19_17 (ChainAt.cons partW785k19h19_18 (ChainAt.cons partW785k19h19_19 (ChainAt.cons partW785k19h19_20 (ChainAt.cons partW785k19h19_21 (ChainAt.cons partW785k19h19_22 (ChainAt.cons partW785k19h19_23 (ChainAt.cons partW785k19h19_24 (ChainAt.endAt partW785k19h19_25)))))))))) (ChainAt.cons partW785k19h19_26 (ChainAt.cons partW785k19h19_27 (ChainAt.cons partW785k19h19_28 (ChainAt.cons partW785k19h19_29 (ChainAt.cons partW785k19h19_30 (ChainAt.cons partW785k19h19_31 (ChainAt.cons partW785k19h19_32 (ChainAt.cons partW785k19h19_33 (ChainAt.cons partW785k19h19_34 (ChainAt.cons partW785k19h19_35 (ChainAt.cons partW785k19h19_36 (chainW785k19h19_37))))))))))))

private theorem chainW785k19h19_13 : ChainAt false policyW785k19h19 19 19 56661 0 1000000 :=
  ChainAt.cons partW785k19h19_13 (ChainAt.cons partW785k19h19_14 (chainW785k19h19_15))

private theorem coverW785k19h19 : Covers false policyW785k19h19 19 19 :=
  ChainAt.cons partW785k19h19_0 (ChainAt.cons partW785k19h19_1 (ChainAt.cons partW785k19h19_2 (ChainAt.cons partW785k19h19_3 (ChainAt.cons partW785k19h19_4 (ChainAt.cons partW785k19h19_5 (ChainAt.cons partW785k19h19_6 (ChainAt.cons partW785k19h19_7 (ChainAt.cons partW785k19h19_8 (ChainAt.cons partW785k19h19_9 (ChainAt.cons partW785k19h19_10 (ChainAt.cons partW785k19h19_11 (ChainAt.cons partW785k19h19_12 (chainW785k19h19_13)))))))))))))

theorem rangeW785k19h19 : Section false 785 799 19 19 :=
  section_of (p:=8483) (u:=97500) (P:=41955) coverW785k19h19 tollW785k19h19 gainW785k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
