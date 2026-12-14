module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 519 to 537, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL519k17h17 : Mid.Policy := ⟨519, 537, 37, 17, 11449, 103575, false⟩

private theorem gainL519k17h17 : WorstPoint.Gram.checkGain true 16 39203 519 19 = true := by
  decide +kernel

private theorem tollL519k17h17 : WorstPoint.crestToll policyL519k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL519k17h17_1 : entry false policyL519k17h17 17 17 254000 232276 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL519k17h17_2 : entry false policyL519k17h17 17 17 232276 222743 4 1932803 0 500000 = true := by
  decide +kernel

private theorem partL519k17h17_3 : entry false policyL519k17h17 17 17 222743 218508 4 1892829 0 500000 = true := by
  decide +kernel

private theorem partL519k17h17_4 : entry false policyL519k17h17 17 17 218508 215782 4 1874795 0 500000 = true := by
  decide +kernel

private theorem partL519k17h17_6 : entry false policyL519k17h17 17 17 215782 201536 4 1863095 0 250000 = true := by
  decide +kernel

private theorem partL519k17h17_7 : entry false policyL519k17h17 17 17 201536 193127 4 1800713 0 250000 = true := by
  decide +kernel

private theorem partL519k17h17_8 : entry false policyL519k17h17 17 17 193127 188637 4 1762851 0 250000 = true := by
  decide +kernel

private theorem partL519k17h17_9 : entry false policyL519k17h17 17 17 188637 186297 4 1742297 0 250000 = true := by
  decide +kernel

private theorem partL519k17h17_11 : entry false policyL519k17h17 17 17 186297 173511 4 1731487 0 125000 = true := by
  decide +kernel

private theorem partL519k17h17_12 : entry false policyL519k17h17 17 17 173511 162438 4 1671189 0 125000 = true := by
  decide +kernel

private theorem partL519k17h17_13 : entry false policyL519k17h17 17 17 162438 154571 4 1617145 0 125000 = true := by
  decide +kernel

private theorem partL519k17h17_14 : entry false policyL519k17h17 17 17 154571 148612 4 1577623 0 125000 = true := by
  decide +kernel

private theorem partL519k17h17_15 : entry false policyL519k17h17 17 17 148612 144348 4 1547011 0 125000 = true := by
  decide +kernel

private theorem partL519k17h17_16 : entry false policyL519k17h17 17 17 144348 141203 4 1524729 0 125000 = true := by
  decide +kernel

private theorem partL519k17h17_17 : entry false policyL519k17h17 17 17 141203 139299 4 1508081 0 125000 = true := by
  decide +kernel

private theorem partL519k17h17_18 : entry false policyL519k17h17 17 17 139299 137531 4 1497913 0 125000 = true := by
  decide +kernel

private theorem partL519k17h17_20 : entry false policyL519k17h17 17 17 137531 127858 4 1488409 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_21 : entry false policyL519k17h17 17 17 127858 121078 5 1435291 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_22 : entry false policyL519k17h17 17 17 121078 112867 5 1396853 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_23 : entry false policyL519k17h17 17 17 112867 104812 5 1348829 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_24 : entry false policyL519k17h17 17 17 104812 97930 5 1299989 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_25 : entry false policyL519k17h17 17 17 97930 92377 5 1256753 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_26 : entry false policyL519k17h17 17 17 92377 88505 5 1220745 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_27 : entry false policyL519k17h17 17 17 88505 85682 5 1194993 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_28 : entry false policyL519k17h17 17 17 85682 83346 5 650581826440 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_29 : entry false policyL519k17h17 17 17 83346 80015 5 659871819660 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_30 : entry false policyL519k17h17 17 17 80015 75419 5 673195809672 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_31 : entry false policyL519k17h17 17 17 75419 69335 5 691725795226 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_32 : entry false policyL519k17h17 17 17 69335 61496 5 716525774786 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_33 : entry false policyL519k17h17 17 17 61496 51251 5 748953745888 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_34 : entry false policyL519k17h17 17 17 51251 36801 5 910548 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_35 : entry false policyL519k17h17 17 17 36801 14487 5 772344 0 62500 = true := by
  decide +kernel

private theorem partL519k17h17_36 : entry false policyL519k17h17 17 17 14487 0 2 486448 0 62500 = true := by
  decide +kernel

private theorem chainL519k17h17_27 : ChainAt false policyL519k17h17 17 17 88505 0 62500 :=
  ChainAt.cons partL519k17h17_27 (ChainAt.cons partL519k17h17_28 (ChainAt.cons partL519k17h17_29 (ChainAt.cons partL519k17h17_30 (ChainAt.cons partL519k17h17_31 (ChainAt.cons partL519k17h17_32 (ChainAt.cons partL519k17h17_33 (ChainAt.cons partL519k17h17_34 (ChainAt.cons partL519k17h17_35 (ChainAt.endAt partL519k17h17_36)))))))))

private theorem partL519k17h17_37 : entry false policyL519k17h17 17 17 137531 122416 4 1440011 62500 125000 = true := by
  decide +kernel

private theorem partL519k17h17_38 : entry false policyL519k17h17 17 17 122416 109738 5 1344201 62500 125000 = true := by
  decide +kernel

private theorem partL519k17h17_39 : entry false policyL519k17h17 17 17 109738 99514 5 1257581 62500 125000 = true := by
  decide +kernel

private theorem partL519k17h17_40 : entry false policyL519k17h17 17 17 99514 91296 5 1182547 62500 125000 = true := by
  decide +kernel

private theorem partL519k17h17_41 : entry false policyL519k17h17 17 17 91296 85175 5 1118111 62500 125000 = true := by
  decide +kernel

private theorem partL519k17h17_42 : entry false policyL519k17h17 17 17 85175 80958 5 1067245 62500 125000 = true := by
  decide +kernel

private theorem partL519k17h17_43 : entry false policyL519k17h17 17 17 80958 77939 5 1030531 62500 125000 = true := by
  decide +kernel

private theorem partL519k17h17_44 : entry false policyL519k17h17 17 17 77939 76145 5 1003299 62500 125000 = true := by
  decide +kernel

private theorem partL519k17h17_46 : entry false policyL519k17h17 17 17 76145 67139 5 455227441932 62500 93750 = true := by
  decide +kernel

private theorem partL519k17h17_47 : entry false policyL519k17h17 17 17 67139 55379 5 490771388788 62500 93750 = true := by
  decide +kernel

private theorem partL519k17h17_48 : entry false policyL519k17h17 17 17 55379 40133 5 538153301942 62500 93750 = true := by
  decide +kernel

private theorem partL519k17h17_49 : entry false policyL519k17h17 17 17 40133 14839 5 527182 62500 93750 = true := by
  decide +kernel

private theorem chainL519k17h17_50 : ChainAt false policyL519k17h17 17 17 14839 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 14839) < 62500)

private theorem partL519k17h17_51 : entry false policyL519k17h17 17 17 76145 69084 5 340819242880 93750 125000 = true := by
  decide +kernel

private theorem partL519k17h17_52 : entry false policyL519k17h17 17 17 69084 59912 5 368213185614 93750 125000 = true := by
  decide +kernel

private theorem partL519k17h17_53 : entry false policyL519k17h17 17 17 59912 46896 5 686210 93750 125000 = true := by
  decide +kernel

private theorem partL519k17h17_54 : entry false policyL519k17h17 17 17 46896 20207 5 456778837672 93750 125000 = true := by
  decide +kernel

private theorem chainL519k17h17_55 : ChainAt false policyL519k17h17 17 17 20207 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 20207) < 93750)

private theorem chainL519k17h17_45 : ChainAt false policyL519k17h17 17 17 76145 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL519k17h17_46 (ChainAt.cons partL519k17h17_47 (ChainAt.cons partL519k17h17_48 (ChainAt.cons partL519k17h17_49 (chainL519k17h17_50))))) (ChainAt.cons partL519k17h17_51 (ChainAt.cons partL519k17h17_52 (ChainAt.cons partL519k17h17_53 (ChainAt.cons partL519k17h17_54 (chainL519k17h17_55)))))

private theorem chainL519k17h17_44 : ChainAt false policyL519k17h17 17 17 77939 62500 125000 :=
  ChainAt.cons partL519k17h17_44 (chainL519k17h17_45)

private theorem chainL519k17h17_19 : ChainAt false policyL519k17h17 17 17 137531 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL519k17h17_20 (ChainAt.cons partL519k17h17_21 (ChainAt.cons partL519k17h17_22 (ChainAt.cons partL519k17h17_23 (ChainAt.cons partL519k17h17_24 (ChainAt.cons partL519k17h17_25 (ChainAt.cons partL519k17h17_26 (chainL519k17h17_27)))))))) (ChainAt.cons partL519k17h17_37 (ChainAt.cons partL519k17h17_38 (ChainAt.cons partL519k17h17_39 (ChainAt.cons partL519k17h17_40 (ChainAt.cons partL519k17h17_41 (ChainAt.cons partL519k17h17_42 (ChainAt.cons partL519k17h17_43 (chainL519k17h17_44))))))))

private theorem chainL519k17h17_13 : ChainAt false policyL519k17h17 17 17 162438 0 125000 :=
  ChainAt.cons partL519k17h17_13 (ChainAt.cons partL519k17h17_14 (ChainAt.cons partL519k17h17_15 (ChainAt.cons partL519k17h17_16 (ChainAt.cons partL519k17h17_17 (ChainAt.cons partL519k17h17_18 (chainL519k17h17_19))))))

private theorem partL519k17h17_56 : entry false policyL519k17h17 17 17 186297 168547 4 1684425 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_57 : entry false policyL519k17h17 17 17 168547 153732 4 1581369 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_58 : entry false policyL519k17h17 17 17 153732 141103 4 1488781 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_59 : entry false policyL519k17h17 17 17 141103 128180 4 1403979 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_60 : entry false policyL519k17h17 17 17 128180 119285 4 1310171 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_61 : entry false policyL519k17h17 17 17 119285 111971 5 1240425 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_62 : entry false policyL519k17h17 17 17 111971 105020 5 1179143 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_63 : entry false policyL519k17h17 17 17 105020 98742 5 1116873 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_64 : entry false policyL519k17h17 17 17 98742 92262 5 1056483 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_65 : entry false policyL519k17h17 17 17 92262 85646 5 988959 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_66 : entry false policyL519k17h17 17 17 85646 79434 5 912905 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_67 : entry false policyL519k17h17 17 17 79434 73277 5 832449 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_68 : entry false policyL519k17h17 17 17 73277 67432 5 739699 125000 250000 = true := by
  decide +kernel

private theorem partL519k17h17_69 : entry false policyL519k17h17 17 17 67432 56229 5 261272892320 125000 250000 = true := by
  decide +kernel

private theorem chainL519k17h17_70 : ChainAt false policyL519k17h17 17 17 56229 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 56229) < 125000)

private theorem chainL519k17h17_58 : ChainAt false policyL519k17h17 17 17 153732 125000 250000 :=
  ChainAt.cons partL519k17h17_58 (ChainAt.cons partL519k17h17_59 (ChainAt.cons partL519k17h17_60 (ChainAt.cons partL519k17h17_61 (ChainAt.cons partL519k17h17_62 (ChainAt.cons partL519k17h17_63 (ChainAt.cons partL519k17h17_64 (ChainAt.cons partL519k17h17_65 (ChainAt.cons partL519k17h17_66 (ChainAt.cons partL519k17h17_67 (ChainAt.cons partL519k17h17_68 (ChainAt.cons partL519k17h17_69 (chainL519k17h17_70))))))))))))

private theorem chainL519k17h17_10 : ChainAt false policyL519k17h17 17 17 186297 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL519k17h17_11 (ChainAt.cons partL519k17h17_12 (chainL519k17h17_13))) (ChainAt.cons partL519k17h17_56 (ChainAt.cons partL519k17h17_57 (chainL519k17h17_58)))

private theorem partL519k17h17_71 : entry false policyL519k17h17 17 17 215782 188559 4 1809805 250000 500000 = true := by
  decide +kernel

private theorem partL519k17h17_72 : entry false policyL519k17h17 17 17 188559 176404 4 1630589 250000 500000 = true := by
  decide +kernel

private theorem partL519k17h17_73 : entry false policyL519k17h17 17 17 176404 157467 4 1540601 250000 500000 = true := by
  decide +kernel

private theorem partL519k17h17_74 : entry false policyL519k17h17 17 17 157467 135943 4 1382197 250000 500000 = true := by
  decide +kernel

private theorem partL519k17h17_75 : entry false policyL519k17h17 17 17 135943 113697 5 1156989 250000 500000 = true := by
  decide +kernel

private theorem partL519k17h17_76 : entry false policyL519k17h17 17 17 113697 84469 5 767969 250000 500000 = true := by
  decide +kernel

private theorem chainL519k17h17_77 : ChainAt false policyL519k17h17 17 17 84469 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 84469) < 250000)

private theorem chainL519k17h17_5 : ChainAt false policyL519k17h17 17 17 215782 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL519k17h17_6 (ChainAt.cons partL519k17h17_7 (ChainAt.cons partL519k17h17_8 (ChainAt.cons partL519k17h17_9 (chainL519k17h17_10))))) (ChainAt.cons partL519k17h17_71 (ChainAt.cons partL519k17h17_72 (ChainAt.cons partL519k17h17_73 (ChainAt.cons partL519k17h17_74 (ChainAt.cons partL519k17h17_75 (ChainAt.cons partL519k17h17_76 (chainL519k17h17_77)))))))

private theorem partL519k17h17_78 : entry false policyL519k17h17 17 17 254000 211067 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL519k17h17_79 : entry false policyL519k17h17 17 17 211067 163266 4 1619063 500000 1000000 = true := by
  decide +kernel

private theorem chainL519k17h17_80 : ChainAt false policyL519k17h17 17 17 163266 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 163266) < 500000)

private theorem chainL519k17h17_0 : ChainAt false policyL519k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL519k17h17_1 (ChainAt.cons partL519k17h17_2 (ChainAt.cons partL519k17h17_3 (ChainAt.cons partL519k17h17_4 (chainL519k17h17_5))))) (ChainAt.cons partL519k17h17_78 (ChainAt.cons partL519k17h17_79 (chainL519k17h17_80)))

private theorem coverL519k17h17 : Covers false policyL519k17h17 17 17 :=
  chainL519k17h17_0

theorem rangeL519k17h17 : Section 519 537 17 17 :=
  section_of (N:=519) (M:=537) (k:=17) (H:=17) (p:=11449) (u:=103575) (P:=39203) coverL519k17h17 tollL519k17h17 gainL519k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
