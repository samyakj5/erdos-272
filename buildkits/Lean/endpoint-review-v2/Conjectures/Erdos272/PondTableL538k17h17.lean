module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 538 to 574, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL538k17h17 : Mid.Policy := ⟨538, 574, 37, 17, 11356, 102319, false⟩

private theorem gainL538k17h17 : WorstPoint.Gram.checkGain true 16 38920 538 37 = true := by
  decide +kernel

private theorem tollL538k17h17 : WorstPoint.crestToll policyL538k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL538k17h17_1 : entry false policyL538k17h17 17 17 254000 233274 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL538k17h17_2 : entry false policyL538k17h17 17 17 233274 224155 4 1936939 0 500000 = true := by
  decide +kernel

private theorem partL538k17h17_3 : entry false policyL538k17h17 17 17 224155 220101 4 1898803 0 500000 = true := by
  decide +kernel

private theorem partL538k17h17_4 : entry false policyL538k17h17 17 17 220101 218358 4 1881599 0 500000 = true := by
  decide +kernel

private theorem partL538k17h17_6 : entry false policyL538k17h17 17 17 218358 202863 4 1874153 0 250000 = true := by
  decide +kernel

private theorem partL538k17h17_7 : entry false policyL538k17h17 17 17 202863 194037 4 1806615 0 250000 = true := by
  decide +kernel

private theorem partL538k17h17_8 : entry false policyL538k17h17 17 17 194037 190048 4 1766987 0 250000 = true := by
  decide +kernel

private theorem partL538k17h17_9 : entry false policyL538k17h17 17 17 190048 187886 4 1748781 0 250000 = true := by
  decide +kernel

private theorem partL538k17h17_11 : entry false policyL538k17h17 17 17 187886 174632 4 1738835 0 125000 = true := by
  decide +kernel

private theorem partL538k17h17_12 : entry false policyL538k17h17 17 17 174632 163414 4 1676561 0 125000 = true := by
  decide +kernel

private theorem partL538k17h17_13 : entry false policyL538k17h17 17 17 163414 155085 4 1621981 0 125000 = true := by
  decide +kernel

private theorem partL538k17h17_14 : entry false policyL538k17h17 17 17 155085 148409 4 1580235 0 125000 = true := by
  decide +kernel

private theorem partL538k17h17_15 : entry false policyL538k17h17 17 17 148409 143368 4 1545957 0 125000 = true := by
  decide +kernel

private theorem partL538k17h17_16 : entry false policyL538k17h17 17 17 143368 139623 4 1519561 0 125000 = true := by
  decide +kernel

private theorem partL538k17h17_17 : entry false policyL538k17h17 17 17 139623 137399 4 1499649 0 125000 = true := by
  decide +kernel

private theorem partL538k17h17_18 : entry false policyL538k17h17 17 17 137399 135275 4 1487697 0 125000 = true := by
  decide +kernel

private theorem partL538k17h17_20 : entry false policyL538k17h17 17 17 135275 124944 4 1476191 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_21 : entry false policyL538k17h17 17 17 124944 116923 4 1418899 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_22 : entry false policyL538k17h17 17 17 116923 107510 5 1372763 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_23 : entry false policyL538k17h17 17 17 107510 99058 5 1316551 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_24 : entry false policyL538k17h17 17 17 99058 92060 5 1263941 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_25 : entry false policyL538k17h17 17 17 92060 86418 5 1218657 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_26 : entry false policyL538k17h17 17 17 86418 82367 5 1180879 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_27 : entry false policyL538k17h17 17 17 82367 79750 5 1152989 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_28 : entry false policyL538k17h17 17 17 79750 77766 5 1134603 0 62500 = true := by
  decide +kernel

private theorem partL538k17h17_30 : entry false policyL538k17h17 17 17 77766 71593 5 684117804580 0 31250 = true := by
  decide +kernel

private theorem partL538k17h17_31 : entry false policyL538k17h17 17 17 71593 62678 5 709185784460 0 31250 = true := by
  decide +kernel

private theorem partL538k17h17_32 : entry false policyL538k17h17 17 17 62678 50179 5 745965752388 0 31250 = true := by
  decide +kernel

private theorem partL538k17h17_33 : entry false policyL538k17h17 17 17 50179 32900 5 798749699776 0 31250 = true := by
  decide +kernel

private theorem partL538k17h17_34 : entry false policyL538k17h17 17 17 32900 8387 5 730536 0 31250 = true := by
  decide +kernel

private theorem partL538k17h17_35 : entry false policyL538k17h17 17 17 8387 0 2 371324 0 31250 = true := by
  decide +kernel

private theorem partL538k17h17_36 : entry false policyL538k17h17 17 17 77766 72276 5 1066583 31250 62500 = true := by
  decide +kernel

private theorem partL538k17h17_37 : entry false policyL538k17h17 17 17 72276 66166 5 588495610104 31250 62500 = true := by
  decide +kernel

private theorem partL538k17h17_38 : entry false policyL538k17h17 17 17 66166 57869 5 613151582074 31250 62500 = true := by
  decide +kernel

private theorem partL538k17h17_39 : entry false policyL538k17h17 17 17 57869 46544 5 647135539142 31250 62500 = true := by
  decide +kernel

private theorem partL538k17h17_40 : entry false policyL538k17h17 17 17 46544 31276 5 694507468130 31250 62500 = true := by
  decide +kernel

private theorem partL538k17h17_41 : entry false policyL538k17h17 17 17 31276 7200 5 571804 31250 62500 = true := by
  decide +kernel

private theorem chainL538k17h17_42 : ChainAt false policyL538k17h17 17 17 7200 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 7200) < 31250)

private theorem chainL538k17h17_29 : ChainAt false policyL538k17h17 17 17 77766 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL538k17h17_30 (ChainAt.cons partL538k17h17_31 (ChainAt.cons partL538k17h17_32 (ChainAt.cons partL538k17h17_33 (ChainAt.cons partL538k17h17_34 (ChainAt.endAt partL538k17h17_35)))))) (ChainAt.cons partL538k17h17_36 (ChainAt.cons partL538k17h17_37 (ChainAt.cons partL538k17h17_38 (ChainAt.cons partL538k17h17_39 (ChainAt.cons partL538k17h17_40 (ChainAt.cons partL538k17h17_41 (chainL538k17h17_42)))))))

private theorem chainL538k17h17_27 : ChainAt false policyL538k17h17 17 17 82367 0 62500 :=
  ChainAt.cons partL538k17h17_27 (ChainAt.cons partL538k17h17_28 (chainL538k17h17_29))

private theorem partL538k17h17_43 : entry false policyL538k17h17 17 17 135275 118805 4 1426159 62500 125000 = true := by
  decide +kernel

private theorem partL538k17h17_44 : entry false policyL538k17h17 17 17 118805 106489 5 1320173 62500 125000 = true := by
  decide +kernel

private theorem partL538k17h17_45 : entry false policyL538k17h17 17 17 106489 95893 5 1234289 62500 125000 = true := by
  decide +kernel

private theorem partL538k17h17_46 : entry false policyL538k17h17 17 17 95893 87098 5 1154655 62500 125000 = true := by
  decide +kernel

private theorem partL538k17h17_47 : entry false policyL538k17h17 17 17 87098 80364 5 1083519 62500 125000 = true := by
  decide +kernel

private theorem partL538k17h17_48 : entry false policyL538k17h17 17 17 80364 75764 5 1025239 62500 125000 = true := by
  decide +kernel

private theorem partL538k17h17_49 : entry false policyL538k17h17 17 17 75764 72492 5 983143 62500 125000 = true := by
  decide +kernel

private theorem partL538k17h17_50 : entry false policyL538k17h17 17 17 72492 70387 5 951889 62500 125000 = true := by
  decide +kernel

private theorem partL538k17h17_52 : entry false policyL538k17h17 17 17 70387 65672 5 931137 62500 93750 = true := by
  decide +kernel

private theorem partL538k17h17_53 : entry false policyL538k17h17 17 17 65672 59415 5 498477381058 62500 93750 = true := by
  decide +kernel

private theorem partL538k17h17_54 : entry false policyL538k17h17 17 17 59415 51163 5 523645336480 62500 93750 = true := by
  decide +kernel

private theorem partL538k17h17_55 : entry false policyL538k17h17 17 17 51163 39343 5 708130 62500 93750 = true := by
  decide +kernel

private theorem partL538k17h17_56 : entry false policyL538k17h17 17 17 39343 18319 5 510938 62500 93750 = true := by
  decide +kernel

private theorem chainL538k17h17_57 : ChainAt false policyL538k17h17 17 17 18319 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 18319) < 62500)

private theorem partL538k17h17_58 : entry false policyL538k17h17 17 17 70387 64559 5 833867 93750 125000 = true := by
  decide +kernel

private theorem partL538k17h17_59 : entry false policyL538k17h17 17 17 64559 60566 5 387793144296 93750 125000 = true := by
  decide +kernel

private theorem partL538k17h17_60 : entry false policyL538k17h17 17 17 60566 54263 5 696696 93750 125000 = true := by
  decide +kernel

private theorem partL538k17h17_61 : entry false policyL538k17h17 17 17 54263 42687 5 584118 93750 125000 = true := by
  decide +kernel

private theorem chainL538k17h17_62 : ChainAt false policyL538k17h17 17 17 42687 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 42687) < 93750)

private theorem chainL538k17h17_51 : ChainAt false policyL538k17h17 17 17 70387 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL538k17h17_52 (ChainAt.cons partL538k17h17_53 (ChainAt.cons partL538k17h17_54 (ChainAt.cons partL538k17h17_55 (ChainAt.cons partL538k17h17_56 (chainL538k17h17_57)))))) (ChainAt.cons partL538k17h17_58 (ChainAt.cons partL538k17h17_59 (ChainAt.cons partL538k17h17_60 (ChainAt.cons partL538k17h17_61 (chainL538k17h17_62)))))

private theorem chainL538k17h17_50 : ChainAt false policyL538k17h17 17 17 72492 62500 125000 :=
  ChainAt.cons partL538k17h17_50 (chainL538k17h17_51)

private theorem chainL538k17h17_19 : ChainAt false policyL538k17h17 17 17 135275 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL538k17h17_20 (ChainAt.cons partL538k17h17_21 (ChainAt.cons partL538k17h17_22 (ChainAt.cons partL538k17h17_23 (ChainAt.cons partL538k17h17_24 (ChainAt.cons partL538k17h17_25 (ChainAt.cons partL538k17h17_26 (chainL538k17h17_27)))))))) (ChainAt.cons partL538k17h17_43 (ChainAt.cons partL538k17h17_44 (ChainAt.cons partL538k17h17_45 (ChainAt.cons partL538k17h17_46 (ChainAt.cons partL538k17h17_47 (ChainAt.cons partL538k17h17_48 (ChainAt.cons partL538k17h17_49 (chainL538k17h17_50))))))))

private theorem chainL538k17h17_13 : ChainAt false policyL538k17h17 17 17 163414 0 125000 :=
  ChainAt.cons partL538k17h17_13 (ChainAt.cons partL538k17h17_14 (ChainAt.cons partL538k17h17_15 (ChainAt.cons partL538k17h17_16 (ChainAt.cons partL538k17h17_17 (ChainAt.cons partL538k17h17_18 (chainL538k17h17_19))))))

private theorem partL538k17h17_63 : entry false policyL538k17h17 17 17 187886 170021 4 1693291 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_64 : entry false policyL538k17h17 17 17 170021 155107 4 1590231 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_65 : entry false policyL538k17h17 17 17 155107 144018 4 1497665 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_66 : entry false policyL538k17h17 17 17 144018 129603 4 1424099 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_67 : entry false policyL538k17h17 17 17 129603 118385 4 1320905 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_68 : entry false policyL538k17h17 17 17 118385 110785 5 1233091 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_69 : entry false policyL538k17h17 17 17 110785 103467 5 1168819 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_70 : entry false policyL538k17h17 17 17 103467 95619 5 1102335 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_71 : entry false policyL538k17h17 17 17 95619 87436 5 1024679 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_72 : entry false policyL538k17h17 17 17 87436 79032 5 934323 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_73 : entry false policyL538k17h17 17 17 79032 71108 5 826851 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_74 : entry false policyL538k17h17 17 17 71108 62735 5 702471 125000 250000 = true := by
  decide +kernel

private theorem partL538k17h17_75 : entry false policyL538k17h17 17 17 62735 51992 5 281300793712 125000 250000 = true := by
  decide +kernel

private theorem chainL538k17h17_76 : ChainAt false policyL538k17h17 17 17 51992 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 51992) < 125000)

private theorem chainL538k17h17_65 : ChainAt false policyL538k17h17 17 17 155107 125000 250000 :=
  ChainAt.cons partL538k17h17_65 (ChainAt.cons partL538k17h17_66 (ChainAt.cons partL538k17h17_67 (ChainAt.cons partL538k17h17_68 (ChainAt.cons partL538k17h17_69 (ChainAt.cons partL538k17h17_70 (ChainAt.cons partL538k17h17_71 (ChainAt.cons partL538k17h17_72 (ChainAt.cons partL538k17h17_73 (ChainAt.cons partL538k17h17_74 (ChainAt.cons partL538k17h17_75 (chainL538k17h17_76)))))))))))

private theorem chainL538k17h17_10 : ChainAt false policyL538k17h17 17 17 187886 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL538k17h17_11 (ChainAt.cons partL538k17h17_12 (chainL538k17h17_13))) (ChainAt.cons partL538k17h17_63 (ChainAt.cons partL538k17h17_64 (chainL538k17h17_65)))

private theorem partL538k17h17_77 : entry false policyL538k17h17 17 17 218358 194277 4 1825505 250000 500000 = true := by
  decide +kernel

private theorem partL538k17h17_78 : entry false policyL538k17h17 17 17 194277 179972 4 1670519 250000 500000 = true := by
  decide +kernel

private theorem partL538k17h17_79 : entry false policyL538k17h17 17 17 179972 165050 4 1567805 250000 500000 = true := by
  decide +kernel

private theorem partL538k17h17_80 : entry false policyL538k17h17 17 17 165050 142552 4 1448825 250000 500000 = true := by
  decide +kernel

private theorem partL538k17h17_81 : entry false policyL538k17h17 17 17 142552 120394 4 1233585 250000 500000 = true := by
  decide +kernel

private theorem partL538k17h17_82 : entry false policyL538k17h17 17 17 120394 92915 5 924887 250000 500000 = true := by
  decide +kernel

private theorem chainL538k17h17_83 : ChainAt false policyL538k17h17 17 17 92915 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 92915) < 250000)

private theorem chainL538k17h17_5 : ChainAt false policyL538k17h17 17 17 218358 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL538k17h17_6 (ChainAt.cons partL538k17h17_7 (ChainAt.cons partL538k17h17_8 (ChainAt.cons partL538k17h17_9 (chainL538k17h17_10))))) (ChainAt.cons partL538k17h17_77 (ChainAt.cons partL538k17h17_78 (ChainAt.cons partL538k17h17_79 (ChainAt.cons partL538k17h17_80 (ChainAt.cons partL538k17h17_81 (ChainAt.cons partL538k17h17_82 (chainL538k17h17_83)))))))

private theorem partL538k17h17_84 : entry false policyL538k17h17 17 17 254000 211861 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL538k17h17_85 : entry false policyL538k17h17 17 17 211861 164151 4 1629323 500000 1000000 = true := by
  decide +kernel

private theorem chainL538k17h17_86 : ChainAt false policyL538k17h17 17 17 164151 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 164151) < 500000)

private theorem chainL538k17h17_0 : ChainAt false policyL538k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL538k17h17_1 (ChainAt.cons partL538k17h17_2 (ChainAt.cons partL538k17h17_3 (ChainAt.cons partL538k17h17_4 (chainL538k17h17_5))))) (ChainAt.cons partL538k17h17_84 (ChainAt.cons partL538k17h17_85 (chainL538k17h17_86)))

private theorem coverL538k17h17 : Covers false policyL538k17h17 17 17 :=
  chainL538k17h17_0

theorem rangeL538k17h17 : Section 538 574 17 17 :=
  section_of (N:=538) (M:=574) (k:=17) (H:=17) (p:=11356) (u:=102319) (P:=38920) coverL538k17h17 tollL538k17h17 gainL538k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
