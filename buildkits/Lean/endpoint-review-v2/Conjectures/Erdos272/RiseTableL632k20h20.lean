module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 632 to 660, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL632k20h20 : Mid.Policy := ⟨632, 660, 8, 5, 10814, 103873, false⟩

private theorem gainL632k20h20 : WorstPoint.Gram.checkGain true 19 48636 632 29 = true := by
  decide +kernel

private theorem tollL632k20h20 : WorstPoint.hitToll policyL632k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL632k20h20_0 : entry false policyL632k20h20 20 20 254000 167569 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_1 : entry false policyL632k20h20 20 20 167569 156787 5 1640609 0 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_2 : entry false policyL632k20h20 20 20 156787 151428 5 1587055 0 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_3 : entry false policyL632k20h20 20 20 151428 148802 5 1559753 0 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_4 : entry false policyL632k20h20 20 20 148802 147611 5 1546197 0 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_5 : entry false policyL632k20h20 20 20 147611 146713 5 1540009 0 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_6 : entry false policyL632k20h20 20 20 146713 146316 5 1535327 0 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_8 : entry false policyL632k20h20 20 20 146316 136794 5 1533253 0 178000 = true := by
  decide +kernel

private theorem partL632k20h20_9 : entry false policyL632k20h20 20 20 136794 133183 5 1482629 0 178000 = true := by
  decide +kernel

private theorem partL632k20h20_10 : entry false policyL632k20h20 20 20 133183 131714 5 1462971 0 178000 = true := by
  decide +kernel

private theorem partL632k20h20_11 : entry false policyL632k20h20 20 20 131714 131159 5 1454899 0 178000 = true := by
  decide +kernel

private theorem partL632k20h20_13 : entry false policyL632k20h20 20 20 131159 124196 5 1451837 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_14 : entry false policyL632k20h20 20 20 124196 119362 5 1412861 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_15 : entry false policyL632k20h20 20 20 119362 115744 5 1385155 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_16 : entry false policyL632k20h20 20 20 115744 113244 5 1364049 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_17 : entry false policyL632k20h20 20 20 113244 111715 5 1349271 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_18 : entry false policyL632k20h20 20 20 111715 109968 5 1340152 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_19 : entry false policyL632k20h20 20 20 109968 107560 5 1329658 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_20 : entry false policyL632k20h20 20 20 107560 104288 5 1315054 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_21 : entry false policyL632k20h20 20 20 104288 99993 5 1294948 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_22 : entry false policyL632k20h20 20 20 99993 94086 5 1268068 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_23 : entry false policyL632k20h20 20 20 94086 86309 5 1230138 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_24 : entry false policyL632k20h20 20 20 86309 75979 5 1178336 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_25 : entry false policyL632k20h20 20 20 75979 62208 5 1105772 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_26 : entry false policyL632k20h20 20 20 62208 43590 5 1000862 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_27 : entry false policyL632k20h20 20 20 43590 17874 5 838330 0 89000 = true := by
  decide +kernel

private theorem partL632k20h20_28 : entry false policyL632k20h20 20 20 17874 0 2 537976 0 89000 = true := by
  decide +kernel

private theorem chainL632k20h20_27 : ChainAt false policyL632k20h20 20 20 43590 0 89000 :=
  ChainAt.cons partL632k20h20_27 (ChainAt.endAt partL632k20h20_28)

private theorem chainL632k20h20_13 : ChainAt false policyL632k20h20 20 20 131159 0 89000 :=
  ChainAt.cons partL632k20h20_13 (ChainAt.cons partL632k20h20_14 (ChainAt.cons partL632k20h20_15 (ChainAt.cons partL632k20h20_16 (ChainAt.cons partL632k20h20_17 (ChainAt.cons partL632k20h20_18 (ChainAt.cons partL632k20h20_19 (ChainAt.cons partL632k20h20_20 (ChainAt.cons partL632k20h20_21 (ChainAt.cons partL632k20h20_22 (ChainAt.cons partL632k20h20_23 (ChainAt.cons partL632k20h20_24 (ChainAt.cons partL632k20h20_25 (ChainAt.cons partL632k20h20_26 (chainL632k20h20_27))))))))))))))

private theorem partL632k20h20_29 : entry false policyL632k20h20 20 20 131159 123350 5 1372095 89000 178000 = true := by
  decide +kernel

private theorem partL632k20h20_30 : entry false policyL632k20h20 20 20 123350 119241 5 1318429 89000 178000 = true := by
  decide +kernel

private theorem partL632k20h20_31 : entry false policyL632k20h20 20 20 119241 117113 5 1289147 89000 178000 = true := by
  decide +kernel

private theorem partL632k20h20_32 : entry false policyL632k20h20 20 20 117113 115617 5 1273673 89000 178000 = true := by
  decide +kernel

private theorem partL632k20h20_33 : entry false policyL632k20h20 20 20 115617 114827 5 1262663 89000 178000 = true := by
  decide +kernel

private theorem partL632k20h20_34 : entry false policyL632k20h20 20 20 114827 114309 5 1256803 89000 178000 = true := by
  decide +kernel

private theorem partL632k20h20_35 : entry false policyL632k20h20 20 20 114309 114031 5 1252943 89000 178000 = true := by
  decide +kernel

private theorem partL632k20h20_37 : entry false policyL632k20h20 20 20 114031 111422 5 1250865 89000 133500 = true := by
  decide +kernel

private theorem partL632k20h20_38 : entry false policyL632k20h20 20 20 111422 108843 5 1231170 89000 133500 = true := by
  decide +kernel

private theorem partL632k20h20_39 : entry false policyL632k20h20 20 20 108843 105402 5 1211334 89000 133500 = true := by
  decide +kernel

private theorem partL632k20h20_40 : entry false policyL632k20h20 20 20 105402 100852 5 1184254 89000 133500 = true := by
  decide +kernel

private theorem partL632k20h20_41 : entry false policyL632k20h20 20 20 100852 94857 5 1147284 89000 133500 = true := by
  decide +kernel

private theorem partL632k20h20_42 : entry false policyL632k20h20 20 20 94857 86787 5 1096294 89000 133500 = true := by
  decide +kernel

private theorem partL632k20h20_43 : entry false policyL632k20h20 20 20 86787 75919 5 1022792 89000 133500 = true := by
  decide +kernel

private theorem partL632k20h20_44 : entry false policyL632k20h20 20 20 75919 61056 5 912220 89000 133500 = true := by
  decide +kernel

private theorem partL632k20h20_45 : entry false policyL632k20h20 20 20 61056 39659 5 725792 89000 133500 = true := by
  decide +kernel

private theorem chainL632k20h20_46 : ChainAt false policyL632k20h20 20 20 39659 89000 133500 :=
  ChainAt.close (by decide +kernel : min 133500 (Maple.exteriorCost 39659) < 89000)

private theorem chainL632k20h20_43 : ChainAt false policyL632k20h20 20 20 86787 89000 133500 :=
  ChainAt.cons partL632k20h20_43 (ChainAt.cons partL632k20h20_44 (ChainAt.cons partL632k20h20_45 (chainL632k20h20_46)))

private theorem partL632k20h20_47 : entry false policyL632k20h20 20 20 114031 111711 5 1180029 133500 178000 = true := by
  decide +kernel

private theorem partL632k20h20_48 : entry false policyL632k20h20 20 20 111711 109461 5 1159394 133500 178000 = true := by
  decide +kernel

private theorem partL632k20h20_49 : entry false policyL632k20h20 20 20 109461 106459 5 1138916 133500 178000 = true := by
  decide +kernel

private theorem partL632k20h20_50 : entry false policyL632k20h20 20 20 106459 102335 5 1110816 133500 178000 = true := by
  decide +kernel

private theorem partL632k20h20_51 : entry false policyL632k20h20 20 20 102335 96917 5 1070606 133500 178000 = true := by
  decide +kernel

private theorem partL632k20h20_52 : entry false policyL632k20h20 20 20 96917 89527 5 1014486 133500 178000 = true := by
  decide +kernel

private theorem partL632k20h20_53 : entry false policyL632k20h20 20 20 89527 79246 5 930292 133500 178000 = true := by
  decide +kernel

private theorem partL632k20h20_54 : entry false policyL632k20h20 20 20 79246 64230 5 790994 133500 178000 = true := by
  decide +kernel

private theorem partL632k20h20_55 : entry false policyL632k20h20 20 20 64230 36158 5 446182 133500 178000 = true := by
  decide +kernel

private theorem chainL632k20h20_56 : ChainAt false policyL632k20h20 20 20 36158 133500 178000 :=
  ChainAt.close (by decide +kernel : min 178000 (Maple.exteriorCost 36158) < 133500)

private theorem chainL632k20h20_53 : ChainAt false policyL632k20h20 20 20 89527 133500 178000 :=
  ChainAt.cons partL632k20h20_53 (ChainAt.cons partL632k20h20_54 (ChainAt.cons partL632k20h20_55 (chainL632k20h20_56)))

private theorem chainL632k20h20_36 : ChainAt false policyL632k20h20 20 20 114031 89000 178000 :=
  ChainAt.split (mid:=133500) (ChainAt.cons partL632k20h20_37 (ChainAt.cons partL632k20h20_38 (ChainAt.cons partL632k20h20_39 (ChainAt.cons partL632k20h20_40 (ChainAt.cons partL632k20h20_41 (ChainAt.cons partL632k20h20_42 (chainL632k20h20_43))))))) (ChainAt.cons partL632k20h20_47 (ChainAt.cons partL632k20h20_48 (ChainAt.cons partL632k20h20_49 (ChainAt.cons partL632k20h20_50 (ChainAt.cons partL632k20h20_51 (ChainAt.cons partL632k20h20_52 (chainL632k20h20_53)))))))

private theorem chainL632k20h20_29 : ChainAt false policyL632k20h20 20 20 131159 89000 178000 :=
  ChainAt.cons partL632k20h20_29 (ChainAt.cons partL632k20h20_30 (ChainAt.cons partL632k20h20_31 (ChainAt.cons partL632k20h20_32 (ChainAt.cons partL632k20h20_33 (ChainAt.cons partL632k20h20_34 (ChainAt.cons partL632k20h20_35 (chainL632k20h20_36)))))))

private theorem chainL632k20h20_12 : ChainAt false policyL632k20h20 20 20 131159 0 178000 :=
  ChainAt.split (mid:=89000) (chainL632k20h20_13) (chainL632k20h20_29)

private theorem partL632k20h20_57 : entry false policyL632k20h20 20 20 146316 137110 5 1380863 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_58 : entry false policyL632k20h20 20 20 137110 130573 5 1306037 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_59 : entry false policyL632k20h20 20 20 130573 125919 5 1249091 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_60 : entry false policyL632k20h20 20 20 125919 122417 5 1206221 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_61 : entry false policyL632k20h20 20 20 122417 119636 5 1172471 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_62 : entry false policyL632k20h20 20 20 119636 117608 5 1144639 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_63 : entry false policyL632k20h20 20 20 117608 115716 5 1123705 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_64 : entry false policyL632k20h20 20 20 115716 114273 5 1103643 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_65 : entry false policyL632k20h20 20 20 114273 113095 5 1087971 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_66 : entry false policyL632k20h20 20 20 113095 112184 5 1074923 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_67 : entry false policyL632k20h20 20 20 112184 111438 5 1064667 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_68 : entry false policyL632k20h20 20 20 111438 110828 5 1056155 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_69 : entry false policyL632k20h20 20 20 110828 110321 5 1049117 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_70 : entry false policyL632k20h20 20 20 110321 109940 5 1043213 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_71 : entry false policyL632k20h20 20 20 109940 109632 5 1038743 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_72 : entry false policyL632k20h20 20 20 109632 109395 5 1035107 178000 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_74 : entry false policyL632k20h20 20 20 109395 105078 5 1032296 178000 214027 = true := by
  decide +kernel

private theorem partL632k20h20_75 : entry false policyL632k20h20 20 20 105078 98943 5 978866 178000 214027 = true := by
  decide +kernel

private theorem partL632k20h20_76 : entry false policyL632k20h20 20 20 98943 90044 5 893826 178000 214027 = true := by
  decide +kernel

private theorem partL632k20h20_77 : entry false policyL632k20h20 20 20 90044 75336 5 737936 178000 214027 = true := by
  decide +kernel

private theorem chainL632k20h20_78 : ChainAt false policyL632k20h20 20 20 75336 178000 214027 :=
  ChainAt.close (by decide +kernel : min 214027 (Maple.exteriorCost 75336) < 178000)

private theorem chainL632k20h20_76 : ChainAt false policyL632k20h20 20 20 98943 178000 214027 :=
  ChainAt.cons partL632k20h20_76 (ChainAt.cons partL632k20h20_77 (chainL632k20h20_78))

private theorem partL632k20h20_79 : entry false policyL632k20h20 20 20 109395 104371 5 901717 214027 1000000 = true := by
  decide +kernel

private theorem partL632k20h20_80 : entry false policyL632k20h20 20 20 104371 93860 5 806688 214027 1000000 = true := by
  decide +kernel

private theorem chainL632k20h20_81 : ChainAt false policyL632k20h20 20 20 93860 214027 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 93860) < 214027)

private theorem chainL632k20h20_73 : ChainAt false policyL632k20h20 20 20 109395 178000 1000000 :=
  ChainAt.split (mid:=214027) (ChainAt.cons partL632k20h20_74 (ChainAt.cons partL632k20h20_75 (chainL632k20h20_76))) (ChainAt.cons partL632k20h20_79 (ChainAt.cons partL632k20h20_80 (chainL632k20h20_81)))

private theorem chainL632k20h20_62 : ChainAt false policyL632k20h20 20 20 119636 178000 1000000 :=
  ChainAt.cons partL632k20h20_62 (ChainAt.cons partL632k20h20_63 (ChainAt.cons partL632k20h20_64 (ChainAt.cons partL632k20h20_65 (ChainAt.cons partL632k20h20_66 (ChainAt.cons partL632k20h20_67 (ChainAt.cons partL632k20h20_68 (ChainAt.cons partL632k20h20_69 (ChainAt.cons partL632k20h20_70 (ChainAt.cons partL632k20h20_71 (ChainAt.cons partL632k20h20_72 (chainL632k20h20_73)))))))))))

private theorem chainL632k20h20_7 : ChainAt false policyL632k20h20 20 20 146316 0 1000000 :=
  ChainAt.split (mid:=178000) (ChainAt.cons partL632k20h20_8 (ChainAt.cons partL632k20h20_9 (ChainAt.cons partL632k20h20_10 (ChainAt.cons partL632k20h20_11 (chainL632k20h20_12))))) (ChainAt.cons partL632k20h20_57 (ChainAt.cons partL632k20h20_58 (ChainAt.cons partL632k20h20_59 (ChainAt.cons partL632k20h20_60 (ChainAt.cons partL632k20h20_61 (chainL632k20h20_62))))))

private theorem coverL632k20h20 : Covers false policyL632k20h20 20 20 :=
  ChainAt.cons partL632k20h20_0 (ChainAt.cons partL632k20h20_1 (ChainAt.cons partL632k20h20_2 (ChainAt.cons partL632k20h20_3 (ChainAt.cons partL632k20h20_4 (ChainAt.cons partL632k20h20_5 (ChainAt.cons partL632k20h20_6 (chainL632k20h20_7)))))))

theorem rangeL632k20h20 : Section 632 660 20 20 :=
  section_of (p:=10814) (u:=103873) (P:=48636) coverL632k20h20 tollL632k20h20 gainL632k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
