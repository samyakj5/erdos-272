module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 450 to 462, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL450k18h18 : Mid.Policy := ⟨450, 462, 36, 18, 13368, 107546, false⟩

private theorem gainL450k18h18 : WorstPoint.Gram.checkGain true 17 41268 450 13 = true := by
  decide +kernel

private theorem tollL450k18h18 : WorstPoint.crestToll policyL450k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL450k18h18_2 : entry false policyL450k18h18 18 18 254000 237907 5 5854005855 0 250000 = true := by
  decide +kernel

private theorem partL450k18h18_3 : entry false policyL450k18h18 18 18 237907 233953 5 5855961885 0 250000 = true := by
  decide +kernel

private theorem partL450k18h18_4 : entry false policyL450k18h18 18 18 233953 231886 5 5855945603 0 250000 = true := by
  decide +kernel

private theorem partL450k18h18_6 : entry false policyL450k18h18 18 18 231886 222916 5 5655936837 0 125000 = true := by
  decide +kernel

private theorem partL450k18h18_7 : entry false policyL450k18h18 18 18 222916 214576 5 5655899215 0 125000 = true := by
  decide +kernel

private theorem partL450k18h18_8 : entry false policyL450k18h18 18 18 214576 209313 5 5455863349 0 125000 = true := by
  decide +kernel

private theorem partL450k18h18_9 : entry false policyL450k18h18 18 18 209313 206262 5 5455840485 0 125000 = true := by
  decide +kernel

private theorem partL450k18h18_10 : entry false policyL450k18h18 18 18 206262 204198 5 5455827099 0 125000 = true := by
  decide +kernel

private theorem partL450k18h18_12 : entry false policyL450k18h18 18 18 204198 194741 5 5255817787 0 62500 = true := by
  decide +kernel

private theorem partL450k18h18_13 : entry false policyL450k18h18 18 18 194741 188900 5 5253775433 0 62500 = true := by
  decide +kernel

private theorem partL450k18h18_14 : entry false policyL450k18h18 18 18 188900 184900 5 5053748559 0 62500 = true := by
  decide +kernel

private theorem partL450k18h18_15 : entry false policyL450k18h18 18 18 184900 180026 5 5253730255 0 62500 = true := by
  decide +kernel

private theorem partL450k18h18_16 : entry false policyL450k18h18 18 18 180026 176110 5 5053707233 0 62500 = true := by
  decide +kernel

private theorem partL450k18h18_17 : entry false policyL450k18h18 18 18 176110 173165 5 5053688673 0 62500 = true := by
  decide +kernel

private theorem partL450k18h18_18 : entry false policyL450k18h18 18 18 173165 170492 5 5053674577 0 62500 = true := by
  decide +kernel

private theorem partL450k18h18_19 : entry false policyL450k18h18 18 18 170492 169032 5 5053661681 0 62500 = true := by
  decide +kernel

private theorem partL450k18h18_21 : entry false policyL450k18h18 18 18 169032 162449 5 5053654595 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_22 : entry false policyL450k18h18 18 18 162449 157091 5 5055622255 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_23 : entry false policyL450k18h18 18 18 157091 150886 5 351355941744 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_24 : entry false policyL450k18h18 18 18 150886 142648 5 372895931656 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_25 : entry false policyL450k18h18 18 18 142648 130832 5 401809917560 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_26 : entry false policyL450k18h18 18 18 130832 114670 5 443939895768 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_27 : entry false policyL450k18h18 18 18 114670 91106 5 502891862410 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_28 : entry false policyL450k18h18 18 18 91106 61048 4 644041856392 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_29 : entry false policyL450k18h18 18 18 61048 24076 4 766643759958 0 31250 = true := by
  decide +kernel

private theorem partL450k18h18_30 : entry false policyL450k18h18 18 18 24076 0 2 625658 0 31250 = true := by
  decide +kernel

private theorem chainL450k18h18_27 : ChainAt false policyL450k18h18 18 18 114670 0 31250 :=
  ChainAt.cons partL450k18h18_27 (ChainAt.cons partL450k18h18_28 (ChainAt.cons partL450k18h18_29 (ChainAt.endAt partL450k18h18_30)))

private theorem partL450k18h18_31 : entry false policyL450k18h18 18 18 169032 160243 5 5053640489 31250 62500 = true := by
  decide +kernel

private theorem partL450k18h18_32 : entry false policyL450k18h18 18 18 160243 153395 5 5055594987 31250 62500 = true := by
  decide +kernel

private theorem partL450k18h18_33 : entry false policyL450k18h18 18 18 153395 145189 5 251329804840 31250 62500 = true := by
  decide +kernel

private theorem partL450k18h18_34 : entry false policyL450k18h18 18 18 145189 133869 5 279653788308 31250 62500 = true := by
  decide +kernel

private theorem partL450k18h18_35 : entry false policyL450k18h18 18 18 133869 118967 5 319305763690 31250 62500 = true := by
  decide +kernel

private theorem partL450k18h18_36 : entry false policyL450k18h18 18 18 118967 97385 5 372589727482 31250 62500 = true := by
  decide +kernel

private theorem partL450k18h18_37 : entry false policyL450k18h18 18 18 97385 69165 5 452117665072 31250 62500 = true := by
  decide +kernel

private theorem partL450k18h18_38 : entry false policyL450k18h18 18 18 69165 34897 5 560819555976 31250 62500 = true := by
  decide +kernel

private theorem partL450k18h18_39 : entry false policyL450k18h18 18 18 34897 0 4 626302 31250 62500 = true := by
  decide +kernel

private theorem chainL450k18h18_37 : ChainAt false policyL450k18h18 18 18 97385 31250 62500 :=
  ChainAt.cons partL450k18h18_37 (ChainAt.cons partL450k18h18_38 (ChainAt.endAt partL450k18h18_39))

private theorem chainL450k18h18_20 : ChainAt false policyL450k18h18 18 18 169032 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL450k18h18_21 (ChainAt.cons partL450k18h18_22 (ChainAt.cons partL450k18h18_23 (ChainAt.cons partL450k18h18_24 (ChainAt.cons partL450k18h18_25 (ChainAt.cons partL450k18h18_26 (chainL450k18h18_27))))))) (ChainAt.cons partL450k18h18_31 (ChainAt.cons partL450k18h18_32 (ChainAt.cons partL450k18h18_33 (ChainAt.cons partL450k18h18_34 (ChainAt.cons partL450k18h18_35 (ChainAt.cons partL450k18h18_36 (chainL450k18h18_37)))))))

private theorem chainL450k18h18_13 : ChainAt false policyL450k18h18 18 18 194741 0 62500 :=
  ChainAt.cons partL450k18h18_13 (ChainAt.cons partL450k18h18_14 (ChainAt.cons partL450k18h18_15 (ChainAt.cons partL450k18h18_16 (ChainAt.cons partL450k18h18_17 (ChainAt.cons partL450k18h18_18 (ChainAt.cons partL450k18h18_19 (chainL450k18h18_20)))))))

private theorem partL450k18h18_40 : entry false policyL450k18h18 18 18 204198 193237 5 5455803627 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_41 : entry false policyL450k18h18 18 18 193237 185249 5 5255750005 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_42 : entry false policyL450k18h18 18 18 185249 177427 5 5253709931 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_43 : entry false policyL450k18h18 18 18 177427 171886 5 5053669477 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_44 : entry false policyL450k18h18 18 18 171886 166617 5 5053640311 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_45 : entry false policyL450k18h18 18 18 166617 162809 5 5055612045 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_46 : entry false policyL450k18h18 18 18 162809 159569 5 5055591273 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_47 : entry false policyL450k18h18 18 18 159569 156949 5 5053573361 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_48 : entry false policyL450k18h18 18 18 156949 154849 5 5055558717 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_49 : entry false policyL450k18h18 18 18 154849 153619 5 134861676672 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_50 : entry false policyL450k18h18 18 18 153619 151592 5 139025673848 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_51 : entry false policyL450k18h18 18 18 151592 149338 5 145903669136 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_52 : entry false policyL450k18h18 18 18 149338 145946 5 153575663804 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_53 : entry false policyL450k18h18 18 18 145946 141336 5 165169655596 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_54 : entry false policyL450k18h18 18 18 141336 135168 5 181019644062 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_55 : entry false policyL450k18h18 18 18 135168 125098 5 202395627892 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_56 : entry false policyL450k18h18 18 18 125098 111650 5 237729599472 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_57 : entry false policyL450k18h18 18 18 111650 94001 5 285797556860 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_58 : entry false policyL450k18h18 18 18 94001 72111 5 350509490282 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_59 : entry false policyL450k18h18 18 18 72111 46575 5 948170 62500 125000 = true := by
  decide +kernel

private theorem partL450k18h18_60 : entry false policyL450k18h18 18 18 46575 9292 5 640712 62500 125000 = true := by
  decide +kernel

private theorem chainL450k18h18_61 : ChainAt false policyL450k18h18 18 18 9292 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 9292) < 62500)

private theorem chainL450k18h18_55 : ChainAt false policyL450k18h18 18 18 135168 62500 125000 :=
  ChainAt.cons partL450k18h18_55 (ChainAt.cons partL450k18h18_56 (ChainAt.cons partL450k18h18_57 (ChainAt.cons partL450k18h18_58 (ChainAt.cons partL450k18h18_59 (ChainAt.cons partL450k18h18_60 (chainL450k18h18_61))))))

private theorem chainL450k18h18_41 : ChainAt false policyL450k18h18 18 18 193237 62500 125000 :=
  ChainAt.cons partL450k18h18_41 (ChainAt.cons partL450k18h18_42 (ChainAt.cons partL450k18h18_43 (ChainAt.cons partL450k18h18_44 (ChainAt.cons partL450k18h18_45 (ChainAt.cons partL450k18h18_46 (ChainAt.cons partL450k18h18_47 (ChainAt.cons partL450k18h18_48 (ChainAt.cons partL450k18h18_49 (ChainAt.cons partL450k18h18_50 (ChainAt.cons partL450k18h18_51 (ChainAt.cons partL450k18h18_52 (ChainAt.cons partL450k18h18_53 (ChainAt.cons partL450k18h18_54 (chainL450k18h18_55))))))))))))))

private theorem chainL450k18h18_11 : ChainAt false policyL450k18h18 18 18 204198 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL450k18h18_12 (chainL450k18h18_13)) (ChainAt.cons partL450k18h18_40 (chainL450k18h18_41))

private theorem partL450k18h18_62 : entry false policyL450k18h18 18 18 231886 217760 4 5855925991 125000 250000 = true := by
  decide +kernel

private theorem partL450k18h18_63 : entry false policyL450k18h18 18 18 217760 207121 5 5655856481 125000 250000 = true := by
  decide +kernel

private theorem partL450k18h18_64 : entry false policyL450k18h18 18 18 207121 201871 5 5455802025 125000 250000 = true := by
  decide +kernel

private theorem partL450k18h18_65 : entry false policyL450k18h18 18 18 201871 199047 5 5455774535 125000 250000 = true := by
  decide +kernel

private theorem partL450k18h18_66 : entry false policyL450k18h18 18 18 199047 197554 5 5455759539 125000 250000 = true := by
  decide +kernel

private theorem partL450k18h18_68 : entry false policyL450k18h18 18 18 197554 188068 5 5255751351 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_69 : entry false policyL450k18h18 18 18 188068 177476 5 5255699557 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_70 : entry false policyL450k18h18 18 18 177476 169333 5 5253639427 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_71 : entry false policyL450k18h18 18 18 169333 163198 5 5255591357 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_72 : entry false policyL450k18h18 18 18 163198 158286 5 5055553759 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_73 : entry false policyL450k18h18 18 18 158286 154468 5 5055523019 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_74 : entry false policyL450k18h18 18 18 154468 151395 5 5055498599 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_75 : entry false policyL450k18h18 18 18 151395 147172 5 5055478587 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_76 : entry false policyL450k18h18 18 18 147172 141274 5 1445484 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_77 : entry false policyL450k18h18 18 18 141274 133257 5 1405168 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_78 : entry false policyL450k18h18 18 18 133257 123000 5 1347984 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_79 : entry false policyL450k18h18 18 18 123000 109801 5 23347293482 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_80 : entry false policyL450k18h18 18 18 109801 93426 5 69519229680 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_81 : entry false policyL450k18h18 18 18 93426 73306 5 1001538 125000 187500 = true := by
  decide +kernel

private theorem partL450k18h18_82 : entry false policyL450k18h18 18 18 73306 44063 5 740178 125000 187500 = true := by
  decide +kernel

private theorem chainL450k18h18_83 : ChainAt false policyL450k18h18 18 18 44063 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 44063) < 125000)

private theorem chainL450k18h18_69 : ChainAt false policyL450k18h18 18 18 188068 125000 187500 :=
  ChainAt.cons partL450k18h18_69 (ChainAt.cons partL450k18h18_70 (ChainAt.cons partL450k18h18_71 (ChainAt.cons partL450k18h18_72 (ChainAt.cons partL450k18h18_73 (ChainAt.cons partL450k18h18_74 (ChainAt.cons partL450k18h18_75 (ChainAt.cons partL450k18h18_76 (ChainAt.cons partL450k18h18_77 (ChainAt.cons partL450k18h18_78 (ChainAt.cons partL450k18h18_79 (ChainAt.cons partL450k18h18_80 (ChainAt.cons partL450k18h18_81 (ChainAt.cons partL450k18h18_82 (chainL450k18h18_83))))))))))))))

private theorem partL450k18h18_84 : entry false policyL450k18h18 18 18 197554 182260 5 5455727651 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_85 : entry false policyL450k18h18 18 18 182260 171125 5 5253632965 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_86 : entry false policyL450k18h18 18 18 171125 162225 5 5255559405 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_87 : entry false policyL450k18h18 18 18 162225 152427 5 5255497113 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_88 : entry false policyL450k18h18 18 18 152427 144401 5 5255424225 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_89 : entry false policyL450k18h18 18 18 144401 137339 5 1355214 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_90 : entry false policyL450k18h18 18 18 137339 128506 5 1295452 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_91 : entry false policyL450k18h18 18 18 128506 116769 5 1214700 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_92 : entry false policyL450k18h18 18 18 116769 102188 5 1093394 187500 250000 = true := by
  decide +kernel

private theorem partL450k18h18_93 : entry false policyL450k18h18 18 18 102188 80614 5 905008 187500 250000 = true := by
  decide +kernel

private theorem chainL450k18h18_94 : ChainAt false policyL450k18h18 18 18 80614 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 80614) < 187500)

private theorem chainL450k18h18_85 : ChainAt false policyL450k18h18 18 18 182260 187500 250000 :=
  ChainAt.cons partL450k18h18_85 (ChainAt.cons partL450k18h18_86 (ChainAt.cons partL450k18h18_87 (ChainAt.cons partL450k18h18_88 (ChainAt.cons partL450k18h18_89 (ChainAt.cons partL450k18h18_90 (ChainAt.cons partL450k18h18_91 (ChainAt.cons partL450k18h18_92 (ChainAt.cons partL450k18h18_93 (chainL450k18h18_94)))))))))

private theorem chainL450k18h18_67 : ChainAt false policyL450k18h18 18 18 197554 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL450k18h18_68 (chainL450k18h18_69)) (ChainAt.cons partL450k18h18_84 (chainL450k18h18_85))

private theorem chainL450k18h18_5 : ChainAt false policyL450k18h18 18 18 231886 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL450k18h18_6 (ChainAt.cons partL450k18h18_7 (ChainAt.cons partL450k18h18_8 (ChainAt.cons partL450k18h18_9 (ChainAt.cons partL450k18h18_10 (chainL450k18h18_11)))))) (ChainAt.cons partL450k18h18_62 (ChainAt.cons partL450k18h18_63 (ChainAt.cons partL450k18h18_64 (ChainAt.cons partL450k18h18_65 (ChainAt.cons partL450k18h18_66 (chainL450k18h18_67))))))

private theorem partL450k18h18_95 : entry false policyL450k18h18 18 18 254000 228801 5 1999 250000 500000 = true := by
  decide +kernel

private theorem partL450k18h18_96 : entry false policyL450k18h18 18 18 228801 213877 5 6053893377 250000 500000 = true := by
  decide +kernel

private theorem partL450k18h18_97 : entry false policyL450k18h18 18 18 213877 209213 5 5855803927 250000 500000 = true := by
  decide +kernel

private theorem partL450k18h18_98 : entry false policyL450k18h18 18 18 209213 207156 5 5655774543 250000 500000 = true := by
  decide +kernel

private theorem partL450k18h18_100 : entry false policyL450k18h18 18 18 207156 198578 5 5655761455 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_101 : entry false policyL450k18h18 18 18 198578 188310 5 5655705331 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_102 : entry false policyL450k18h18 18 18 188310 181735 5 5453634269 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_103 : entry false policyL450k18h18 18 18 181735 175250 5 5455586449 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_104 : entry false policyL450k18h18 18 18 175250 166133 5 5455537101 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_105 : entry false policyL450k18h18 18 18 166133 157207 5 5455463413 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_106 : entry false policyL450k18h18 18 18 157207 150521 5 5455385277 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_107 : entry false policyL450k18h18 18 18 150521 144233 5 5455321835 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_108 : entry false policyL450k18h18 18 18 144233 137757 5 5455257267 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_109 : entry false policyL450k18h18 18 18 137757 129547 5 1178880 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_110 : entry false policyL450k18h18 18 18 129547 115398 5 1073114 250000 375000 = true := by
  decide +kernel

private theorem partL450k18h18_111 : entry false policyL450k18h18 18 18 115398 89187 5 815432 250000 375000 = true := by
  decide +kernel

private theorem chainL450k18h18_112 : ChainAt false policyL450k18h18 18 18 89187 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 89187) < 250000)

private theorem chainL450k18h18_106 : ChainAt false policyL450k18h18 18 18 157207 250000 375000 :=
  ChainAt.cons partL450k18h18_106 (ChainAt.cons partL450k18h18_107 (ChainAt.cons partL450k18h18_108 (ChainAt.cons partL450k18h18_109 (ChainAt.cons partL450k18h18_110 (ChainAt.cons partL450k18h18_111 (chainL450k18h18_112))))))

private theorem partL450k18h18_113 : entry false policyL450k18h18 18 18 207156 190904 5 1691483 375000 500000 = true := by
  decide +kernel

private theorem partL450k18h18_114 : entry false policyL450k18h18 18 18 190904 175887 5 1540473 375000 500000 = true := by
  decide +kernel

private theorem partL450k18h18_115 : entry false policyL450k18h18 18 18 175887 159853 5 1368755 375000 500000 = true := by
  decide +kernel

private theorem partL450k18h18_116 : entry false policyL450k18h18 18 18 159853 138540 5 1101625 375000 500000 = true := by
  decide +kernel

private theorem chainL450k18h18_117 : ChainAt false policyL450k18h18 18 18 138540 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 138540) < 375000)

private theorem chainL450k18h18_99 : ChainAt false policyL450k18h18 18 18 207156 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL450k18h18_100 (ChainAt.cons partL450k18h18_101 (ChainAt.cons partL450k18h18_102 (ChainAt.cons partL450k18h18_103 (ChainAt.cons partL450k18h18_104 (ChainAt.cons partL450k18h18_105 (chainL450k18h18_106))))))) (ChainAt.cons partL450k18h18_113 (ChainAt.cons partL450k18h18_114 (ChainAt.cons partL450k18h18_115 (ChainAt.cons partL450k18h18_116 (chainL450k18h18_117)))))

private theorem chainL450k18h18_1 : ChainAt false policyL450k18h18 18 18 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL450k18h18_2 (ChainAt.cons partL450k18h18_3 (ChainAt.cons partL450k18h18_4 (chainL450k18h18_5)))) (ChainAt.cons partL450k18h18_95 (ChainAt.cons partL450k18h18_96 (ChainAt.cons partL450k18h18_97 (ChainAt.cons partL450k18h18_98 (chainL450k18h18_99)))))

private theorem partL450k18h18_118 : entry false policyL450k18h18 18 18 254000 233207 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL450k18h18_119 : entry false policyL450k18h18 18 18 233207 206869 5 1860169 500000 1000000 = true := by
  decide +kernel

private theorem partL450k18h18_120 : entry false policyL450k18h18 18 18 206869 177058 5 1561693 500000 1000000 = true := by
  decide +kernel

private theorem chainL450k18h18_121 : ChainAt false policyL450k18h18 18 18 177058 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 177058) < 500000)

private theorem chainL450k18h18_0 : ChainAt false policyL450k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainL450k18h18_1) (ChainAt.cons partL450k18h18_118 (ChainAt.cons partL450k18h18_119 (ChainAt.cons partL450k18h18_120 (chainL450k18h18_121))))

private theorem coverL450k18h18 : Covers false policyL450k18h18 18 18 :=
  chainL450k18h18_0

theorem rangeL450k18h18 : Section 450 462 18 18 :=
  section_of (N:=450) (M:=462) (k:=18) (H:=18) (p:=13368) (u:=107546) (P:=41268) coverL450k18h18 tollL450k18h18 gainL450k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
