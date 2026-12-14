module

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 400 to 412, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL400k18h18 : Mid.Policy := ⟨400, 412, 39, 18, 15078, 109904, false⟩

private theorem gainL400k18h18 : WorstPoint.Gram.checkGain true 17 40844 400 13 = true := by
  decide +kernel

private theorem tollL400k18h18 : WorstPoint.crestToll policyL400k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL400k18h18_2 : entry false policyL400k18h18 18 18 254000 248899 5 6254006255 0 250000 = true := by
  decide +kernel

private theorem partL400k18h18_4 : entry false policyL400k18h18 18 18 248899 240096 5 6054006055 0 125000 = true := by
  decide +kernel

private theorem partL400k18h18_5 : entry false policyL400k18h18 18 18 240096 237584 5 6055971039 0 125000 = true := by
  decide +kernel

private theorem partL400k18h18_6 : entry false policyL400k18h18 18 18 237584 236137 5 6055960759 0 125000 = true := by
  decide +kernel

private theorem partL400k18h18_8 : entry false policyL400k18h18 18 18 236137 228461 5 5855954613 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_9 : entry false policyL400k18h18 18 18 228461 223652 5 5655922559 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_10 : entry false policyL400k18h18 18 18 223652 216911 5 5855902531 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_11 : entry false policyL400k18h18 18 18 216911 211595 5 19208164496013236 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_12 : entry false policyL400k18h18 18 18 211595 205109 5 18676180228006530 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_13 : entry false policyL400k18h18 18 18 205109 196828 5 18066199651998144 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_14 : entry false policyL400k18h18 18 18 196828 186116 5 17292224709987030 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_15 : entry false policyL400k18h18 18 18 186116 173424 5 16294257561971914 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_16 : entry false policyL400k18h18 18 18 173424 156957 5 15114297147952802 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_17 : entry false policyL400k18h18 18 18 156957 135835 4 14980404451979182 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_18 : entry false policyL400k18h18 18 18 135835 108381 4 12788475009941454 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_19 : entry false policyL400k18h18 18 18 108381 73420 4 9950570709882610 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_20 : entry false policyL400k18h18 18 18 73420 33342 5 5854639079722070 0 62500 = true := by
  decide +kernel

private theorem partL400k18h18_21 : entry false policyL400k18h18 18 18 33342 0 3 1184002368736576 0 62500 = true := by
  decide +kernel

private theorem chainL400k18h18_13 : ChainAt false policyL400k18h18 18 18 205109 0 62500 :=
  ChainAt.cons partL400k18h18_13 (ChainAt.cons partL400k18h18_14 (ChainAt.cons partL400k18h18_15 (ChainAt.cons partL400k18h18_16 (ChainAt.cons partL400k18h18_17 (ChainAt.cons partL400k18h18_18 (ChainAt.cons partL400k18h18_19 (ChainAt.cons partL400k18h18_20 (ChainAt.endAt partL400k18h18_21))))))))

private theorem partL400k18h18_22 : entry false policyL400k18h18 18 18 236137 229490 5 5855950743 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_23 : entry false policyL400k18h18 18 18 229490 225981 5 5855921203 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_24 : entry false policyL400k18h18 18 18 225981 217512 5 6055905609 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_25 : entry false policyL400k18h18 18 18 217512 213183 5 17928035857878772 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_26 : entry false policyL400k18h18 18 18 213183 207836 5 17498034997858216 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_27 : entry false policyL400k18h18 18 18 207836 200932 5 16988033977832516 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_28 : entry false policyL400k18h18 18 18 200932 192948 5 16348032697798782 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_29 : entry false policyL400k18h18 18 18 192948 183225 5 15606031213758924 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_30 : entry false policyL400k18h18 18 18 183225 170402 5 14700042495722156 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_31 : entry false policyL400k18h18 18 18 170402 154338 5 13512081717695554 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_32 : entry false policyL400k18h18 18 18 154338 133909 5 12024131871658758 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_33 : entry false policyL400k18h18 18 18 133909 106952 5 10134197415604980 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_34 : entry false policyL400k18h18 18 18 106952 74912 5 7626287175517184 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_35 : entry false policyL400k18h18 18 18 74912 40055 5 4600009200979714 62500 125000 = true := by
  decide +kernel

private theorem partL400k18h18_36 : entry false policyL400k18h18 18 18 40055 0 4 1394002788527002 62500 125000 = true := by
  decide +kernel

private theorem chainL400k18h18_27 : ChainAt false policyL400k18h18 18 18 207836 62500 125000 :=
  ChainAt.cons partL400k18h18_27 (ChainAt.cons partL400k18h18_28 (ChainAt.cons partL400k18h18_29 (ChainAt.cons partL400k18h18_30 (ChainAt.cons partL400k18h18_31 (ChainAt.cons partL400k18h18_32 (ChainAt.cons partL400k18h18_33 (ChainAt.cons partL400k18h18_34 (ChainAt.cons partL400k18h18_35 (ChainAt.endAt partL400k18h18_36)))))))))

private theorem chainL400k18h18_7 : ChainAt false policyL400k18h18 18 18 236137 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL400k18h18_8 (ChainAt.cons partL400k18h18_9 (ChainAt.cons partL400k18h18_10 (ChainAt.cons partL400k18h18_11 (ChainAt.cons partL400k18h18_12 (chainL400k18h18_13)))))) (ChainAt.cons partL400k18h18_22 (ChainAt.cons partL400k18h18_23 (ChainAt.cons partL400k18h18_24 (ChainAt.cons partL400k18h18_25 (ChainAt.cons partL400k18h18_26 (chainL400k18h18_27))))))

private theorem partL400k18h18_37 : entry false policyL400k18h18 18 18 248899 234953 5 6256006215 125000 250000 = true := by
  decide +kernel

private theorem partL400k18h18_38 : entry false policyL400k18h18 18 18 234953 231886 5 6057940863 125000 250000 = true := by
  decide +kernel

private theorem partL400k18h18_40 : entry false policyL400k18h18 18 18 231886 226348 5 6057926193 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_41 : entry false policyL400k18h18 18 18 226348 216131 5 6255899569 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_42 : entry false policyL400k18h18 18 18 216131 210196 5 16466032933859106 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_43 : entry false policyL400k18h18 18 18 210196 203083 5 15896031793828342 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_44 : entry false policyL400k18h18 18 18 203083 195020 5 15248030497790718 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_45 : entry false policyL400k18h18 18 18 195020 185579 5 14512029025746950 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_46 : entry false policyL400k18h18 18 18 185579 172835 5 13648027297694048 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_47 : entry false policyL400k18h18 18 18 172835 156629 5 12476024953619460 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_48 : entry false policyL400k18h18 18 18 156629 137017 5 10978021957518402 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_49 : entry false policyL400k18h18 18 18 137017 110875 5 9152018305384320 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_50 : entry false policyL400k18h18 18 18 110875 80893 5 6700049161212064 125000 187500 = true := by
  decide +kernel

private theorem partL400k18h18_51 : entry false policyL400k18h18 18 18 80893 45503 5 3770007540856088 125000 187500 = true := by
  decide +kernel

private theorem chainL400k18h18_52 : ChainAt false policyL400k18h18 18 18 45503 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 45503) < 125000)

private theorem chainL400k18h18_46 : ChainAt false policyL400k18h18 18 18 185579 125000 187500 :=
  ChainAt.cons partL400k18h18_46 (ChainAt.cons partL400k18h18_47 (ChainAt.cons partL400k18h18_48 (ChainAt.cons partL400k18h18_49 (ChainAt.cons partL400k18h18_50 (ChainAt.cons partL400k18h18_51 (chainL400k18h18_52))))))

private theorem partL400k18h18_53 : entry false policyL400k18h18 18 18 231886 223411 5 6057919291 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_54 : entry false policyL400k18h18 18 18 223411 212984 5 6253874609 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_55 : entry false policyL400k18h18 18 18 212984 204971 5 14714029429825928 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_56 : entry false policyL400k18h18 18 18 204971 196928 5 13996027993779696 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_57 : entry false policyL400k18h18 18 18 196928 186973 5 13272026545731732 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_58 : entry false policyL400k18h18 18 18 186973 173637 5 12372024745669946 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_59 : entry false policyL400k18h18 18 18 173637 157657 5 11164022329582306 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_60 : entry false policyL400k18h18 18 18 157657 136210 5 9704019409468194 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_61 : entry false policyL400k18h18 18 18 136210 111552 5 7730015461293262 187500 250000 = true := by
  decide +kernel

private theorem partL400k18h18_62 : entry false policyL400k18h18 18 18 111552 82672 5 5358010717037630 187500 250000 = true := by
  decide +kernel

private theorem chainL400k18h18_63 : ChainAt false policyL400k18h18 18 18 82672 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 82672) < 187500)

private theorem chainL400k18h18_59 : ChainAt false policyL400k18h18 18 18 173637 187500 250000 :=
  ChainAt.cons partL400k18h18_59 (ChainAt.cons partL400k18h18_60 (ChainAt.cons partL400k18h18_61 (ChainAt.cons partL400k18h18_62 (chainL400k18h18_63))))

private theorem chainL400k18h18_39 : ChainAt false policyL400k18h18 18 18 231886 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL400k18h18_40 (ChainAt.cons partL400k18h18_41 (ChainAt.cons partL400k18h18_42 (ChainAt.cons partL400k18h18_43 (ChainAt.cons partL400k18h18_44 (ChainAt.cons partL400k18h18_45 (chainL400k18h18_46))))))) (ChainAt.cons partL400k18h18_53 (ChainAt.cons partL400k18h18_54 (ChainAt.cons partL400k18h18_55 (ChainAt.cons partL400k18h18_56 (ChainAt.cons partL400k18h18_57 (ChainAt.cons partL400k18h18_58 (chainL400k18h18_59)))))))

private theorem chainL400k18h18_3 : ChainAt false policyL400k18h18 18 18 248899 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL400k18h18_4 (ChainAt.cons partL400k18h18_5 (ChainAt.cons partL400k18h18_6 (chainL400k18h18_7)))) (ChainAt.cons partL400k18h18_37 (ChainAt.cons partL400k18h18_38 (chainL400k18h18_39)))

private theorem partL400k18h18_64 : entry false policyL400k18h18 18 18 254000 233184 5 9542019084009542 250000 500000 = true := by
  decide +kernel

private theorem partL400k18h18_65 : entry false policyL400k18h18 18 18 233184 228846 5 9542019085922004 250000 500000 = true := by
  decide +kernel

private theorem partL400k18h18_66 : entry false policyL400k18h18 18 18 228846 222484 5 9542019085897126 250000 500000 = true := by
  decide +kernel

private theorem partL400k18h18_67 : entry false policyL400k18h18 18 18 222484 221037 5 9542019085859810 250000 500000 = true := by
  decide +kernel

private theorem partL400k18h18_69 : entry false policyL400k18h18 18 18 221037 212797 5 12136024273853772 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_70 : entry false policyL400k18h18 18 18 212797 208384 5 11886023773803258 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_71 : entry false policyL400k18h18 18 18 208384 204989 5 11520023041775148 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_72 : entry false policyL400k18h18 18 18 204989 201409 5 11238022477753100 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_73 : entry false policyL400k18h18 18 18 201409 197674 5 10940021881729426 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_74 : entry false policyL400k18h18 18 18 197674 191331 5 10632021265704238 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_75 : entry false policyL400k18h18 18 18 191331 185078 5 10104020209660224 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_76 : entry false policyL400k18h18 18 18 185078 178453 5 9586019173615154 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_77 : entry false policyL400k18h18 18 18 178453 167671 5 9036018073565344 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_78 : entry false policyL400k18h18 18 18 167671 153103 5 8140016281478924 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_79 : entry false policyL400k18h18 18 18 153103 137482 5 6928013857348378 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_80 : entry false policyL400k18h18 18 18 137482 113868 5 6232012465181838 250000 375000 = true := by
  decide +kernel

private theorem partL400k18h18_81 : entry false policyL400k18h18 18 18 113868 73162 5 4856009712777976 250000 375000 = true := by
  decide +kernel

private theorem chainL400k18h18_82 : ChainAt false policyL400k18h18 18 18 73162 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 73162) < 250000)

private theorem chainL400k18h18_75 : ChainAt false policyL400k18h18 18 18 191331 250000 375000 :=
  ChainAt.cons partL400k18h18_75 (ChainAt.cons partL400k18h18_76 (ChainAt.cons partL400k18h18_77 (ChainAt.cons partL400k18h18_78 (ChainAt.cons partL400k18h18_79 (ChainAt.cons partL400k18h18_80 (ChainAt.cons partL400k18h18_81 (chainL400k18h18_82)))))))

private theorem partL400k18h18_83 : entry false policyL400k18h18 18 18 221037 208611 5 9382018765812758 375000 500000 = true := by
  decide +kernel

private theorem partL400k18h18_84 : entry false policyL400k18h18 18 18 208611 199220 5 8450016901712280 375000 500000 = true := by
  decide +kernel

private theorem partL400k18h18_85 : entry false policyL400k18h18 18 18 199220 185345 5 7746015493628784 375000 500000 = true := by
  decide +kernel

private theorem partL400k18h18_86 : entry false policyL400k18h18 18 18 185345 168333 5 6848013697488498 375000 500000 = true := by
  decide +kernel

private theorem partL400k18h18_87 : entry false policyL400k18h18 18 18 168333 141985 5 6468012937267264 375000 500000 = true := by
  decide +kernel

private theorem chainL400k18h18_88 : ChainAt false policyL400k18h18 18 18 141985 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 141985) < 375000)

private theorem chainL400k18h18_68 : ChainAt false policyL400k18h18 18 18 221037 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL400k18h18_69 (ChainAt.cons partL400k18h18_70 (ChainAt.cons partL400k18h18_71 (ChainAt.cons partL400k18h18_72 (ChainAt.cons partL400k18h18_73 (ChainAt.cons partL400k18h18_74 (chainL400k18h18_75))))))) (ChainAt.cons partL400k18h18_83 (ChainAt.cons partL400k18h18_84 (ChainAt.cons partL400k18h18_85 (ChainAt.cons partL400k18h18_86 (ChainAt.cons partL400k18h18_87 (chainL400k18h18_88))))))

private theorem chainL400k18h18_1 : ChainAt false policyL400k18h18 18 18 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL400k18h18_2 (chainL400k18h18_3)) (ChainAt.cons partL400k18h18_64 (ChainAt.cons partL400k18h18_65 (ChainAt.cons partL400k18h18_66 (ChainAt.cons partL400k18h18_67 (chainL400k18h18_68)))))

private theorem partL400k18h18_89 : entry false policyL400k18h18 18 18 254000 241893 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partL400k18h18_90 : entry false policyL400k18h18 18 18 241893 228994 5 2900005801940794 500000 1000000 = true := by
  decide +kernel

private theorem partL400k18h18_91 : entry false policyL400k18h18 18 18 228994 212639 5 5058010117824862 500000 1000000 = true := by
  decide +kernel

private theorem partL400k18h18_92 : entry false policyL400k18h18 18 18 212639 189903 5 5978011957645190 500000 1000000 = true := by
  decide +kernel

private theorem partL400k18h18_93 : entry false policyL400k18h18 18 18 189903 153652 5 6100012201207182 500000 1000000 = true := by
  decide +kernel

private theorem chainL400k18h18_94 : ChainAt false policyL400k18h18 18 18 153652 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 153652) < 500000)

private theorem chainL400k18h18_0 : ChainAt false policyL400k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainL400k18h18_1) (ChainAt.cons partL400k18h18_89 (ChainAt.cons partL400k18h18_90 (ChainAt.cons partL400k18h18_91 (ChainAt.cons partL400k18h18_92 (ChainAt.cons partL400k18h18_93 (chainL400k18h18_94))))))

private theorem coverL400k18h18 : Covers false policyL400k18h18 18 18 :=
  chainL400k18h18_0

theorem rangeL400k18h18 : Section 400 412 18 18 :=
  section_of (N:=400) (M:=412) (k:=18) (H:=18) (p:=15078) (u:=109904) (P:=40844) coverL400k18h18 tollL400k18h18 gainL400k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
