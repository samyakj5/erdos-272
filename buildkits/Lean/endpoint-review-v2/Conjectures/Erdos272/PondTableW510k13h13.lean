module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 510 to 518, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW510k13h13 : Mid.Policy := ⟨510, 518, 37, 13, 9664, 95941, false⟩

private theorem gainW510k13h13 : WorstPoint.Gram.checkGain false 13 25799 510 9 = true := by
  decide +kernel

private theorem tollW510k13h13 : WorstPoint.crestToll policyW510k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW510k13h13_0 : entry false policyW510k13h13 13 13 254000 242303 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_1 : entry false policyW510k13h13 13 13 242303 232021 2 1973973 0 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_2 : entry false policyW510k13h13 13 13 232021 223331 2 1931745 0 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_3 : entry false policyW510k13h13 13 13 223331 217359 2 1895319 0 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_4 : entry false policyW510k13h13 13 13 217359 213009 2 1869873 0 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_5 : entry false policyW510k13h13 13 13 213009 210369 2 1851117 0 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_6 : entry false policyW510k13h13 13 13 210369 208429 2 1839643 0 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_8 : entry false policyW510k13h13 13 13 208429 194064 2 1831163 0 296111 = true := by
  decide +kernel

private theorem partW510k13h13_9 : entry false policyW510k13h13 13 13 194064 188259 2 1767109 0 296111 = true := by
  decide +kernel

private theorem partW510k13h13_10 : entry false policyW510k13h13 13 13 188259 185569 2 1740555 0 296111 = true := by
  decide +kernel

private theorem partW510k13h13_12 : entry false policyW510k13h13 13 13 185569 173242 2 1728111 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_13 : entry false policyW510k13h13 13 13 173242 160794 3 1669895 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_14 : entry false policyW510k13h13 13 13 160794 151655 3 1608967 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_15 : entry false policyW510k13h13 13 13 151655 144436 3 1562719 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_16 : entry false policyW510k13h13 13 13 144436 138456 3 1525191 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_17 : entry false policyW510k13h13 13 13 138456 133712 3 1493389 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_18 : entry false policyW510k13h13 13 13 133712 130324 3 1467669 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_19 : entry false policyW510k13h13 13 13 130324 126952 3 1449019 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_20 : entry false policyW510k13h13 13 13 126952 124133 3 1430215 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_21 : entry false policyW510k13h13 13 13 124133 116299 3 1414303 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_22 : entry false policyW510k13h13 13 13 116299 106306 3 1369107 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_23 : entry false policyW510k13h13 13 13 106306 97155 3 1309187 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_24 : entry false policyW510k13h13 13 13 97155 90878 3 1251789 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_25 : entry false policyW510k13h13 13 13 90878 86535 3 1210841 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_26 : entry false policyW510k13h13 13 13 86535 84008 3 1181675 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_27 : entry false policyW510k13h13 13 13 84008 82164 3 1164367 0 148055 = true := by
  decide +kernel

private theorem partW510k13h13_29 : entry false policyW510k13h13 13 13 82164 71754 4 1151573 0 74027 = true := by
  decide +kernel

private theorem partW510k13h13_30 : entry false policyW510k13h13 13 13 71754 63875 4 1076479 0 74027 = true := by
  decide +kernel

private theorem partW510k13h13_31 : entry false policyW510k13h13 13 13 63875 57726 4 1015943 0 74027 = true := by
  decide +kernel

private theorem partW510k13h13_32 : entry false policyW510k13h13 13 13 57726 52816 4 966051 0 74027 = true := by
  decide +kernel

private theorem partW510k13h13_33 : entry false policyW510k13h13 13 13 52816 48984 4 924271 0 74027 = true := by
  decide +kernel

private theorem partW510k13h13_34 : entry false policyW510k13h13 13 13 48984 46296 4 890295 0 74027 = true := by
  decide +kernel

private theorem partW510k13h13_35 : entry false policyW510k13h13 13 13 46296 44326 4 865663 0 74027 = true := by
  decide +kernel

private theorem partW510k13h13_37 : entry false policyW510k13h13 13 13 44326 39244 4 847151 0 37013 = true := by
  decide +kernel

private theorem partW510k13h13_38 : entry false policyW510k13h13 13 13 39244 35541 4 797405 0 37013 = true := by
  decide +kernel

private theorem partW510k13h13_39 : entry false policyW510k13h13 13 13 35541 32777 4 759095 0 37013 = true := by
  decide +kernel

private theorem partW510k13h13_40 : entry false policyW510k13h13 13 13 32777 30960 4 729179 0 37013 = true := by
  decide +kernel

private theorem partW510k13h13_42 : entry false policyW510k13h13 13 13 30960 28315 4 708821 0 18506 = true := by
  decide +kernel

private theorem partW510k13h13_43 : entry false policyW510k13h13 13 13 28315 26457 4 678085 0 18506 = true := by
  decide +kernel

private theorem partW510k13h13_45 : entry false policyW510k13h13 13 13 26457 24598 4 655627 0 9253 = true := by
  decide +kernel

private theorem partW510k13h13_46 : entry false policyW510k13h13 13 13 24598 23098 4 996387628736 0 9253 = true := by
  decide +kernel

private theorem partW510k13h13_47 : entry false policyW510k13h13 13 13 23098 19737 4 1003587616508 0 9253 = true := by
  decide +kernel

private theorem partW510k13h13_48 : entry false policyW510k13h13 13 13 19737 12018 4 1019833586786 0 9253 = true := by
  decide +kernel

private theorem partW510k13h13_49 : entry false policyW510k13h13 13 13 12018 0 3 1106561550068 0 9253 = true := by
  decide +kernel

private theorem partW510k13h13_50 : entry false policyW510k13h13 13 13 26457 24338 4 614803 9253 18506 = true := by
  decide +kernel

private theorem partW510k13h13_51 : entry false policyW510k13h13 13 13 24338 20893 4 960741546142 9253 18506 = true := by
  decide +kernel

private theorem partW510k13h13_52 : entry false policyW510k13h13 13 13 20893 12876 4 977213511216 9253 18506 = true := by
  decide +kernel

private theorem partW510k13h13_53 : entry false policyW510k13h13 13 13 12876 0 3 1064465451750 9253 18506 = true := by
  decide +kernel

private theorem chainW510k13h13_44 : ChainAt false policyW510k13h13 13 13 26457 0 18506 :=
  ChainAt.split (mid:=9253) (ChainAt.cons partW510k13h13_45 (ChainAt.cons partW510k13h13_46 (ChainAt.cons partW510k13h13_47 (ChainAt.cons partW510k13h13_48 (ChainAt.endAt partW510k13h13_49))))) (ChainAt.cons partW510k13h13_50 (ChainAt.cons partW510k13h13_51 (ChainAt.cons partW510k13h13_52 (ChainAt.endAt partW510k13h13_53))))

private theorem partW510k13h13_54 : entry false policyW510k13h13 13 13 30960 26883 4 632507 18506 37013 = true := by
  decide +kernel

private theorem partW510k13h13_55 : entry false policyW510k13h13 13 13 26883 24130 4 574415 18506 37013 = true := by
  decide +kernel

private theorem partW510k13h13_56 : entry false policyW510k13h13 13 13 24130 20926 4 925033456332 18506 37013 = true := by
  decide +kernel

private theorem partW510k13h13_57 : entry false policyW510k13h13 13 13 20926 13463 4 940247416008 18506 37013 = true := by
  decide +kernel

private theorem partW510k13h13_58 : entry false policyW510k13h13 13 13 13463 0 3 304176 18506 37013 = true := by
  decide +kernel

private theorem chainW510k13h13_41 : ChainAt false policyW510k13h13 13 13 30960 0 37013 :=
  ChainAt.split (mid:=18506) (ChainAt.cons partW510k13h13_42 (ChainAt.cons partW510k13h13_43 (chainW510k13h13_44))) (ChainAt.cons partW510k13h13_54 (ChainAt.cons partW510k13h13_55 (ChainAt.cons partW510k13h13_56 (ChainAt.cons partW510k13h13_57 (ChainAt.endAt partW510k13h13_58)))))

private theorem partW510k13h13_59 : entry false policyW510k13h13 13 13 44326 36633 4 726015 37013 74027 = true := by
  decide +kernel

private theorem partW510k13h13_60 : entry false policyW510k13h13 13 13 36633 31355 4 622631 37013 74027 = true := by
  decide +kernel

private theorem partW510k13h13_61 : entry false policyW510k13h13 13 13 31355 26052 4 538437 37013 74027 = true := by
  decide +kernel

private theorem partW510k13h13_62 : entry false policyW510k13h13 13 13 26052 20424 4 843275277558 37013 74027 = true := by
  decide +kernel

private theorem partW510k13h13_63 : entry false policyW510k13h13 13 13 20424 1658 4 869581138764 37013 74027 = true := by
  decide +kernel

private theorem chainW510k13h13_64 : ChainAt false policyW510k13h13 13 13 1658 37013 74027 :=
  ChainAt.close (by decide +kernel : min 74027 (Maple.exteriorCost 1658) < 37013)

private theorem chainW510k13h13_63 : ChainAt false policyW510k13h13 13 13 20424 37013 74027 :=
  ChainAt.cons partW510k13h13_63 (chainW510k13h13_64)

private theorem chainW510k13h13_36 : ChainAt false policyW510k13h13 13 13 44326 0 74027 :=
  ChainAt.split (mid:=37013) (ChainAt.cons partW510k13h13_37 (ChainAt.cons partW510k13h13_38 (ChainAt.cons partW510k13h13_39 (ChainAt.cons partW510k13h13_40 (chainW510k13h13_41))))) (ChainAt.cons partW510k13h13_59 (ChainAt.cons partW510k13h13_60 (ChainAt.cons partW510k13h13_61 (ChainAt.cons partW510k13h13_62 (chainW510k13h13_63)))))

private theorem partW510k13h13_65 : entry false policyW510k13h13 13 13 82164 69290 4 1015801 74027 148055 = true := by
  decide +kernel

private theorem partW510k13h13_66 : entry false policyW510k13h13 13 13 69290 58187 4 886775 74027 148055 = true := by
  decide +kernel

private theorem partW510k13h13_67 : entry false policyW510k13h13 13 13 58187 46209 4 753635 74027 148055 = true := by
  decide +kernel

private theorem partW510k13h13_68 : entry false policyW510k13h13 13 13 46209 33646 4 564211 74027 148055 = true := by
  decide +kernel

private theorem chainW510k13h13_69 : ChainAt false policyW510k13h13 13 13 33646 74027 148055 :=
  ChainAt.close (by decide +kernel : min 148055 (Maple.exteriorCost 33646) < 74027)

private theorem chainW510k13h13_28 : ChainAt false policyW510k13h13 13 13 82164 0 148055 :=
  ChainAt.split (mid:=74027) (ChainAt.cons partW510k13h13_29 (ChainAt.cons partW510k13h13_30 (ChainAt.cons partW510k13h13_31 (ChainAt.cons partW510k13h13_32 (ChainAt.cons partW510k13h13_33 (ChainAt.cons partW510k13h13_34 (ChainAt.cons partW510k13h13_35 (chainW510k13h13_36)))))))) (ChainAt.cons partW510k13h13_65 (ChainAt.cons partW510k13h13_66 (ChainAt.cons partW510k13h13_67 (ChainAt.cons partW510k13h13_68 (chainW510k13h13_69)))))

private theorem chainW510k13h13_27 : ChainAt false policyW510k13h13 13 13 84008 0 148055 :=
  ChainAt.cons partW510k13h13_27 (chainW510k13h13_28)

private theorem chainW510k13h13_13 : ChainAt false policyW510k13h13 13 13 173242 0 148055 :=
  ChainAt.cons partW510k13h13_13 (ChainAt.cons partW510k13h13_14 (ChainAt.cons partW510k13h13_15 (ChainAt.cons partW510k13h13_16 (ChainAt.cons partW510k13h13_17 (ChainAt.cons partW510k13h13_18 (ChainAt.cons partW510k13h13_19 (ChainAt.cons partW510k13h13_20 (ChainAt.cons partW510k13h13_21 (ChainAt.cons partW510k13h13_22 (ChainAt.cons partW510k13h13_23 (ChainAt.cons partW510k13h13_24 (ChainAt.cons partW510k13h13_25 (ChainAt.cons partW510k13h13_26 (chainW510k13h13_27))))))))))))))

private theorem partW510k13h13_70 : entry false policyW510k13h13 13 13 185569 166597 3 1669449 148055 296111 = true := by
  decide +kernel

private theorem partW510k13h13_71 : entry false policyW510k13h13 13 13 166597 149525 3 1553627 148055 296111 = true := by
  decide +kernel

private theorem partW510k13h13_72 : entry false policyW510k13h13 13 13 149525 128154 3 1439375 148055 296111 = true := by
  decide +kernel

private theorem partW510k13h13_73 : entry false policyW510k13h13 13 13 128154 109020 3 1277691 148055 296111 = true := by
  decide +kernel

private theorem partW510k13h13_74 : entry false policyW510k13h13 13 13 109020 91255 3 1105823 148055 296111 = true := by
  decide +kernel

private theorem partW510k13h13_75 : entry false policyW510k13h13 13 13 91255 71334 4 903873 148055 296111 = true := by
  decide +kernel

private theorem partW510k13h13_76 : entry false policyW510k13h13 13 13 71334 43511 4 512263 148055 296111 = true := by
  decide +kernel

private theorem chainW510k13h13_77 : ChainAt false policyW510k13h13 13 13 43511 148055 296111 :=
  ChainAt.close (by decide +kernel : min 296111 (Maple.exteriorCost 43511) < 148055)

private theorem chainW510k13h13_71 : ChainAt false policyW510k13h13 13 13 166597 148055 296111 :=
  ChainAt.cons partW510k13h13_71 (ChainAt.cons partW510k13h13_72 (ChainAt.cons partW510k13h13_73 (ChainAt.cons partW510k13h13_74 (ChainAt.cons partW510k13h13_75 (ChainAt.cons partW510k13h13_76 (chainW510k13h13_77))))))

private theorem chainW510k13h13_11 : ChainAt false policyW510k13h13 13 13 185569 0 296111 :=
  ChainAt.split (mid:=148055) (ChainAt.cons partW510k13h13_12 (chainW510k13h13_13)) (ChainAt.cons partW510k13h13_70 (chainW510k13h13_71))

private theorem partW510k13h13_78 : entry false policyW510k13h13 13 13 208429 184672 3 1744701 296111 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_79 : entry false policyW510k13h13 13 13 184672 157091 3 1565001 296111 1000000 = true := by
  decide +kernel

private theorem partW510k13h13_80 : entry false policyW510k13h13 13 13 157091 122439 3 1300995 296111 1000000 = true := by
  decide +kernel

private theorem chainW510k13h13_81 : ChainAt false policyW510k13h13 13 13 122439 296111 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 122439) < 296111)

private theorem chainW510k13h13_7 : ChainAt false policyW510k13h13 13 13 208429 0 1000000 :=
  ChainAt.split (mid:=296111) (ChainAt.cons partW510k13h13_8 (ChainAt.cons partW510k13h13_9 (ChainAt.cons partW510k13h13_10 (chainW510k13h13_11)))) (ChainAt.cons partW510k13h13_78 (ChainAt.cons partW510k13h13_79 (ChainAt.cons partW510k13h13_80 (chainW510k13h13_81))))

private theorem coverW510k13h13 : Covers false policyW510k13h13 13 13 :=
  ChainAt.cons partW510k13h13_0 (ChainAt.cons partW510k13h13_1 (ChainAt.cons partW510k13h13_2 (ChainAt.cons partW510k13h13_3 (ChainAt.cons partW510k13h13_4 (ChainAt.cons partW510k13h13_5 (ChainAt.cons partW510k13h13_6 (chainW510k13h13_7)))))))

theorem rangeW510k13h13 : Section false 510 518 13 13 :=
  section_of (N:=510) (M:=518) (k:=13) (H:=13) (p:=9664) (u:=95941) (P:=25799) coverW510k13h13 tollW510k13h13 gainW510k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
