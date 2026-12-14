module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k12h12 : Mid.Policy := ⟨500, 537, 37, 12, 9509, 94277, false⟩

private theorem gainW500k12h12 : WorstPoint.Gram.checkGain false 12 22980 500 38 = true := by
  decide +kernel

private theorem tollW500k12h12 : WorstPoint.crestToll policyW500k12h12 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k12h12_0 : entry false policyW500k12h12 12 12 254000 249172 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_1 : entry false policyW500k12h12 12 12 249172 245735 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_2 : entry false policyW500k12h12 12 12 245735 241335 2 1987869 0 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_3 : entry false policyW500k12h12 12 12 241335 236842 2 1970037 0 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_4 : entry false policyW500k12h12 12 12 236842 231840 2 1951659 0 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_5 : entry false policyW500k12h12 12 12 231840 227913 2 1930993 0 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_6 : entry false policyW500k12h12 12 12 227913 224727 2 1914611 0 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_7 : entry false policyW500k12h12 12 12 224727 221967 2 1901217 0 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_9 : entry false policyW500k12h12 12 12 221967 202997 2 1889537 0 332570 = true := by
  decide +kernel

private theorem partW500k12h12_10 : entry false policyW500k12h12 12 12 202997 194130 2 1807209 0 332570 = true := by
  decide +kernel

private theorem partW500k12h12_11 : entry false policyW500k12h12 12 12 194130 190775 2 1767409 0 332570 = true := by
  decide +kernel

private theorem partW500k12h12_12 : entry false policyW500k12h12 12 12 190775 189279 2 1752113 0 332570 = true := by
  decide +kernel

private theorem partW500k12h12_14 : entry false policyW500k12h12 12 12 189279 178051 2 1745251 0 166285 = true := by
  decide +kernel

private theorem partW500k12h12_15 : entry false policyW500k12h12 12 12 178051 168108 2 1692845 0 166285 = true := by
  decide +kernel

private theorem partW500k12h12_16 : entry false policyW500k12h12 12 12 168108 161634 2 1645041 0 166285 = true := by
  decide +kernel

private theorem partW500k12h12_17 : entry false policyW500k12h12 12 12 161634 157389 2 1613151 0 166285 = true := by
  decide +kernel

private theorem partW500k12h12_18 : entry false policyW500k12h12 12 12 157389 154661 2 1591893 0 166285 = true := by
  decide +kernel

private theorem partW500k12h12_19 : entry false policyW500k12h12 12 12 154661 152571 2 1578081 0 166285 = true := by
  decide +kernel

private theorem partW500k12h12_20 : entry false policyW500k12h12 12 12 152571 150724 2 1567415 0 166285 = true := by
  decide +kernel

private theorem partW500k12h12_22 : entry false policyW500k12h12 12 12 150724 140703 2 1557929 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_23 : entry false policyW500k12h12 12 12 140703 134608 2 1505417 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_24 : entry false policyW500k12h12 12 12 134608 130844 2 1472561 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_25 : entry false policyW500k12h12 12 12 130844 127990 2 1451897 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_26 : entry false policyW500k12h12 12 12 127990 125345 3 1436029 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_27 : entry false policyW500k12h12 12 12 125345 122347 3 1421165 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_28 : entry false policyW500k12h12 12 12 122347 115445 3 1404127 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_29 : entry false policyW500k12h12 12 12 115445 105861 3 1364089 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_30 : entry false policyW500k12h12 12 12 105861 96237 3 1306453 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_31 : entry false policyW500k12h12 12 12 96237 87383 3 1245885 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_32 : entry false policyW500k12h12 12 12 87383 80285 3 1187427 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_33 : entry false policyW500k12h12 12 12 80285 74892 3 1138387 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_34 : entry false policyW500k12h12 12 12 74892 71124 3 1099659 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_35 : entry false policyW500k12h12 12 12 71124 68329 3 1071765 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_36 : entry false policyW500k12h12 12 12 68329 66381 3 1050595 0 83142 = true := by
  decide +kernel

private theorem partW500k12h12_38 : entry false policyW500k12h12 12 12 66381 61157 3 1035583 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_39 : entry false policyW500k12h12 12 12 61157 56749 4 994199 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_40 : entry false policyW500k12h12 12 12 56749 52797 4 957883 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_41 : entry false policyW500k12h12 12 12 52797 49120 4 924105 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_42 : entry false policyW500k12h12 12 12 49120 45667 4 891523 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_43 : entry false policyW500k12h12 12 12 45667 42661 4 859795 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_44 : entry false policyW500k12h12 12 12 42661 39677 4 831183 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_45 : entry false policyW500k12h12 12 12 39677 36959 4 801765 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_46 : entry false policyW500k12h12 12 12 36959 34619 4 773991 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_47 : entry false policyW500k12h12 12 12 34619 32484 4 749249 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_48 : entry false policyW500k12h12 12 12 32484 30666 4 725935 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_49 : entry false policyW500k12h12 12 12 30666 29188 4 705471 0 41571 = true := by
  decide +kernel

private theorem partW500k12h12_51 : entry false policyW500k12h12 12 12 29188 25774 4 688381 0 20785 = true := by
  decide +kernel

private theorem partW500k12h12_52 : entry false policyW500k12h12 12 12 25774 22698 4 647173 0 20785 = true := by
  decide +kernel

private theorem partW500k12h12_53 : entry false policyW500k12h12 12 12 22698 20476 4 607637 0 20785 = true := by
  decide +kernel

private theorem partW500k12h12_54 : entry false policyW500k12h12 12 12 20476 18806 4 577379 0 20785 = true := by
  decide +kernel

private theorem partW500k12h12_56 : entry false policyW500k12h12 12 12 18806 16795 4 553541 0 10392 = true := by
  decide +kernel

private theorem partW500k12h12_58 : entry false policyW500k12h12 12 12 16795 14982 4 523385 0 5196 = true := by
  decide +kernel

private theorem partW500k12h12_59 : entry false policyW500k12h12 12 12 14982 13757 4 494605 0 5196 = true := by
  decide +kernel

private theorem partW500k12h12_60 : entry false policyW500k12h12 12 12 13757 12166 3 1100041574202 0 5196 = true := by
  decide +kernel

private theorem partW500k12h12_61 : entry false policyW500k12h12 12 12 12166 7087 3 1108187554386 0 5196 = true := by
  decide +kernel

private theorem partW500k12h12_62 : entry false policyW500k12h12 12 12 7087 0 2 1184961526698 0 5196 = true := by
  decide +kernel

private theorem partW500k12h12_63 : entry false policyW500k12h12 12 12 16795 14654 4 492111 5196 10392 = true := by
  decide +kernel

private theorem partW500k12h12_64 : entry false policyW500k12h12 12 12 14654 12778 3 1074299529014 5196 10392 = true := by
  decide +kernel

private theorem partW500k12h12_65 : entry false policyW500k12h12 12 12 12778 6697 3 1083837502946 5196 10392 = true := by
  decide +kernel

private theorem partW500k12h12_66 : entry false policyW500k12h12 12 12 6697 0 2 271698 5196 10392 = true := by
  decide +kernel

private theorem chainW500k12h12_57 : ChainAt false policyW500k12h12 12 12 16795 0 10392 :=
  ChainAt.split (mid:=5196) (ChainAt.cons partW500k12h12_58 (ChainAt.cons partW500k12h12_59 (ChainAt.cons partW500k12h12_60 (ChainAt.cons partW500k12h12_61 (ChainAt.endAt partW500k12h12_62))))) (ChainAt.cons partW500k12h12_63 (ChainAt.cons partW500k12h12_64 (ChainAt.cons partW500k12h12_65 (ChainAt.endAt partW500k12h12_66))))

private theorem partW500k12h12_67 : entry false policyW500k12h12 12 12 18806 16213 4 492897 10392 20785 = true := by
  decide +kernel

private theorem partW500k12h12_68 : entry false policyW500k12h12 12 12 16213 14395 4 446147 10392 20785 = true := by
  decide +kernel

private theorem partW500k12h12_69 : entry false policyW500k12h12 12 12 14395 11964 3 1054509464502 10392 20785 = true := by
  decide +kernel

private theorem partW500k12h12_70 : entry false policyW500k12h12 12 12 11964 3617 3 355512 10392 20785 = true := by
  decide +kernel

private theorem chainW500k12h12_71 : ChainAt false policyW500k12h12 12 12 3617 10392 20785 :=
  ChainAt.close (by decide +kernel : min 20785 (Maple.exteriorCost 3617) < 10392)

private theorem chainW500k12h12_55 : ChainAt false policyW500k12h12 12 12 18806 0 20785 :=
  ChainAt.split (mid:=10392) (ChainAt.cons partW500k12h12_56 (chainW500k12h12_57)) (ChainAt.cons partW500k12h12_67 (ChainAt.cons partW500k12h12_68 (ChainAt.cons partW500k12h12_69 (ChainAt.cons partW500k12h12_70 (chainW500k12h12_71)))))

private theorem partW500k12h12_72 : entry false policyW500k12h12 12 12 29188 23319 4 596533 20785 41571 = true := by
  decide +kernel

private theorem partW500k12h12_73 : entry false policyW500k12h12 12 12 23319 18387 4 503247 20785 41571 = true := by
  decide +kernel

private theorem partW500k12h12_74 : entry false policyW500k12h12 12 12 18387 14185 4 406627 20785 41571 = true := by
  decide +kernel

private theorem partW500k12h12_75 : entry false policyW500k12h12 12 12 14185 4030 3 296388 20785 41571 = true := by
  decide +kernel

private theorem chainW500k12h12_76 : ChainAt false policyW500k12h12 12 12 4030 20785 41571 :=
  ChainAt.close (by decide +kernel : min 41571 (Maple.exteriorCost 4030) < 20785)

private theorem chainW500k12h12_50 : ChainAt false policyW500k12h12 12 12 29188 0 41571 :=
  ChainAt.split (mid:=20785) (ChainAt.cons partW500k12h12_51 (ChainAt.cons partW500k12h12_52 (ChainAt.cons partW500k12h12_53 (ChainAt.cons partW500k12h12_54 (chainW500k12h12_55))))) (ChainAt.cons partW500k12h12_72 (ChainAt.cons partW500k12h12_73 (ChainAt.cons partW500k12h12_74 (ChainAt.cons partW500k12h12_75 (chainW500k12h12_76)))))

private theorem chainW500k12h12_41 : ChainAt false policyW500k12h12 12 12 52797 0 41571 :=
  ChainAt.cons partW500k12h12_41 (ChainAt.cons partW500k12h12_42 (ChainAt.cons partW500k12h12_43 (ChainAt.cons partW500k12h12_44 (ChainAt.cons partW500k12h12_45 (ChainAt.cons partW500k12h12_46 (ChainAt.cons partW500k12h12_47 (ChainAt.cons partW500k12h12_48 (ChainAt.cons partW500k12h12_49 (chainW500k12h12_50)))))))))

private theorem partW500k12h12_77 : entry false policyW500k12h12 12 12 66381 59409 3 946305 41571 83142 = true := by
  decide +kernel

private theorem partW500k12h12_78 : entry false policyW500k12h12 12 12 59409 53241 4 878643 41571 83142 = true := by
  decide +kernel

private theorem partW500k12h12_79 : entry false policyW500k12h12 12 12 53241 46947 4 813541 41571 83142 = true := by
  decide +kernel

private theorem partW500k12h12_80 : entry false policyW500k12h12 12 12 46947 40886 4 740445 41571 83142 = true := by
  decide +kernel

private theorem partW500k12h12_81 : entry false policyW500k12h12 12 12 40886 35339 4 661311 41571 83142 = true := by
  decide +kernel

private theorem partW500k12h12_82 : entry false policyW500k12h12 12 12 35339 28351 4 577805 41571 83142 = true := by
  decide +kernel

private theorem partW500k12h12_83 : entry false policyW500k12h12 12 12 28351 19242 4 445859 41571 83142 = true := by
  decide +kernel

private theorem chainW500k12h12_84 : ChainAt false policyW500k12h12 12 12 19242 41571 83142 :=
  ChainAt.close (by decide +kernel : min 83142 (Maple.exteriorCost 19242) < 41571)

private theorem chainW500k12h12_80 : ChainAt false policyW500k12h12 12 12 46947 41571 83142 :=
  ChainAt.cons partW500k12h12_80 (ChainAt.cons partW500k12h12_81 (ChainAt.cons partW500k12h12_82 (ChainAt.cons partW500k12h12_83 (chainW500k12h12_84))))

private theorem chainW500k12h12_37 : ChainAt false policyW500k12h12 12 12 66381 0 83142 :=
  ChainAt.split (mid:=41571) (ChainAt.cons partW500k12h12_38 (ChainAt.cons partW500k12h12_39 (ChainAt.cons partW500k12h12_40 (chainW500k12h12_41)))) (ChainAt.cons partW500k12h12_77 (ChainAt.cons partW500k12h12_78 (ChainAt.cons partW500k12h12_79 (chainW500k12h12_80))))

private theorem chainW500k12h12_27 : ChainAt false policyW500k12h12 12 12 125345 0 83142 :=
  ChainAt.cons partW500k12h12_27 (ChainAt.cons partW500k12h12_28 (ChainAt.cons partW500k12h12_29 (ChainAt.cons partW500k12h12_30 (ChainAt.cons partW500k12h12_31 (ChainAt.cons partW500k12h12_32 (ChainAt.cons partW500k12h12_33 (ChainAt.cons partW500k12h12_34 (ChainAt.cons partW500k12h12_35 (ChainAt.cons partW500k12h12_36 (chainW500k12h12_37))))))))))

private theorem partW500k12h12_85 : entry false policyW500k12h12 12 12 150724 139906 2 1503239 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_86 : entry false policyW500k12h12 12 12 139906 126814 3 1436597 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_87 : entry false policyW500k12h12 12 12 126814 112651 3 1350921 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_88 : entry false policyW500k12h12 12 12 112651 98533 3 1250605 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_89 : entry false policyW500k12h12 12 12 98533 85797 3 1140327 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_90 : entry false policyW500k12h12 12 12 85797 76145 3 1028763 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_91 : entry false policyW500k12h12 12 12 76145 69195 3 933411 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_92 : entry false policyW500k12h12 12 12 69195 62857 3 856585 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_93 : entry false policyW500k12h12 12 12 62857 55666 4 778103 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_94 : entry false policyW500k12h12 12 12 55666 44578 4 674447 83142 166285 = true := by
  decide +kernel

private theorem partW500k12h12_95 : entry false policyW500k12h12 12 12 44578 28184 4 446535 83142 166285 = true := by
  decide +kernel

private theorem chainW500k12h12_96 : ChainAt false policyW500k12h12 12 12 28184 83142 166285 :=
  ChainAt.close (by decide +kernel : min 166285 (Maple.exteriorCost 28184) < 83142)

private theorem chainW500k12h12_90 : ChainAt false policyW500k12h12 12 12 85797 83142 166285 :=
  ChainAt.cons partW500k12h12_90 (ChainAt.cons partW500k12h12_91 (ChainAt.cons partW500k12h12_92 (ChainAt.cons partW500k12h12_93 (ChainAt.cons partW500k12h12_94 (ChainAt.cons partW500k12h12_95 (chainW500k12h12_96))))))

private theorem chainW500k12h12_21 : ChainAt false policyW500k12h12 12 12 150724 0 166285 :=
  ChainAt.split (mid:=83142) (ChainAt.cons partW500k12h12_22 (ChainAt.cons partW500k12h12_23 (ChainAt.cons partW500k12h12_24 (ChainAt.cons partW500k12h12_25 (ChainAt.cons partW500k12h12_26 (chainW500k12h12_27)))))) (ChainAt.cons partW500k12h12_85 (ChainAt.cons partW500k12h12_86 (ChainAt.cons partW500k12h12_87 (ChainAt.cons partW500k12h12_88 (ChainAt.cons partW500k12h12_89 (chainW500k12h12_90))))))

private theorem partW500k12h12_97 : entry false policyW500k12h12 12 12 189279 176790 2 1682483 166285 332570 = true := by
  decide +kernel

private theorem partW500k12h12_98 : entry false policyW500k12h12 12 12 176790 165811 2 1606021 166285 332570 = true := by
  decide +kernel

private theorem partW500k12h12_99 : entry false policyW500k12h12 12 12 165811 157508 2 1534777 166285 332570 = true := by
  decide +kernel

private theorem partW500k12h12_100 : entry false policyW500k12h12 12 12 157508 145876 2 1477945 166285 332570 = true := by
  decide +kernel

private theorem partW500k12h12_101 : entry false policyW500k12h12 12 12 145876 135874 3 1393195 166285 332570 = true := by
  decide +kernel

private theorem partW500k12h12_102 : entry false policyW500k12h12 12 12 135874 125065 3 1314459 166285 332570 = true := by
  decide +kernel

private theorem partW500k12h12_103 : entry false policyW500k12h12 12 12 125065 111083 3 1221519 166285 332570 = true := by
  decide +kernel

private theorem partW500k12h12_104 : entry false policyW500k12h12 12 12 111083 93924 3 1084333 166285 332570 = true := by
  decide +kernel

private theorem partW500k12h12_105 : entry false policyW500k12h12 12 12 93924 75164 3 869649 166285 332570 = true := by
  decide +kernel

private theorem chainW500k12h12_106 : ChainAt false policyW500k12h12 12 12 75164 166285 332570 :=
  ChainAt.close (by decide +kernel : min 332570 (Maple.exteriorCost 75164) < 166285)

private theorem chainW500k12h12_13 : ChainAt false policyW500k12h12 12 12 189279 0 332570 :=
  ChainAt.split (mid:=166285) (ChainAt.cons partW500k12h12_14 (ChainAt.cons partW500k12h12_15 (ChainAt.cons partW500k12h12_16 (ChainAt.cons partW500k12h12_17 (ChainAt.cons partW500k12h12_18 (ChainAt.cons partW500k12h12_19 (ChainAt.cons partW500k12h12_20 (chainW500k12h12_21)))))))) (ChainAt.cons partW500k12h12_97 (ChainAt.cons partW500k12h12_98 (ChainAt.cons partW500k12h12_99 (ChainAt.cons partW500k12h12_100 (ChainAt.cons partW500k12h12_101 (ChainAt.cons partW500k12h12_102 (ChainAt.cons partW500k12h12_103 (ChainAt.cons partW500k12h12_104 (ChainAt.cons partW500k12h12_105 (chainW500k12h12_106))))))))))

private theorem partW500k12h12_107 : entry false policyW500k12h12 12 12 221967 193001 2 1824839 332570 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_108 : entry false policyW500k12h12 12 12 193001 171638 2 1602809 332570 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_109 : entry false policyW500k12h12 12 12 171638 144013 2 1396819 332570 1000000 = true := by
  decide +kernel

private theorem partW500k12h12_110 : entry false policyW500k12h12 12 12 144013 102872 3 963501 332570 1000000 = true := by
  decide +kernel

private theorem chainW500k12h12_111 : ChainAt false policyW500k12h12 12 12 102872 332570 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 102872) < 332570)

private theorem chainW500k12h12_8 : ChainAt false policyW500k12h12 12 12 221967 0 1000000 :=
  ChainAt.split (mid:=332570) (ChainAt.cons partW500k12h12_9 (ChainAt.cons partW500k12h12_10 (ChainAt.cons partW500k12h12_11 (ChainAt.cons partW500k12h12_12 (chainW500k12h12_13))))) (ChainAt.cons partW500k12h12_107 (ChainAt.cons partW500k12h12_108 (ChainAt.cons partW500k12h12_109 (ChainAt.cons partW500k12h12_110 (chainW500k12h12_111)))))

private theorem coverW500k12h12 : Covers false policyW500k12h12 12 12 :=
  ChainAt.cons partW500k12h12_0 (ChainAt.cons partW500k12h12_1 (ChainAt.cons partW500k12h12_2 (ChainAt.cons partW500k12h12_3 (ChainAt.cons partW500k12h12_4 (ChainAt.cons partW500k12h12_5 (ChainAt.cons partW500k12h12_6 (ChainAt.cons partW500k12h12_7 (chainW500k12h12_8))))))))

theorem rangeW500k12h12 : Section false 500 537 12 12 :=
  section_of (N:=500) (M:=537) (k:=12) (H:=12) (p:=9509) (u:=94277) (P:=22980) coverW500k12h12 tollW500k12h12 gainW500k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
