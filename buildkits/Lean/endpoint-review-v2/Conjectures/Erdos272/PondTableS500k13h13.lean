module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k13h13 : Mid.Policy := ⟨500, 537, 37, 13, 10683, 97782, false⟩

private theorem gainS500k13h13 : WorstPoint.Gram.checkGain true 13 30509 500 38 = true := by
  decide +kernel

private theorem tollS500k13h13 : WorstPoint.crestToll policyS500k13h13 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k13h13_0 : entry true policyS500k13h13 13 13 254000 245458 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partS500k13h13_1 : entry true policyS500k13h13 13 13 245458 238753 2 1986751 0 1000000 = true := by
  decide +kernel

private theorem partS500k13h13_2 : entry true policyS500k13h13 13 13 238753 232590 2 1959497 0 1000000 = true := by
  decide +kernel

private theorem partS500k13h13_3 : entry true policyS500k13h13 13 13 232590 227413 2 1934105 0 1000000 = true := by
  decide +kernel

private theorem partS500k13h13_4 : entry true policyS500k13h13 13 13 227413 224001 2 1912515 0 1000000 = true := by
  decide +kernel

private theorem partS500k13h13_5 : entry true policyS500k13h13 13 13 224001 221607 2 1898151 0 1000000 = true := by
  decide +kernel

private theorem partS500k13h13_7 : entry true policyS500k13h13 13 13 221607 206063 2 1888009 0 331498 = true := by
  decide +kernel

private theorem partS500k13h13_8 : entry true policyS500k13h13 13 13 206063 197458 3 1820769 0 331498 = true := by
  decide +kernel

private theorem partS500k13h13_9 : entry true policyS500k13h13 13 13 197458 193240 3 1782451 0 331498 = true := by
  decide +kernel

private theorem partS500k13h13_10 : entry true policyS500k13h13 13 13 193240 191779 3 1763365 0 331498 = true := by
  decide +kernel

private theorem partS500k13h13_11 : entry true policyS500k13h13 13 13 191779 190237 3 1756705 0 331498 = true := by
  decide +kernel

private theorem partS500k13h13_13 : entry true policyS500k13h13 13 13 190237 177532 3 1749649 0 165749 = true := by
  decide +kernel

private theorem partS500k13h13_14 : entry true policyS500k13h13 13 13 177532 166189 3 1690383 0 165749 = true := by
  decide +kernel

private theorem partS500k13h13_15 : entry true policyS500k13h13 13 13 166189 157143 3 1635653 0 165749 = true := by
  decide +kernel

private theorem partS500k13h13_16 : entry true policyS500k13h13 13 13 157143 150155 3 1590653 0 165749 = true := by
  decide +kernel

private theorem partS500k13h13_17 : entry true policyS500k13h13 13 13 150155 145631 3 1554995 0 165749 = true := by
  decide +kernel

private theorem partS500k13h13_18 : entry true policyS500k13h13 13 13 145631 142082 3 1531467 0 165749 = true := by
  decide +kernel

private theorem partS500k13h13_19 : entry true policyS500k13h13 13 13 142082 139324 3 1512753 0 165749 = true := by
  decide +kernel

private theorem partS500k13h13_20 : entry true policyS500k13h13 13 13 139324 137587 3 1498047 0 165749 = true := by
  decide +kernel

private theorem partS500k13h13_22 : entry true policyS500k13h13 13 13 137587 123864 3 1488711 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_23 : entry true policyS500k13h13 13 13 123864 111112 3 1412775 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_24 : entry true policyS500k13h13 13 13 111112 96867 4 1338341 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_25 : entry true policyS500k13h13 13 13 96867 82906 4 1249941 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_26 : entry true policyS500k13h13 13 13 82906 72125 4 1156739 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_27 : entry true policyS500k13h13 13 13 72125 64644 4 1079245 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_28 : entry true policyS500k13h13 13 13 64644 58925 4 1022009 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_29 : entry true policyS500k13h13 13 13 58925 54816 4 975981 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_30 : entry true policyS500k13h13 13 13 54816 52035 4 941515 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_31 : entry true policyS500k13h13 13 13 52035 50456 4 917449 0 82874 = true := by
  decide +kernel

private theorem partS500k13h13_33 : entry true policyS500k13h13 13 13 50456 45474 4 903499 0 41437 = true := by
  decide +kernel

private theorem partS500k13h13_34 : entry true policyS500k13h13 13 13 45474 42229 4 857987 0 41437 = true := by
  decide +kernel

private theorem partS500k13h13_35 : entry true policyS500k13h13 13 13 42229 40202 4 826989 0 41437 = true := by
  decide +kernel

private theorem partS500k13h13_37 : entry true policyS500k13h13 13 13 40202 37208 4 807019 0 20718 = true := by
  decide +kernel

private theorem partS500k13h13_38 : entry true policyS500k13h13 13 13 37208 35265 4 776577 0 20718 = true := by
  decide +kernel

private theorem partS500k13h13_40 : entry true policyS500k13h13 13 13 35265 33342 4 756161 0 10359 = true := by
  decide +kernel

private theorem partS500k13h13_42 : entry true policyS500k13h13 13 13 33342 30567 4 936073671464 0 5179 = true := by
  decide +kernel

private theorem partS500k13h13_43 : entry true policyS500k13h13 13 13 30567 24904 4 948949653286 0 5179 = true := by
  decide +kernel

private theorem partS500k13h13_44 : entry true policyS500k13h13 13 13 24904 13184 4 975529611770 0 5179 = true := by
  decide +kernel

private theorem partS500k13h13_45 : entry true policyS500k13h13 13 13 13184 0 2 1140045604332 0 5179 = true := by
  decide +kernel

private theorem partS500k13h13_46 : entry true policyS500k13h13 13 13 33342 30279 4 915643632534 5179 10359 = true := by
  decide +kernel

private theorem partS500k13h13_47 : entry true policyS500k13h13 13 13 30279 24017 4 929807610852 5179 10359 = true := by
  decide +kernel

private theorem partS500k13h13_48 : entry true policyS500k13h13 13 13 24017 10910 4 959129560104 5179 10359 = true := by
  decide +kernel

private theorem partS500k13h13_49 : entry true policyS500k13h13 13 13 10910 0 2 1130641511014 5179 10359 = true := by
  decide +kernel

private theorem chainS500k13h13_41 : ChainAt true policyS500k13h13 13 13 33342 0 10359 :=
  ChainAt.split (mid:=5179) (ChainAt.cons partS500k13h13_42 (ChainAt.cons partS500k13h13_43 (ChainAt.cons partS500k13h13_44 (ChainAt.endAt partS500k13h13_45)))) (ChainAt.cons partS500k13h13_46 (ChainAt.cons partS500k13h13_47 (ChainAt.cons partS500k13h13_48 (ChainAt.endAt partS500k13h13_49))))

private theorem partS500k13h13_50 : entry true policyS500k13h13 13 13 35265 33149 4 719837 10359 20718 = true := by
  decide +kernel

private theorem partS500k13h13_51 : entry true policyS500k13h13 13 13 33149 31190 4 896153591156 10359 20718 = true := by
  decide +kernel

private theorem partS500k13h13_52 : entry true policyS500k13h13 13 13 31190 27282 4 905167576328 10359 20718 = true := by
  decide +kernel

private theorem partS500k13h13_53 : entry true policyS500k13h13 13 13 27282 19212 4 923293544048 10359 20718 = true := by
  decide +kernel

private theorem partS500k13h13_54 : entry true policyS500k13h13 13 13 19212 2235 4 961343461350 10359 20718 = true := by
  decide +kernel

private theorem chainS500k13h13_55 : ChainAt true policyS500k13h13 13 13 2235 10359 20718 :=
  ChainAt.close (by decide +kernel : min 20718 (Maple.exteriorCost 2235) < 10359)

private theorem chainS500k13h13_51 : ChainAt true policyS500k13h13 13 13 33149 10359 20718 :=
  ChainAt.cons partS500k13h13_51 (ChainAt.cons partS500k13h13_52 (ChainAt.cons partS500k13h13_53 (ChainAt.cons partS500k13h13_54 (chainS500k13h13_55))))

private theorem chainS500k13h13_39 : ChainAt true policyS500k13h13 13 13 35265 0 20718 :=
  ChainAt.split (mid:=10359) (ChainAt.cons partS500k13h13_40 (chainS500k13h13_41)) (ChainAt.cons partS500k13h13_50 (chainS500k13h13_51))

private theorem partS500k13h13_56 : entry true policyS500k13h13 13 13 40202 35973 4 738685 20718 41437 = true := by
  decide +kernel

private theorem partS500k13h13_57 : entry true policyS500k13h13 13 13 35973 33201 4 687953 20718 41437 = true := by
  decide +kernel

private theorem partS500k13h13_58 : entry true policyS500k13h13 13 13 33201 31426 4 652399 20718 41437 = true := by
  decide +kernel

private theorem partS500k13h13_59 : entry true policyS500k13h13 13 13 31426 29658 4 863443491934 20718 41437 = true := by
  decide +kernel

private theorem partS500k13h13_60 : entry true policyS500k13h13 13 13 29658 26040 4 871553475216 20718 41437 = true := by
  decide +kernel

private theorem partS500k13h13_61 : entry true policyS500k13h13 13 13 26040 18807 4 888269437312 20718 41437 = true := by
  decide +kernel

private theorem partS500k13h13_62 : entry true policyS500k13h13 13 13 18807 148 4 416416 20718 41437 = true := by
  decide +kernel

private theorem chainS500k13h13_63 : ChainAt true policyS500k13h13 13 13 148 20718 41437 :=
  ChainAt.close (by decide +kernel : min 41437 (Maple.exteriorCost 148) < 20718)

private theorem chainS500k13h13_60 : ChainAt true policyS500k13h13 13 13 29658 20718 41437 :=
  ChainAt.cons partS500k13h13_60 (ChainAt.cons partS500k13h13_61 (ChainAt.cons partS500k13h13_62 (chainS500k13h13_63)))

private theorem chainS500k13h13_36 : ChainAt true policyS500k13h13 13 13 40202 0 41437 :=
  ChainAt.split (mid:=20718) (ChainAt.cons partS500k13h13_37 (ChainAt.cons partS500k13h13_38 (chainS500k13h13_39))) (ChainAt.cons partS500k13h13_56 (ChainAt.cons partS500k13h13_57 (ChainAt.cons partS500k13h13_58 (ChainAt.cons partS500k13h13_59 (chainS500k13h13_60)))))

private theorem partS500k13h13_64 : entry true policyS500k13h13 13 13 50456 42981 4 782619 41437 82874 = true := by
  decide +kernel

private theorem partS500k13h13_65 : entry true policyS500k13h13 13 13 42981 38435 4 690427 41437 82874 = true := by
  decide +kernel

private theorem partS500k13h13_66 : entry true policyS500k13h13 13 13 38435 35315 4 626701 41437 82874 = true := by
  decide +kernel

private theorem partS500k13h13_67 : entry true policyS500k13h13 13 13 35315 32129 4 578195 41437 82874 = true := by
  decide +kernel

private theorem partS500k13h13_68 : entry true policyS500k13h13 13 13 32129 29010 4 523119 41437 82874 = true := by
  decide +kernel

private theorem partS500k13h13_69 : entry true policyS500k13h13 13 13 29010 20659 4 461414 41437 82874 = true := by
  decide +kernel

private theorem partS500k13h13_70 : entry true policyS500k13h13 13 13 20659 0 3 882417047208 41437 82874 = true := by
  decide +kernel

private theorem chainS500k13h13_32 : ChainAt true policyS500k13h13 13 13 50456 0 82874 :=
  ChainAt.split (mid:=41437) (ChainAt.cons partS500k13h13_33 (ChainAt.cons partS500k13h13_34 (ChainAt.cons partS500k13h13_35 (chainS500k13h13_36)))) (ChainAt.cons partS500k13h13_64 (ChainAt.cons partS500k13h13_65 (ChainAt.cons partS500k13h13_66 (ChainAt.cons partS500k13h13_67 (ChainAt.cons partS500k13h13_68 (ChainAt.cons partS500k13h13_69 (ChainAt.endAt partS500k13h13_70)))))))

private theorem chainS500k13h13_27 : ChainAt true policyS500k13h13 13 13 72125 0 82874 :=
  ChainAt.cons partS500k13h13_27 (ChainAt.cons partS500k13h13_28 (ChainAt.cons partS500k13h13_29 (ChainAt.cons partS500k13h13_30 (ChainAt.cons partS500k13h13_31 (chainS500k13h13_32)))))

private theorem partS500k13h13_71 : entry true policyS500k13h13 13 13 137587 115073 3 1422099 82874 165749 = true := by
  decide +kernel

private theorem partS500k13h13_72 : entry true policyS500k13h13 13 13 115073 96944 4 1268771 82874 165749 = true := by
  decide +kernel

private theorem partS500k13h13_73 : entry true policyS500k13h13 13 13 96944 80126 4 1127611 82874 165749 = true := by
  decide +kernel

private theorem partS500k13h13_74 : entry true policyS500k13h13 13 13 80126 66418 4 974799 82874 165749 = true := by
  decide +kernel

private theorem partS500k13h13_75 : entry true policyS500k13h13 13 13 66418 53736 4 824331 82874 165749 = true := by
  decide +kernel

private theorem partS500k13h13_76 : entry true policyS500k13h13 13 13 53736 41716 4 644307 82874 165749 = true := by
  decide +kernel

private theorem partS500k13h13_77 : entry true policyS500k13h13 13 13 41716 28295 5 349457 82874 165749 = true := by
  decide +kernel

private theorem chainS500k13h13_78 : ChainAt true policyS500k13h13 13 13 28295 82874 165749 :=
  ChainAt.close (by decide +kernel : min 165749 (Maple.exteriorCost 28295) < 82874)

private theorem chainS500k13h13_76 : ChainAt true policyS500k13h13 13 13 53736 82874 165749 :=
  ChainAt.cons partS500k13h13_76 (ChainAt.cons partS500k13h13_77 (chainS500k13h13_78))

private theorem chainS500k13h13_21 : ChainAt true policyS500k13h13 13 13 137587 0 165749 :=
  ChainAt.split (mid:=82874) (ChainAt.cons partS500k13h13_22 (ChainAt.cons partS500k13h13_23 (ChainAt.cons partS500k13h13_24 (ChainAt.cons partS500k13h13_25 (ChainAt.cons partS500k13h13_26 (chainS500k13h13_27)))))) (ChainAt.cons partS500k13h13_71 (ChainAt.cons partS500k13h13_72 (ChainAt.cons partS500k13h13_73 (ChainAt.cons partS500k13h13_74 (ChainAt.cons partS500k13h13_75 (chainS500k13h13_76))))))

private theorem chainS500k13h13_13 : ChainAt true policyS500k13h13 13 13 190237 0 165749 :=
  ChainAt.cons partS500k13h13_13 (ChainAt.cons partS500k13h13_14 (ChainAt.cons partS500k13h13_15 (ChainAt.cons partS500k13h13_16 (ChainAt.cons partS500k13h13_17 (ChainAt.cons partS500k13h13_18 (ChainAt.cons partS500k13h13_19 (ChainAt.cons partS500k13h13_20 (chainS500k13h13_21))))))))

private theorem partS500k13h13_79 : entry true policyS500k13h13 13 13 190237 170837 3 1688421 165749 331498 = true := by
  decide +kernel

private theorem partS500k13h13_80 : entry true policyS500k13h13 13 13 170837 153508 3 1568283 165749 331498 = true := by
  decide +kernel

private theorem partS500k13h13_81 : entry true policyS500k13h13 13 13 153508 132276 3 1450065 165749 331498 = true := by
  decide +kernel

private theorem partS500k13h13_82 : entry true policyS500k13h13 13 13 132276 112864 3 1285349 165749 331498 = true := by
  decide +kernel

private theorem partS500k13h13_83 : entry true policyS500k13h13 13 13 112864 92068 4 1104435 165749 331498 = true := by
  decide +kernel

private theorem partS500k13h13_84 : entry true policyS500k13h13 13 13 92068 66681 4 843439 165749 331498 = true := by
  decide +kernel

private theorem chainS500k13h13_85 : ChainAt true policyS500k13h13 13 13 66681 165749 331498 :=
  ChainAt.close (by decide +kernel : min 331498 (Maple.exteriorCost 66681) < 165749)

private theorem chainS500k13h13_79 : ChainAt true policyS500k13h13 13 13 190237 165749 331498 :=
  ChainAt.cons partS500k13h13_79 (ChainAt.cons partS500k13h13_80 (ChainAt.cons partS500k13h13_81 (ChainAt.cons partS500k13h13_82 (ChainAt.cons partS500k13h13_83 (ChainAt.cons partS500k13h13_84 (chainS500k13h13_85))))))

private theorem chainS500k13h13_12 : ChainAt true policyS500k13h13 13 13 190237 0 331498 :=
  ChainAt.split (mid:=165749) (chainS500k13h13_13) (chainS500k13h13_79)

private theorem partS500k13h13_86 : entry true policyS500k13h13 13 13 221607 188534 3 1822681 331498 1000000 = true := by
  decide +kernel

private theorem partS500k13h13_87 : entry true policyS500k13h13 13 13 188534 156832 3 1564727 331498 1000000 = true := by
  decide +kernel

private theorem partS500k13h13_88 : entry true policyS500k13h13 13 13 156832 117461 3 1212875 331498 1000000 = true := by
  decide +kernel

private theorem chainS500k13h13_89 : ChainAt true policyS500k13h13 13 13 117461 331498 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 117461) < 331498)

private theorem chainS500k13h13_6 : ChainAt true policyS500k13h13 13 13 221607 0 1000000 :=
  ChainAt.split (mid:=331498) (ChainAt.cons partS500k13h13_7 (ChainAt.cons partS500k13h13_8 (ChainAt.cons partS500k13h13_9 (ChainAt.cons partS500k13h13_10 (ChainAt.cons partS500k13h13_11 (chainS500k13h13_12)))))) (ChainAt.cons partS500k13h13_86 (ChainAt.cons partS500k13h13_87 (ChainAt.cons partS500k13h13_88 (chainS500k13h13_89))))

private theorem coverS500k13h13 : Covers true policyS500k13h13 13 13 :=
  ChainAt.cons partS500k13h13_0 (ChainAt.cons partS500k13h13_1 (ChainAt.cons partS500k13h13_2 (ChainAt.cons partS500k13h13_3 (ChainAt.cons partS500k13h13_4 (ChainAt.cons partS500k13h13_5 (chainS500k13h13_6))))))

theorem rangeS500k13h13 : Section true 500 537 13 13 :=
  section_of (N:=500) (M:=537) (k:=13) (H:=13) (p:=10683) (u:=97782) (P:=30509) coverS500k13h13 tollS500k13h13 gainS500k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
