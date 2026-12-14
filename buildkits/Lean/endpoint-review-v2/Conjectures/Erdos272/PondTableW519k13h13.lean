module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 519 to 537, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW519k13h13 : Mid.Policy := ⟨519, 537, 37, 13, 9671, 95522, false⟩

private theorem gainW519k13h13 : WorstPoint.Gram.checkGain false 13 25655 519 19 = true := by
  decide +kernel

private theorem tollW519k13h13 : WorstPoint.crestToll policyW519k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW519k13h13_0 : entry false policyW519k13h13 13 13 254000 240119 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_1 : entry false policyW519k13h13 13 13 240119 227488 2 1965079 0 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_2 : entry false policyW519k13h13 13 13 227488 217991 2 1912831 0 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_3 : entry false policyW519k13h13 13 13 217991 211171 2 1872583 0 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_4 : entry false policyW519k13h13 13 13 211171 206671 2 1843135 0 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_5 : entry false policyW519k13h13 13 13 206671 204082 2 1823445 0 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_6 : entry false policyW519k13h13 13 13 204082 202227 2 1812019 0 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_8 : entry false policyW519k13h13 13 13 202227 188528 2 1803789 0 281430 = true := by
  decide +kernel

private theorem partW519k13h13_9 : entry false policyW519k13h13 13 13 188528 182863 2 1741795 0 281430 = true := by
  decide +kernel

private theorem partW519k13h13_10 : entry false policyW519k13h13 13 13 182863 176072 2 1715501 0 281430 = true := by
  decide +kernel

private theorem partW519k13h13_11 : entry false policyW519k13h13 13 13 176072 172239 2 1683439 0 281430 = true := by
  decide +kernel

private theorem partW519k13h13_12 : entry false policyW519k13h13 13 13 172239 170281 2 1665069 0 281430 = true := by
  decide +kernel

private theorem partW519k13h13_13 : entry false policyW519k13h13 13 13 170281 168722 2 1655607 0 281430 = true := by
  decide +kernel

private theorem partW519k13h13_15 : entry false policyW519k13h13 13 13 168722 156431 3 1648033 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_16 : entry false policyW519k13h13 13 13 156431 146793 3 1587057 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_17 : entry false policyW519k13h13 13 13 146793 138273 3 1537545 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_18 : entry false policyW519k13h13 13 13 138273 132685 3 1492405 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_19 : entry false policyW519k13h13 13 13 132685 127571 3 1462041 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_20 : entry false policyW519k13h13 13 13 127571 123347 3 1433685 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_21 : entry false policyW519k13h13 13 13 123347 113522 3 1409833 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_22 : entry false policyW519k13h13 13 13 113522 102655 3 1352723 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_23 : entry false policyW519k13h13 13 13 102655 93084 3 1286595 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_24 : entry false policyW519k13h13 13 13 93084 86277 3 1225389 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_25 : entry false policyW519k13h13 13 13 86277 82161 3 1179919 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_26 : entry false policyW519k13h13 13 13 82161 79485 3 1151551 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_27 : entry false policyW519k13h13 13 13 79485 77630 4 1132725 0 140715 = true := by
  decide +kernel

private theorem partW519k13h13_29 : entry false policyW519k13h13 13 13 77630 67372 4 1119489 0 70357 = true := by
  decide +kernel

private theorem partW519k13h13_30 : entry false policyW519k13h13 13 13 67372 59247 4 1043247 0 70357 = true := by
  decide +kernel

private theorem partW519k13h13_31 : entry false policyW519k13h13 13 13 59247 52616 4 978631 0 70357 = true := by
  decide +kernel

private theorem partW519k13h13_32 : entry false policyW519k13h13 13 13 52616 47768 4 922529 0 70357 = true := by
  decide +kernel

private theorem partW519k13h13_33 : entry false policyW519k13h13 13 13 47768 44190 4 879237 0 70357 = true := by
  decide +kernel

private theorem partW519k13h13_34 : entry false policyW519k13h13 13 13 44190 41670 4 845859 0 70357 = true := by
  decide +kernel

private theorem partW519k13h13_35 : entry false policyW519k13h13 13 13 41670 39930 4 821531 0 70357 = true := by
  decide +kernel

private theorem partW519k13h13_37 : entry false policyW519k13h13 13 13 39930 35018 4 804301 0 35178 = true := by
  decide +kernel

private theorem partW519k13h13_38 : entry false policyW519k13h13 13 13 35018 31268 4 753525 0 35178 = true := by
  decide +kernel

private theorem partW519k13h13_39 : entry false policyW519k13h13 13 13 31268 28850 4 712313 0 35178 = true := by
  decide +kernel

private theorem partW519k13h13_40 : entry false policyW519k13h13 13 13 28850 27189 4 684413 0 35178 = true := by
  decide +kernel

private theorem partW519k13h13_42 : entry false policyW519k13h13 13 13 27189 24723 4 664565 0 17589 = true := by
  decide +kernel

private theorem partW519k13h13_43 : entry false policyW519k13h13 13 13 24723 23088 4 633943 0 17589 = true := by
  decide +kernel

private theorem partW519k13h13_45 : entry false policyW519k13h13 13 13 23088 21461 4 612791 0 8794 = true := by
  decide +kernel

private theorem partW519k13h13_46 : entry false policyW519k13h13 13 13 21461 18392 4 1011345602328 0 8794 = true := by
  decide +kernel

private theorem partW519k13h13_47 : entry false policyW519k13h13 13 13 18392 11124 4 1026243573712 0 8794 = true := by
  decide +kernel

private theorem partW519k13h13_48 : entry false policyW519k13h13 13 13 11124 0 3 1111043537924 0 8794 = true := by
  decide +kernel

private theorem partW519k13h13_49 : entry false policyW519k13h13 13 13 23088 20467 4 968393538124 8794 17589 = true := by
  decide +kernel

private theorem partW519k13h13_50 : entry false policyW519k13h13 13 13 20467 14204 4 980959510922 8794 17589 = true := by
  decide +kernel

private theorem partW519k13h13_51 : entry false policyW519k13h13 13 13 14204 0 3 1059501478600 8794 17589 = true := by
  decide +kernel

private theorem chainW519k13h13_44 : ChainAt false policyW519k13h13 13 13 23088 0 17589 :=
  ChainAt.split (mid:=8794) (ChainAt.cons partW519k13h13_45 (ChainAt.cons partW519k13h13_46 (ChainAt.cons partW519k13h13_47 (ChainAt.endAt partW519k13h13_48)))) (ChainAt.cons partW519k13h13_49 (ChainAt.cons partW519k13h13_50 (ChainAt.endAt partW519k13h13_51)))

private theorem partW519k13h13_52 : entry false policyW519k13h13 13 13 27189 23296 4 583825 17589 35178 = true := by
  decide +kernel

private theorem partW519k13h13_53 : entry false policyW519k13h13 13 13 23296 20554 4 523151 17589 35178 = true := by
  decide +kernel

private theorem partW519k13h13_54 : entry false policyW519k13h13 13 13 20554 14839 4 945527420894 17589 35178 = true := by
  decide +kernel

private theorem partW519k13h13_55 : entry false policyW519k13h13 13 13 14839 0 3 353148 17589 35178 = true := by
  decide +kernel

private theorem chainW519k13h13_41 : ChainAt false policyW519k13h13 13 13 27189 0 35178 :=
  ChainAt.split (mid:=17589) (ChainAt.cons partW519k13h13_42 (ChainAt.cons partW519k13h13_43 (chainW519k13h13_44))) (ChainAt.cons partW519k13h13_52 (ChainAt.cons partW519k13h13_53 (ChainAt.cons partW519k13h13_54 (ChainAt.endAt partW519k13h13_55))))

private theorem partW519k13h13_56 : entry false policyW519k13h13 13 13 39930 32456 4 677359 35178 70357 = true := by
  decide +kernel

private theorem partW519k13h13_57 : entry false policyW519k13h13 13 13 32456 26887 4 568127 35178 70357 = true := by
  decide +kernel

private theorem partW519k13h13_58 : entry false policyW519k13h13 13 13 26887 20984 4 467427 35178 70357 = true := by
  decide +kernel

private theorem partW519k13h13_59 : entry false policyW519k13h13 13 13 20984 7037 4 874019192830 35178 70357 = true := by
  decide +kernel

private theorem chainW519k13h13_60 : ChainAt false policyW519k13h13 13 13 7037 35178 70357 :=
  ChainAt.close (by decide +kernel : min 70357 (Maple.exteriorCost 7037) < 35178)

private theorem chainW519k13h13_36 : ChainAt false policyW519k13h13 13 13 39930 0 70357 :=
  ChainAt.split (mid:=35178) (ChainAt.cons partW519k13h13_37 (ChainAt.cons partW519k13h13_38 (ChainAt.cons partW519k13h13_39 (ChainAt.cons partW519k13h13_40 (chainW519k13h13_41))))) (ChainAt.cons partW519k13h13_56 (ChainAt.cons partW519k13h13_57 (ChainAt.cons partW519k13h13_58 (ChainAt.cons partW519k13h13_59 (chainW519k13h13_60)))))

private theorem partW519k13h13_61 : entry false policyW519k13h13 13 13 77630 64635 4 981793 70357 140715 = true := by
  decide +kernel

private theorem partW519k13h13_62 : entry false policyW519k13h13 13 13 64635 53229 4 846505 70357 140715 = true := by
  decide +kernel

private theorem partW519k13h13_63 : entry false policyW519k13h13 13 13 53229 40911 4 701241 70357 140715 = true := by
  decide +kernel

private theorem partW519k13h13_64 : entry false policyW519k13h13 13 13 40911 27379 4 479663 70357 140715 = true := by
  decide +kernel

private theorem chainW519k13h13_65 : ChainAt false policyW519k13h13 13 13 27379 70357 140715 :=
  ChainAt.close (by decide +kernel : min 140715 (Maple.exteriorCost 27379) < 70357)

private theorem chainW519k13h13_28 : ChainAt false policyW519k13h13 13 13 77630 0 140715 :=
  ChainAt.split (mid:=70357) (ChainAt.cons partW519k13h13_29 (ChainAt.cons partW519k13h13_30 (ChainAt.cons partW519k13h13_31 (ChainAt.cons partW519k13h13_32 (ChainAt.cons partW519k13h13_33 (ChainAt.cons partW519k13h13_34 (ChainAt.cons partW519k13h13_35 (chainW519k13h13_36)))))))) (ChainAt.cons partW519k13h13_61 (ChainAt.cons partW519k13h13_62 (ChainAt.cons partW519k13h13_63 (ChainAt.cons partW519k13h13_64 (chainW519k13h13_65)))))

private theorem chainW519k13h13_27 : ChainAt false policyW519k13h13 13 13 79485 0 140715 :=
  ChainAt.cons partW519k13h13_27 (chainW519k13h13_28)

private theorem partW519k13h13_66 : entry false policyW519k13h13 13 13 168722 149995 3 1572137 140715 281430 = true := by
  decide +kernel

private theorem partW519k13h13_67 : entry false policyW519k13h13 13 13 149995 127932 3 1449791 140715 281430 = true := by
  decide +kernel

private theorem partW519k13h13_68 : entry false policyW519k13h13 13 13 127932 107499 3 1286629 140715 281430 = true := by
  decide +kernel

private theorem partW519k13h13_69 : entry false policyW519k13h13 13 13 107499 89592 3 1107083 140715 281430 = true := by
  decide +kernel

private theorem partW519k13h13_70 : entry false policyW519k13h13 13 13 89592 70035 4 908489 140715 281430 = true := by
  decide +kernel

private theorem partW519k13h13_71 : entry false policyW519k13h13 13 13 70035 43622 4 558541 140715 281430 = true := by
  decide +kernel

private theorem chainW519k13h13_72 : ChainAt false policyW519k13h13 13 13 43622 140715 281430 :=
  ChainAt.close (by decide +kernel : min 281430 (Maple.exteriorCost 43622) < 140715)

private theorem chainW519k13h13_14 : ChainAt false policyW519k13h13 13 13 168722 0 281430 :=
  ChainAt.split (mid:=140715) (ChainAt.cons partW519k13h13_15 (ChainAt.cons partW519k13h13_16 (ChainAt.cons partW519k13h13_17 (ChainAt.cons partW519k13h13_18 (ChainAt.cons partW519k13h13_19 (ChainAt.cons partW519k13h13_20 (ChainAt.cons partW519k13h13_21 (ChainAt.cons partW519k13h13_22 (ChainAt.cons partW519k13h13_23 (ChainAt.cons partW519k13h13_24 (ChainAt.cons partW519k13h13_25 (ChainAt.cons partW519k13h13_26 (chainW519k13h13_27))))))))))))) (ChainAt.cons partW519k13h13_66 (ChainAt.cons partW519k13h13_67 (ChainAt.cons partW519k13h13_68 (ChainAt.cons partW519k13h13_69 (ChainAt.cons partW519k13h13_70 (ChainAt.cons partW519k13h13_71 (chainW519k13h13_72)))))))

private theorem chainW519k13h13_13 : ChainAt false policyW519k13h13 13 13 170281 0 281430 :=
  ChainAt.cons partW519k13h13_13 (chainW519k13h13_14)

private theorem partW519k13h13_73 : entry false policyW519k13h13 13 13 202227 181064 3 1708477 281430 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_74 : entry false policyW519k13h13 13 13 181064 153511 3 1548879 281430 1000000 = true := by
  decide +kernel

private theorem partW519k13h13_75 : entry false policyW519k13h13 13 13 153511 119651 3 1290045 281430 1000000 = true := by
  decide +kernel

private theorem chainW519k13h13_76 : ChainAt false policyW519k13h13 13 13 119651 281430 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 119651) < 281430)

private theorem chainW519k13h13_7 : ChainAt false policyW519k13h13 13 13 202227 0 1000000 :=
  ChainAt.split (mid:=281430) (ChainAt.cons partW519k13h13_8 (ChainAt.cons partW519k13h13_9 (ChainAt.cons partW519k13h13_10 (ChainAt.cons partW519k13h13_11 (ChainAt.cons partW519k13h13_12 (chainW519k13h13_13)))))) (ChainAt.cons partW519k13h13_73 (ChainAt.cons partW519k13h13_74 (ChainAt.cons partW519k13h13_75 (chainW519k13h13_76))))

private theorem coverW519k13h13 : Covers false policyW519k13h13 13 13 :=
  ChainAt.cons partW519k13h13_0 (ChainAt.cons partW519k13h13_1 (ChainAt.cons partW519k13h13_2 (ChainAt.cons partW519k13h13_3 (ChainAt.cons partW519k13h13_4 (ChainAt.cons partW519k13h13_5 (ChainAt.cons partW519k13h13_6 (chainW519k13h13_7)))))))

theorem rangeW519k13h13 : Section false 519 537 13 13 :=
  section_of (N:=519) (M:=537) (k:=13) (H:=13) (p:=9671) (u:=95522) (P:=25655) coverW519k13h13 tollW519k13h13 gainW519k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
