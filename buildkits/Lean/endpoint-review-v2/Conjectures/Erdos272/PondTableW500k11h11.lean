module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 500, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k11h11 : Mid.Policy := ⟨500, 500, 37, 11, 8522, 94502, false⟩

private theorem gainW500k11h11 : WorstPoint.Gram.checkGain false 11 22204 500 1 = true := by
  decide +kernel

private theorem tollW500k11h11 : WorstPoint.crestToll policyW500k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k11h11_0 : entry false policyW500k11h11 11 11 254000 237517 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_1 : entry false policyW500k11h11 11 11 237517 220997 2 1954431 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_2 : entry false policyW500k11h11 11 11 220997 206425 2 1885415 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_3 : entry false policyW500k11h11 11 11 206425 195770 2 1822363 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_4 : entry false policyW500k11h11 11 11 195770 188370 2 1774839 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_5 : entry false policyW500k11h11 11 11 188370 183472 2 1741067 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_6 : entry false policyW500k11h11 11 11 183472 176569 2 1718347 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_7 : entry false policyW500k11h11 11 11 176569 171043 2 1685807 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_8 : entry false policyW500k11h11 11 11 171043 166172 2 1659295 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_9 : entry false policyW500k11h11 11 11 166172 162857 2 1635569 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_10 : entry false policyW500k11h11 11 11 162857 160011 2 1619223 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_11 : entry false policyW500k11h11 11 11 160011 157606 2 1605057 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_12 : entry false policyW500k11h11 11 11 157606 155376 2 1592987 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_13 : entry false policyW500k11h11 11 11 155376 153223 2 1581713 0 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_15 : entry false policyW500k11h11 11 11 153223 139679 2 1570751 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_16 : entry false policyW500k11h11 11 11 139679 129792 2 1499949 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_17 : entry false policyW500k11h11 11 11 129792 124142 2 1446069 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_18 : entry false policyW500k11h11 11 11 124142 113277 2 1414353 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_19 : entry false policyW500k11h11 11 11 113277 102885 2 1351267 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_20 : entry false policyW500k11h11 11 11 102885 96473 2 1288029 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_21 : entry false policyW500k11h11 11 11 96473 91591 3 1247407 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_22 : entry false policyW500k11h11 11 11 91591 87595 3 1215563 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_23 : entry false policyW500k11h11 11 11 87595 83987 3 1188861 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_24 : entry false policyW500k11h11 11 11 83987 80682 3 1164223 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_25 : entry false policyW500k11h11 11 11 80682 76708 3 1141185 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_26 : entry false policyW500k11h11 11 11 76708 72329 3 1112851 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_27 : entry false policyW500k11h11 11 11 72329 67477 3 1080765 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_28 : entry false policyW500k11h11 11 11 67477 62929 3 1044055 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_29 : entry false policyW500k11h11 11 11 62929 58029 3 1008429 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_30 : entry false policyW500k11h11 11 11 58029 53522 3 968571 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_31 : entry false policyW500k11h11 11 11 53522 49264 3 930395 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_32 : entry false policyW500k11h11 11 11 49264 45520 3 892821 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_33 : entry false policyW500k11h11 11 11 45520 42213 3 858419 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_34 : entry false policyW500k11h11 11 11 42213 39317 3 826835 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_35 : entry false policyW500k11h11 11 11 39317 37028 3 798143 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_36 : entry false policyW500k11h11 11 11 37028 34904 3 774709 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_37 : entry false policyW500k11h11 11 11 34904 33301 3 752307 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_38 : entry false policyW500k11h11 11 11 33301 31717 3 734945 0 188910 = true := by
  decide +kernel

private theorem partW500k11h11_40 : entry false policyW500k11h11 11 11 31717 27038 3 717373 0 32793 = true := by
  decide +kernel

private theorem partW500k11h11_41 : entry false policyW500k11h11 11 11 27038 24170 3 662731 0 32793 = true := by
  decide +kernel

private theorem partW500k11h11_42 : entry false policyW500k11h11 11 11 24170 22401 3 626871 0 32793 = true := by
  decide +kernel

private theorem partW500k11h11_44 : entry false policyW500k11h11 11 11 22401 20021 3 603681 0 16396 = true := by
  decide +kernel

private theorem partW500k11h11_46 : entry false policyW500k11h11 11 11 20021 17934 3 570985 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_47 : entry false policyW500k11h11 11 11 17934 16615 3 540673 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_48 : entry false policyW500k11h11 11 11 16615 15811 3 520599 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_49 : entry false policyW500k11h11 11 11 15811 15377 3 507969 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_50 : entry false policyW500k11h11 11 11 15377 15134 3 501019 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_51 : entry false policyW500k11h11 11 11 15134 14961 3 497083 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_52 : entry false policyW500k11h11 11 11 14961 14863 3 494263 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_53 : entry false policyW500k11h11 11 11 14863 14819 3 492657 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_54 : entry false policyW500k11h11 11 11 14819 14791 3 491935 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_55 : entry false policyW500k11h11 11 11 14791 14779 3 491475 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_56 : entry false policyW500k11h11 11 11 14779 14775 3 491277 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_57 : entry false policyW500k11h11 11 11 14775 14773 3 491211 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_58 : entry false policyW500k11h11 11 11 14773 14772 3 491179 0 8198 = true := by
  decide +kernel

private theorem partW500k11h11_60 : entry false policyW500k11h11 11 11 14772 14452 3 491163 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_61 : entry false policyW500k11h11 11 11 14452 14307 3 485867 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_62 : entry false policyW500k11h11 11 11 14307 14226 3 483449 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_63 : entry false policyW500k11h11 11 11 14226 14108 4 482093 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_64 : entry false policyW500k11h11 11 11 14108 13954 4 480111 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_65 : entry false policyW500k11h11 11 11 13954 13762 4 477511 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_66 : entry false policyW500k11h11 11 11 13762 13454 4 474249 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_67 : entry false policyW500k11h11 11 11 13454 13058 4 468967 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_68 : entry false policyW500k11h11 11 11 13058 12551 4 462089 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_69 : entry false policyW500k11h11 11 11 12551 11906 4 453127 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_70 : entry false policyW500k11h11 11 11 11906 11078 4 441461 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_71 : entry false policyW500k11h11 11 11 11078 9129 3 1129111555120 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_72 : entry false policyW500k11h11 11 11 9129 1884 3 1139287526470 0 4099 = true := by
  decide +kernel

private theorem partW500k11h11_73 : entry false policyW500k11h11 11 11 1884 0 2 178622 0 4099 = true := by
  decide +kernel

private theorem chainW500k11h11_69 : ChainAt false policyW500k11h11 11 11 12551 0 4099 :=
  ChainAt.cons partW500k11h11_69 (ChainAt.cons partW500k11h11_70 (ChainAt.cons partW500k11h11_71 (ChainAt.cons partW500k11h11_72 (ChainAt.endAt partW500k11h11_73))))

private theorem partW500k11h11_74 : entry false policyW500k11h11 11 11 14772 14221 4 464451 4099 8198 = true := by
  decide +kernel

private theorem partW500k11h11_75 : entry false policyW500k11h11 11 11 14221 13436 4 454575 4099 8198 = true := by
  decide +kernel

private theorem partW500k11h11_76 : entry false policyW500k11h11 11 11 13436 12359 4 440109 4099 8198 = true := by
  decide +kernel

private theorem partW500k11h11_77 : entry false policyW500k11h11 11 11 12359 10820 3 1105657525080 4099 8198 = true := by
  decide +kernel

private theorem partW500k11h11_78 : entry false policyW500k11h11 11 11 10820 5078 3 1113619501510 4099 8198 = true := by
  decide +kernel

private theorem partW500k11h11_79 : entry false policyW500k11h11 11 11 5078 0 2 1189483422960 4099 8198 = true := by
  decide +kernel

private theorem chainW500k11h11_59 : ChainAt false policyW500k11h11 11 11 14772 0 8198 :=
  ChainAt.split (mid:=4099) (ChainAt.cons partW500k11h11_60 (ChainAt.cons partW500k11h11_61 (ChainAt.cons partW500k11h11_62 (ChainAt.cons partW500k11h11_63 (ChainAt.cons partW500k11h11_64 (ChainAt.cons partW500k11h11_65 (ChainAt.cons partW500k11h11_66 (ChainAt.cons partW500k11h11_67 (ChainAt.cons partW500k11h11_68 (chainW500k11h11_69)))))))))) (ChainAt.cons partW500k11h11_74 (ChainAt.cons partW500k11h11_75 (ChainAt.cons partW500k11h11_76 (ChainAt.cons partW500k11h11_77 (ChainAt.cons partW500k11h11_78 (ChainAt.endAt partW500k11h11_79))))))

private theorem chainW500k11h11_55 : ChainAt false policyW500k11h11 11 11 14791 0 8198 :=
  ChainAt.cons partW500k11h11_55 (ChainAt.cons partW500k11h11_56 (ChainAt.cons partW500k11h11_57 (ChainAt.cons partW500k11h11_58 (chainW500k11h11_59))))

private theorem partW500k11h11_80 : entry false policyW500k11h11 11 11 20021 17708 3 526393 8198 16396 = true := by
  decide +kernel

private theorem partW500k11h11_81 : entry false policyW500k11h11 11 11 17708 16246 3 488317 8198 16396 = true := by
  decide +kernel

private theorem partW500k11h11_82 : entry false policyW500k11h11 11 11 16246 15361 3 462557 8198 16396 = true := by
  decide +kernel

private theorem partW500k11h11_83 : entry false policyW500k11h11 11 11 15361 14873 3 446205 8198 16396 = true := by
  decide +kernel

private theorem partW500k11h11_84 : entry false policyW500k11h11 11 11 14873 14267 4 436913 8198 16396 = true := by
  decide +kernel

private theorem partW500k11h11_85 : entry false policyW500k11h11 11 11 14267 13416 4 425077 8198 16396 = true := by
  decide +kernel

private theorem partW500k11h11_86 : entry false policyW500k11h11 11 11 13416 12029 4 407845 8198 16396 = true := by
  decide +kernel

private theorem partW500k11h11_87 : entry false policyW500k11h11 11 11 12029 7912 3 1090593468568 8198 16396 = true := by
  decide +kernel

private theorem partW500k11h11_88 : entry false policyW500k11h11 11 11 7912 0 2 268938 8198 16396 = true := by
  decide +kernel

private theorem chainW500k11h11_45 : ChainAt false policyW500k11h11 11 11 20021 0 16396 :=
  ChainAt.split (mid:=8198) (ChainAt.cons partW500k11h11_46 (ChainAt.cons partW500k11h11_47 (ChainAt.cons partW500k11h11_48 (ChainAt.cons partW500k11h11_49 (ChainAt.cons partW500k11h11_50 (ChainAt.cons partW500k11h11_51 (ChainAt.cons partW500k11h11_52 (ChainAt.cons partW500k11h11_53 (ChainAt.cons partW500k11h11_54 (chainW500k11h11_55)))))))))) (ChainAt.cons partW500k11h11_80 (ChainAt.cons partW500k11h11_81 (ChainAt.cons partW500k11h11_82 (ChainAt.cons partW500k11h11_83 (ChainAt.cons partW500k11h11_84 (ChainAt.cons partW500k11h11_85 (ChainAt.cons partW500k11h11_86 (ChainAt.cons partW500k11h11_87 (ChainAt.endAt partW500k11h11_88)))))))))

private theorem partW500k11h11_89 : entry false policyW500k11h11 11 11 22401 18318 3 515625 16396 32793 = true := by
  decide +kernel

private theorem partW500k11h11_90 : entry false policyW500k11h11 11 11 18318 15624 3 441521 16396 32793 = true := by
  decide +kernel

private theorem partW500k11h11_91 : entry false policyW500k11h11 11 11 15624 11972 4 384047 16396 32793 = true := by
  decide +kernel

private theorem partW500k11h11_92 : entry false policyW500k11h11 11 11 11972 57 3 1057489343190 16396 32793 = true := by
  decide +kernel

private theorem chainW500k11h11_93 : ChainAt false policyW500k11h11 11 11 57 16396 32793 :=
  ChainAt.close (by decide +kernel : min 32793 (Maple.exteriorCost 57) < 16396)

private theorem chainW500k11h11_43 : ChainAt false policyW500k11h11 11 11 22401 0 32793 :=
  ChainAt.split (mid:=16396) (ChainAt.cons partW500k11h11_44 (chainW500k11h11_45)) (ChainAt.cons partW500k11h11_89 (ChainAt.cons partW500k11h11_90 (ChainAt.cons partW500k11h11_91 (ChainAt.cons partW500k11h11_92 (chainW500k11h11_93)))))

private theorem chainW500k11h11_41 : ChainAt false policyW500k11h11 11 11 27038 0 32793 :=
  ChainAt.cons partW500k11h11_41 (ChainAt.cons partW500k11h11_42 (chainW500k11h11_43))

private theorem partW500k11h11_94 : entry false policyW500k11h11 11 11 31717 24383 3 570017 32793 188910 = true := by
  decide +kernel

private theorem partW500k11h11_95 : entry false policyW500k11h11 11 11 24383 17721 3 434023 32793 188910 = true := by
  decide +kernel

private theorem partW500k11h11_96 : entry false policyW500k11h11 11 11 17721 5530 4 230255 32793 188910 = true := by
  decide +kernel

private theorem chainW500k11h11_97 : ChainAt false policyW500k11h11 11 11 5530 32793 188910 :=
  ChainAt.close (by decide +kernel : min 188910 (Maple.exteriorCost 5530) < 32793)

private theorem chainW500k11h11_95 : ChainAt false policyW500k11h11 11 11 24383 32793 188910 :=
  ChainAt.cons partW500k11h11_95 (ChainAt.cons partW500k11h11_96 (chainW500k11h11_97))

private theorem chainW500k11h11_39 : ChainAt false policyW500k11h11 11 11 31717 0 188910 :=
  ChainAt.split (mid:=32793) (ChainAt.cons partW500k11h11_40 (chainW500k11h11_41)) (ChainAt.cons partW500k11h11_94 (chainW500k11h11_95))

private theorem chainW500k11h11_27 : ChainAt false policyW500k11h11 11 11 72329 0 188910 :=
  ChainAt.cons partW500k11h11_27 (ChainAt.cons partW500k11h11_28 (ChainAt.cons partW500k11h11_29 (ChainAt.cons partW500k11h11_30 (ChainAt.cons partW500k11h11_31 (ChainAt.cons partW500k11h11_32 (ChainAt.cons partW500k11h11_33 (ChainAt.cons partW500k11h11_34 (ChainAt.cons partW500k11h11_35 (ChainAt.cons partW500k11h11_36 (ChainAt.cons partW500k11h11_37 (ChainAt.cons partW500k11h11_38 (chainW500k11h11_39))))))))))))

private theorem partW500k11h11_98 : entry false policyW500k11h11 11 11 153223 126580 2 1423513 188910 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_99 : entry false policyW500k11h11 11 11 126580 103557 2 1193221 188910 1000000 = true := by
  decide +kernel

private theorem partW500k11h11_100 : entry false policyW500k11h11 11 11 103557 73138 3 919833 188910 1000000 = true := by
  decide +kernel

private theorem chainW500k11h11_101 : ChainAt false policyW500k11h11 11 11 73138 188910 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 73138) < 188910)

private theorem chainW500k11h11_14 : ChainAt false policyW500k11h11 11 11 153223 0 1000000 :=
  ChainAt.split (mid:=188910) (ChainAt.cons partW500k11h11_15 (ChainAt.cons partW500k11h11_16 (ChainAt.cons partW500k11h11_17 (ChainAt.cons partW500k11h11_18 (ChainAt.cons partW500k11h11_19 (ChainAt.cons partW500k11h11_20 (ChainAt.cons partW500k11h11_21 (ChainAt.cons partW500k11h11_22 (ChainAt.cons partW500k11h11_23 (ChainAt.cons partW500k11h11_24 (ChainAt.cons partW500k11h11_25 (ChainAt.cons partW500k11h11_26 (chainW500k11h11_27))))))))))))) (ChainAt.cons partW500k11h11_98 (ChainAt.cons partW500k11h11_99 (ChainAt.cons partW500k11h11_100 (chainW500k11h11_101))))

private theorem chainW500k11h11_13 : ChainAt false policyW500k11h11 11 11 155376 0 1000000 :=
  ChainAt.cons partW500k11h11_13 (chainW500k11h11_14)

private theorem coverW500k11h11 : Covers false policyW500k11h11 11 11 :=
  ChainAt.cons partW500k11h11_0 (ChainAt.cons partW500k11h11_1 (ChainAt.cons partW500k11h11_2 (ChainAt.cons partW500k11h11_3 (ChainAt.cons partW500k11h11_4 (ChainAt.cons partW500k11h11_5 (ChainAt.cons partW500k11h11_6 (ChainAt.cons partW500k11h11_7 (ChainAt.cons partW500k11h11_8 (ChainAt.cons partW500k11h11_9 (ChainAt.cons partW500k11h11_10 (ChainAt.cons partW500k11h11_11 (ChainAt.cons partW500k11h11_12 (chainW500k11h11_13)))))))))))))

theorem rangeW500k11h11 : Section false 500 500 11 11 :=
  section_of (N:=500) (M:=500) (k:=11) (H:=11) (p:=8522) (u:=94502) (P:=22204) coverW500k11h11 tollW500k11h11 gainW500k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
