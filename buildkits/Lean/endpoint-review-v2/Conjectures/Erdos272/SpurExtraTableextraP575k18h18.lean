module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 575 to 582, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP575k18h18 : Mid.Policy := ⟨575, 582, 29, 18, 10408, 99365, false⟩

private theorem gainextraP575k18h18 : WorstPoint.Gram.checkGain false 18 36316 575 8 = true := by
  decide +kernel

private theorem tollextraP575k18h18 : WorstPoint.crestToll policyextraP575k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP575k18h18_0 : entry false policyextraP575k18h18 18 18 254000 172598 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_1 : entry false policyextraP575k18h18 18 18 172598 151748 4 1665799 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_2 : entry false policyextraP575k18h18 18 18 151748 141633 4 1562195 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_3 : entry false policyextraP575k18h18 18 18 141633 136665 4 1509369 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_4 : entry false policyextraP575k18h18 18 18 136665 134164 4 1482731 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_5 : entry false policyextraP575k18h18 18 18 134164 132953 4 1469139 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_6 : entry false policyextraP575k18h18 18 18 132953 132358 4 1462511 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_7 : entry false policyextraP575k18h18 18 18 132358 132099 4 1459243 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_9 : entry false policyextraP575k18h18 18 18 132099 121873 4 1457819 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_10 : entry false policyextraP575k18h18 18 18 121873 113351 5 1400415 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_11 : entry false policyextraP575k18h18 18 18 113351 106147 5 1350707 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_12 : entry false policyextraP575k18h18 18 18 106147 101459 5 1307211 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_13 : entry false policyextraP575k18h18 18 18 101459 98667 5 1278107 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_14 : entry false policyextraP575k18h18 18 18 98667 97024 5 1260455 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_15 : entry false policyextraP575k18h18 18 18 97024 95943 5 1249949 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_16 : entry false policyextraP575k18h18 18 18 95943 95257 5 1242989 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_17 : entry false policyextraP575k18h18 18 18 95257 94861 5 1238551 0 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_19 : entry false policyextraP575k18h18 18 18 94861 90315 5 1235983 0 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_20 : entry false policyextraP575k18h18 18 18 90315 87658 5 1206101 0 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_21 : entry false policyextraP575k18h18 18 18 87658 86236 5 1188285 0 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_22 : entry false policyextraP575k18h18 18 18 86236 85380 5 1178641 0 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_23 : entry false policyextraP575k18h18 18 18 85380 84831 5 1172797 0 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_24 : entry false policyextraP575k18h18 18 18 84831 84539 5 1169033 0 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_26 : entry false policyextraP575k18h18 18 18 84539 80001 5 675929842952 0 39158 = true := by
  decide +kernel

private theorem partextraP575k18h18_27 : entry false policyextraP575k18h18 18 18 80001 74034 4 736927872304 0 39158 = true := by
  decide +kernel

private theorem partextraP575k18h18_28 : entry false policyextraP575k18h18 18 18 74034 66125 4 761823854190 0 39158 = true := by
  decide +kernel

private theorem partextraP575k18h18_29 : entry false policyextraP575k18h18 18 18 66125 55605 4 795335827926 0 39158 = true := by
  decide +kernel

private theorem partextraP575k18h18_30 : entry false policyextraP575k18h18 18 18 55605 41735 4 840863788092 0 39158 = true := by
  decide +kernel

private theorem partextraP575k18h18_31 : entry false policyextraP575k18h18 18 18 41735 22941 4 821166 0 39158 = true := by
  decide +kernel

private theorem partextraP575k18h18_32 : entry false policyextraP575k18h18 18 18 22941 0 3 609852 0 39158 = true := by
  decide +kernel

private theorem chainextraP575k18h18_27 : ChainAt false policyextraP575k18h18 18 18 80001 0 39158 :=
  ChainAt.cons partextraP575k18h18_27 (ChainAt.cons partextraP575k18h18_28 (ChainAt.cons partextraP575k18h18_29 (ChainAt.cons partextraP575k18h18_30 (ChainAt.cons partextraP575k18h18_31 (ChainAt.endAt partextraP575k18h18_32)))))

private theorem partextraP575k18h18_33 : entry false policyextraP575k18h18 18 18 84539 82792 5 1104811 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_34 : entry false policyextraP575k18h18 18 18 82792 81722 5 1091051 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_35 : entry false policyextraP575k18h18 18 18 81722 80754 5 540219622746 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_36 : entry false policyextraP575k18h18 18 18 80754 79576 5 544053618808 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_37 : entry false policyextraP575k18h18 18 18 79576 78027 5 548729613942 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_38 : entry false policyextraP575k18h18 18 18 78027 76097 5 554893607416 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_39 : entry false policyextraP575k18h18 18 18 76097 73680 5 562599599076 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_40 : entry false policyextraP575k18h18 18 18 73680 70584 5 572291588282 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_41 : entry false policyextraP575k18h18 18 18 70584 66657 5 584777573852 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_42 : entry false policyextraP575k18h18 18 18 66657 61595 5 600729554470 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_43 : entry false policyextraP575k18h18 18 18 61595 55099 5 621483527442 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_44 : entry false policyextraP575k18h18 18 18 55099 46768 5 648449488692 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_45 : entry false policyextraP575k18h18 18 18 46768 34305 4 746514 39158 78316 = true := by
  decide +kernel

private theorem partextraP575k18h18_46 : entry false policyextraP575k18h18 18 18 34305 13188 4 573998 39158 78316 = true := by
  decide +kernel

private theorem chainextraP575k18h18_47 : ChainAt false policyextraP575k18h18 18 18 13188 39158 78316 :=
  ChainAt.close (by decide +kernel : min 78316 (Maple.exteriorCost 13188) < 39158)

private theorem chainextraP575k18h18_34 : ChainAt false policyextraP575k18h18 18 18 82792 39158 78316 :=
  ChainAt.cons partextraP575k18h18_34 (ChainAt.cons partextraP575k18h18_35 (ChainAt.cons partextraP575k18h18_36 (ChainAt.cons partextraP575k18h18_37 (ChainAt.cons partextraP575k18h18_38 (ChainAt.cons partextraP575k18h18_39 (ChainAt.cons partextraP575k18h18_40 (ChainAt.cons partextraP575k18h18_41 (ChainAt.cons partextraP575k18h18_42 (ChainAt.cons partextraP575k18h18_43 (ChainAt.cons partextraP575k18h18_44 (ChainAt.cons partextraP575k18h18_45 (ChainAt.cons partextraP575k18h18_46 (chainextraP575k18h18_47)))))))))))))

private theorem chainextraP575k18h18_25 : ChainAt false policyextraP575k18h18 18 18 84539 0 78316 :=
  ChainAt.split (mid:=39158) (ChainAt.cons partextraP575k18h18_26 (chainextraP575k18h18_27)) (ChainAt.cons partextraP575k18h18_33 (chainextraP575k18h18_34))

private theorem partextraP575k18h18_48 : entry false policyextraP575k18h18 18 18 94861 91517 5 1117599 78316 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_49 : entry false policyextraP575k18h18 18 18 91517 89462 5 1089223 78316 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_50 : entry false policyextraP575k18h18 18 18 89462 88164 5 1071347 78316 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_51 : entry false policyextraP575k18h18 18 18 88164 87371 5 1059873 78316 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_52 : entry false policyextraP575k18h18 18 18 87371 86899 5 1052789 78316 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_53 : entry false policyextraP575k18h18 18 18 86899 86556 5 1048547 78316 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_55 : entry false policyextraP575k18h18 18 18 86556 84142 5 1045451 78316 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_56 : entry false policyextraP575k18h18 18 18 84142 82626 5 1023349 78316 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_57 : entry false policyextraP575k18h18 18 18 82626 81676 5 1009175 78316 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_58 : entry false policyextraP575k18h18 18 18 81676 81072 5 1000171 78316 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_59 : entry false policyextraP575k18h18 18 18 81072 80712 5 994395 78316 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_60 : entry false policyextraP575k18h18 18 18 80712 80489 5 990933 78316 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_62 : entry false policyextraP575k18h18 18 18 80489 78773 5 400479389260 78316 97895 = true := by
  decide +kernel

private theorem partextraP575k18h18_63 : entry false policyextraP575k18h18 18 18 78773 76501 5 407161379196 78316 97895 = true := by
  decide +kernel

private theorem partextraP575k18h18_64 : entry false policyextraP575k18h18 18 18 76501 73538 5 416045365360 78316 97895 = true := by
  decide +kernel

private theorem partextraP575k18h18_65 : entry false policyextraP575k18h18 18 18 73538 69664 5 427687346352 78316 97895 = true := by
  decide +kernel

private theorem partextraP575k18h18_66 : entry false policyextraP575k18h18 18 18 69664 64573 5 443011319624 78316 97895 = true := by
  decide +kernel

private theorem partextraP575k18h18_67 : entry false policyextraP575k18h18 18 18 64573 57799 5 463327280598 78316 97895 = true := by
  decide +kernel

private theorem partextraP575k18h18_68 : entry false policyextraP575k18h18 18 18 57799 48550 5 490685219462 78316 97895 = true := by
  decide +kernel

private theorem partextraP575k18h18_69 : entry false policyextraP575k18h18 18 18 48550 35076 5 578730 78316 97895 = true := by
  decide +kernel

private theorem chainextraP575k18h18_70 : ChainAt false policyextraP575k18h18 18 18 35076 78316 97895 :=
  ChainAt.close (by decide +kernel : min 97895 (Maple.exteriorCost 35076) < 78316)

private theorem partextraP575k18h18_71 : entry false policyextraP575k18h18 18 18 80489 78685 5 936675 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_72 : entry false policyextraP575k18h18 18 18 78685 77428 5 916823 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_73 : entry false policyextraP575k18h18 18 18 77428 76353 5 340899243556 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_74 : entry false policyextraP575k18h18 18 18 76353 74933 5 345067235380 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_75 : entry false policyextraP575k18h18 18 18 74933 73045 5 350589224250 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_76 : entry false policyextraP575k18h18 18 18 73045 70559 5 357951208812 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_77 : entry false policyextraP575k18h18 18 18 70559 67194 5 367687187250 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_78 : entry false policyextraP575k18h18 18 18 67194 62640 5 380939155426 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_79 : entry false policyextraP575k18h18 18 18 62640 56355 5 399015106164 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_80 : entry false policyextraP575k18h18 18 18 56355 47170 5 595838 97895 117474 = true := by
  decide +kernel

private theorem partextraP575k18h18_81 : entry false policyextraP575k18h18 18 18 47170 25820 5 461668760926 97895 117474 = true := by
  decide +kernel

private theorem chainextraP575k18h18_82 : ChainAt false policyextraP575k18h18 18 18 25820 97895 117474 :=
  ChainAt.close (by decide +kernel : min 117474 (Maple.exteriorCost 25820) < 97895)

private theorem chainextraP575k18h18_79 : ChainAt false policyextraP575k18h18 18 18 62640 97895 117474 :=
  ChainAt.cons partextraP575k18h18_79 (ChainAt.cons partextraP575k18h18_80 (ChainAt.cons partextraP575k18h18_81 (chainextraP575k18h18_82)))

private theorem chainextraP575k18h18_61 : ChainAt false policyextraP575k18h18 18 18 80489 78316 117474 :=
  ChainAt.split (mid:=97895) (ChainAt.cons partextraP575k18h18_62 (ChainAt.cons partextraP575k18h18_63 (ChainAt.cons partextraP575k18h18_64 (ChainAt.cons partextraP575k18h18_65 (ChainAt.cons partextraP575k18h18_66 (ChainAt.cons partextraP575k18h18_67 (ChainAt.cons partextraP575k18h18_68 (ChainAt.cons partextraP575k18h18_69 (chainextraP575k18h18_70))))))))) (ChainAt.cons partextraP575k18h18_71 (ChainAt.cons partextraP575k18h18_72 (ChainAt.cons partextraP575k18h18_73 (ChainAt.cons partextraP575k18h18_74 (ChainAt.cons partextraP575k18h18_75 (ChainAt.cons partextraP575k18h18_76 (ChainAt.cons partextraP575k18h18_77 (ChainAt.cons partextraP575k18h18_78 (chainextraP575k18h18_79)))))))))

private theorem chainextraP575k18h18_56 : ChainAt false policyextraP575k18h18 18 18 84142 78316 117474 :=
  ChainAt.cons partextraP575k18h18_56 (ChainAt.cons partextraP575k18h18_57 (ChainAt.cons partextraP575k18h18_58 (ChainAt.cons partextraP575k18h18_59 (ChainAt.cons partextraP575k18h18_60 (chainextraP575k18h18_61)))))

private theorem partextraP575k18h18_83 : entry false policyextraP575k18h18 18 18 86556 83435 5 946273 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_84 : entry false policyextraP575k18h18 18 18 83435 81259 5 910045 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_85 : entry false policyextraP575k18h18 18 18 81259 79670 5 883583 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_86 : entry false policyextraP575k18h18 18 18 79670 78537 5 863553 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_87 : entry false policyextraP575k18h18 18 18 78537 77742 5 848869 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_88 : entry false policyextraP575k18h18 18 18 77742 77067 5 838351 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_89 : entry false policyextraP575k18h18 18 18 77067 76525 5 829273 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_90 : entry false policyextraP575k18h18 18 18 76525 76099 5 821881 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_91 : entry false policyextraP575k18h18 18 18 76099 75808 5 816005 117474 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_93 : entry false policyextraP575k18h18 18 18 75808 74408 5 811957 117474 137053 = true := by
  decide +kernel

private theorem partextraP575k18h18_94 : entry false policyextraP575k18h18 18 18 74408 73356 5 281599073662 117474 137053 = true := by
  decide +kernel

private theorem partextraP575k18h18_95 : entry false policyextraP575k18h18 18 18 73356 71921 5 285665062298 117474 137053 = true := by
  decide +kernel

private theorem partextraP575k18h18_96 : entry false policyextraP575k18h18 18 18 71921 69884 5 291225046066 117474 137053 = true := by
  decide +kernel

private theorem partextraP575k18h18_97 : entry false policyextraP575k18h18 18 18 69884 66992 5 299143021364 117474 137053 = true := by
  decide +kernel

private theorem partextraP575k18h18_98 : entry false policyextraP575k18h18 18 18 66992 62870 5 310434982142 117474 137053 = true := by
  decide +kernel

private theorem partextraP575k18h18_99 : entry false policyextraP575k18h18 18 18 62870 56075 5 326640913912 117474 137053 = true := by
  decide +kernel

private theorem partextraP575k18h18_100 : entry false policyextraP575k18h18 18 18 56075 39239 5 353642704878 117474 137053 = true := by
  decide +kernel

private theorem chainextraP575k18h18_101 : ChainAt false policyextraP575k18h18 18 18 39239 117474 137053 :=
  ChainAt.close (by decide +kernel : min 137053 (Maple.exteriorCost 39239) < 117474)

private theorem chainextraP575k18h18_98 : ChainAt false policyextraP575k18h18 18 18 66992 117474 137053 :=
  ChainAt.cons partextraP575k18h18_98 (ChainAt.cons partextraP575k18h18_99 (ChainAt.cons partextraP575k18h18_100 (chainextraP575k18h18_101)))

private theorem partextraP575k18h18_102 : entry false policyextraP575k18h18 18 18 75808 72402 5 715873 137053 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_103 : entry false policyextraP575k18h18 18 18 72402 69219 5 648435 137053 156633 = true := by
  decide +kernel

private theorem partextraP575k18h18_104 : entry false policyextraP575k18h18 18 18 69219 63478 5 231096802826 137053 156633 = true := by
  decide +kernel

private theorem chainextraP575k18h18_105 : ChainAt false policyextraP575k18h18 18 18 63478 137053 156633 :=
  ChainAt.close (by decide +kernel : min 156633 (Maple.exteriorCost 63478) < 137053)

private theorem chainextraP575k18h18_92 : ChainAt false policyextraP575k18h18 18 18 75808 117474 156633 :=
  ChainAt.split (mid:=137053) (ChainAt.cons partextraP575k18h18_93 (ChainAt.cons partextraP575k18h18_94 (ChainAt.cons partextraP575k18h18_95 (ChainAt.cons partextraP575k18h18_96 (ChainAt.cons partextraP575k18h18_97 (chainextraP575k18h18_98)))))) (ChainAt.cons partextraP575k18h18_102 (ChainAt.cons partextraP575k18h18_103 (ChainAt.cons partextraP575k18h18_104 (chainextraP575k18h18_105))))

private theorem chainextraP575k18h18_84 : ChainAt false policyextraP575k18h18 18 18 83435 117474 156633 :=
  ChainAt.cons partextraP575k18h18_84 (ChainAt.cons partextraP575k18h18_85 (ChainAt.cons partextraP575k18h18_86 (ChainAt.cons partextraP575k18h18_87 (ChainAt.cons partextraP575k18h18_88 (ChainAt.cons partextraP575k18h18_89 (ChainAt.cons partextraP575k18h18_90 (ChainAt.cons partextraP575k18h18_91 (chainextraP575k18h18_92))))))))

private theorem chainextraP575k18h18_54 : ChainAt false policyextraP575k18h18 18 18 86556 78316 156633 :=
  ChainAt.split (mid:=117474) (ChainAt.cons partextraP575k18h18_55 (chainextraP575k18h18_56)) (ChainAt.cons partextraP575k18h18_83 (chainextraP575k18h18_84))

private theorem chainextraP575k18h18_18 : ChainAt false policyextraP575k18h18 18 18 94861 0 156633 :=
  ChainAt.split (mid:=78316) (ChainAt.cons partextraP575k18h18_19 (ChainAt.cons partextraP575k18h18_20 (ChainAt.cons partextraP575k18h18_21 (ChainAt.cons partextraP575k18h18_22 (ChainAt.cons partextraP575k18h18_23 (ChainAt.cons partextraP575k18h18_24 (chainextraP575k18h18_25))))))) (ChainAt.cons partextraP575k18h18_48 (ChainAt.cons partextraP575k18h18_49 (ChainAt.cons partextraP575k18h18_50 (ChainAt.cons partextraP575k18h18_51 (ChainAt.cons partextraP575k18h18_52 (ChainAt.cons partextraP575k18h18_53 (chainextraP575k18h18_54)))))))

private theorem chainextraP575k18h18_13 : ChainAt false policyextraP575k18h18 18 18 101459 0 156633 :=
  ChainAt.cons partextraP575k18h18_13 (ChainAt.cons partextraP575k18h18_14 (ChainAt.cons partextraP575k18h18_15 (ChainAt.cons partextraP575k18h18_16 (ChainAt.cons partextraP575k18h18_17 (chainextraP575k18h18_18)))))

private theorem partextraP575k18h18_106 : entry false policyextraP575k18h18 18 18 132099 120242 5 1296377 156633 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_107 : entry false policyextraP575k18h18 18 18 120242 110768 5 1194163 156633 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_108 : entry false policyextraP575k18h18 18 18 110768 102718 5 1102991 156633 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_109 : entry false policyextraP575k18h18 18 18 102718 95678 5 1016239 156633 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_110 : entry false policyextraP575k18h18 18 18 95678 89334 5 930391 156633 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_111 : entry false policyextraP575k18h18 18 18 89334 83323 5 841115 156633 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_112 : entry false policyextraP575k18h18 18 18 83323 77039 5 739453 156633 1000000 = true := by
  decide +kernel

private theorem partextraP575k18h18_113 : entry false policyextraP575k18h18 18 18 77039 69279 5 596007 156633 1000000 = true := by
  decide +kernel

private theorem chainextraP575k18h18_114 : ChainAt false policyextraP575k18h18 18 18 69279 156633 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 69279) < 156633)

private theorem chainextraP575k18h18_110 : ChainAt false policyextraP575k18h18 18 18 95678 156633 1000000 :=
  ChainAt.cons partextraP575k18h18_110 (ChainAt.cons partextraP575k18h18_111 (ChainAt.cons partextraP575k18h18_112 (ChainAt.cons partextraP575k18h18_113 (chainextraP575k18h18_114))))

private theorem chainextraP575k18h18_8 : ChainAt false policyextraP575k18h18 18 18 132099 0 1000000 :=
  ChainAt.split (mid:=156633) (ChainAt.cons partextraP575k18h18_9 (ChainAt.cons partextraP575k18h18_10 (ChainAt.cons partextraP575k18h18_11 (ChainAt.cons partextraP575k18h18_12 (chainextraP575k18h18_13))))) (ChainAt.cons partextraP575k18h18_106 (ChainAt.cons partextraP575k18h18_107 (ChainAt.cons partextraP575k18h18_108 (ChainAt.cons partextraP575k18h18_109 (chainextraP575k18h18_110)))))

private theorem coverextraP575k18h18 : Covers false policyextraP575k18h18 18 18 :=
  ChainAt.cons partextraP575k18h18_0 (ChainAt.cons partextraP575k18h18_1 (ChainAt.cons partextraP575k18h18_2 (ChainAt.cons partextraP575k18h18_3 (ChainAt.cons partextraP575k18h18_4 (ChainAt.cons partextraP575k18h18_5 (ChainAt.cons partextraP575k18h18_6 (ChainAt.cons partextraP575k18h18_7 (chainextraP575k18h18_8))))))))

theorem rangeextraP575k18h18 : Section false 575 582 18 18 :=
  section_of (k:=18) (H:=18) (N:=575) (M:=582) (p:=10408) (u:=99365) (P:=36316) coverextraP575k18h18 tollextraP575k18h18 gainextraP575k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
