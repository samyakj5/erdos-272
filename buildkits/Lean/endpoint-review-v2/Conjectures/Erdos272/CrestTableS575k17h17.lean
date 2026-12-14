module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 589, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k17h17 : Mid.Policy := ⟨575, 589, 8, 5, 10546, 101608, false⟩

private theorem gainS575k17h17 : WorstPoint.Gram.checkGain true 17 41973 575 15 = true := by
  decide +kernel

private theorem tollS575k17h17 : WorstPoint.crestToll policyS575k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k17h17_0 : entry true policyS575k17h17 17 17 254000 162893 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_1 : entry true policyS575k17h17 17 17 162893 145129 4 1617913 0 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_2 : entry true policyS575k17h17 17 17 145129 136079 4 1527345 0 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_3 : entry true policyS575k17h17 17 17 136079 131686 4 1479067 0 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_4 : entry true policyS575k17h17 17 17 131686 129414 4 1455055 0 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_5 : entry true policyS575k17h17 17 17 129414 128240 4 1442479 0 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_6 : entry true policyS575k17h17 17 17 128240 127684 4 1435937 0 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_7 : entry true policyS575k17h17 17 17 127684 127441 4 1432827 0 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_9 : entry true policyS575k17h17 17 17 127441 118519 4 1431467 0 149916 = true := by
  decide +kernel

private theorem partS575k17h17_10 : entry true policyS575k17h17 17 17 118519 109504 4 1380575 0 149916 = true := by
  decide +kernel

private theorem partS575k17h17_11 : entry true policyS575k17h17 17 17 109504 104597 4 1327167 0 149916 = true := by
  decide +kernel

private theorem partS575k17h17_12 : entry true policyS575k17h17 17 17 104597 101880 5 1297171 0 149916 = true := by
  decide +kernel

private theorem partS575k17h17_13 : entry true policyS575k17h17 17 17 101880 100390 5 1280257 0 149916 = true := by
  decide +kernel

private theorem partS575k17h17_14 : entry true policyS575k17h17 17 17 100390 99477 5 1270887 0 149916 = true := by
  decide +kernel

private theorem partS575k17h17_15 : entry true policyS575k17h17 17 17 99477 98698 5 1265111 0 149916 = true := by
  decide +kernel

private theorem partS575k17h17_16 : entry true policyS575k17h17 17 17 98698 98259 5 1260161 0 149916 = true := by
  decide +kernel

private theorem partS575k17h17_18 : entry true policyS575k17h17 17 17 98259 93719 5 1257363 0 74958 = true := by
  decide +kernel

private theorem partS575k17h17_19 : entry true policyS575k17h17 17 17 93719 91020 5 1228055 0 74958 = true := by
  decide +kernel

private theorem partS575k17h17_20 : entry true policyS575k17h17 17 17 91020 89275 5 1210293 0 74958 = true := by
  decide +kernel

private theorem partS575k17h17_21 : entry true policyS575k17h17 17 17 89275 88197 5 1198669 0 74958 = true := by
  decide +kernel

private theorem partS575k17h17_22 : entry true policyS575k17h17 17 17 88197 87576 5 1191431 0 74958 = true := by
  decide +kernel

private theorem partS575k17h17_23 : entry true policyS575k17h17 17 17 87576 87242 5 1187241 0 74958 = true := by
  decide +kernel

private theorem partS575k17h17_25 : entry true policyS575k17h17 17 17 87242 83590 4 704885889866 0 37479 = true := by
  decide +kernel

private theorem partS575k17h17_26 : entry true policyS575k17h17 17 17 83590 78620 4 719835879822 0 37479 = true := by
  decide +kernel

private theorem partS575k17h17_27 : entry true policyS575k17h17 17 17 78620 71902 4 740367865448 0 37479 = true := by
  decide +kernel

private theorem partS575k17h17_28 : entry true policyS575k17h17 17 17 71902 62845 4 768471844562 0 37479 = true := by
  decide +kernel

private theorem partS575k17h17_29 : entry true policyS575k17h17 17 17 62845 50599 4 807033813300 0 37479 = true := by
  decide +kernel

private theorem partS575k17h17_30 : entry true policyS575k17h17 17 17 50599 33794 4 860483763762 0 37479 = true := by
  decide +kernel

private theorem partS575k17h17_31 : entry true policyS575k17h17 17 17 33794 8216 4 738836 0 37479 = true := by
  decide +kernel

private theorem partS575k17h17_32 : entry true policyS575k17h17 17 17 8216 0 2 366080 0 37479 = true := by
  decide +kernel

private theorem chainS575k17h17_27 : ChainAt true policyS575k17h17 17 17 78620 0 37479 :=
  ChainAt.cons partS575k17h17_27 (ChainAt.cons partS575k17h17_28 (ChainAt.cons partS575k17h17_29 (ChainAt.cons partS575k17h17_30 (ChainAt.cons partS575k17h17_31 (ChainAt.endAt partS575k17h17_32)))))

private theorem partS575k17h17_33 : entry true policyS575k17h17 17 17 87242 85108 5 1128069 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_34 : entry true policyS575k17h17 17 17 85108 83708 5 1111677 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_35 : entry true policyS575k17h17 17 17 83708 82603 4 577881678658 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_36 : entry true policyS575k17h17 17 17 82603 81150 4 582331674424 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_37 : entry true policyS575k17h17 17 17 81150 79240 4 588197668756 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_38 : entry true policyS575k17h17 17 17 79240 76760 4 595935661128 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_39 : entry true policyS575k17h17 17 17 76760 73427 4 606029650906 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_40 : entry true policyS575k17h17 17 17 73427 69072 4 619675636556 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_41 : entry true policyS575k17h17 17 17 69072 63330 4 637653616642 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_42 : entry true policyS575k17h17 17 17 63330 55795 4 661613588060 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_43 : entry true policyS575k17h17 17 17 55795 45710 4 693521545622 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_44 : entry true policyS575k17h17 17 17 45710 30346 4 739640 37479 74958 = true := by
  decide +kernel

private theorem partS575k17h17_45 : entry true policyS575k17h17 17 17 30346 2693 4 515874 37479 74958 = true := by
  decide +kernel

private theorem chainS575k17h17_46 : ChainAt true policyS575k17h17 17 17 2693 37479 74958 :=
  ChainAt.close (by decide +kernel : min 74958 (Maple.exteriorCost 2693) < 37479)

private theorem chainS575k17h17_35 : ChainAt true policyS575k17h17 17 17 83708 37479 74958 :=
  ChainAt.cons partS575k17h17_35 (ChainAt.cons partS575k17h17_36 (ChainAt.cons partS575k17h17_37 (ChainAt.cons partS575k17h17_38 (ChainAt.cons partS575k17h17_39 (ChainAt.cons partS575k17h17_40 (ChainAt.cons partS575k17h17_41 (ChainAt.cons partS575k17h17_42 (ChainAt.cons partS575k17h17_43 (ChainAt.cons partS575k17h17_44 (ChainAt.cons partS575k17h17_45 (chainS575k17h17_46)))))))))))

private theorem chainS575k17h17_24 : ChainAt true policyS575k17h17 17 17 87242 0 74958 :=
  ChainAt.split (mid:=37479) (ChainAt.cons partS575k17h17_25 (ChainAt.cons partS575k17h17_26 (chainS575k17h17_27))) (ChainAt.cons partS575k17h17_33 (ChainAt.cons partS575k17h17_34 (chainS575k17h17_35)))

private theorem partS575k17h17_47 : entry true policyS575k17h17 17 17 98259 94884 5 1150903 74958 149916 = true := by
  decide +kernel

private theorem partS575k17h17_48 : entry true policyS575k17h17 17 17 94884 92575 5 1123457 74958 149916 = true := by
  decide +kernel

private theorem partS575k17h17_49 : entry true policyS575k17h17 17 17 92575 91165 5 1104223 74958 149916 = true := by
  decide +kernel

private theorem partS575k17h17_50 : entry true policyS575k17h17 17 17 91165 90077 5 1092285 74958 149916 = true := by
  decide +kernel

private theorem partS575k17h17_51 : entry true policyS575k17h17 17 17 90077 89352 5 1082967 74958 149916 = true := by
  decide +kernel

private theorem partS575k17h17_52 : entry true policyS575k17h17 17 17 89352 88798 5 1076707 74958 149916 = true := by
  decide +kernel

private theorem partS575k17h17_53 : entry true policyS575k17h17 17 17 88798 88464 5 1071893 74958 149916 = true := by
  decide +kernel

private theorem partS575k17h17_55 : entry true policyS575k17h17 17 17 88464 86035 5 1068979 74958 112437 = true := by
  decide +kernel

private theorem partS575k17h17_56 : entry true policyS575k17h17 17 17 86035 84401 5 1047503 74958 112437 = true := by
  decide +kernel

private theorem partS575k17h17_57 : entry true policyS575k17h17 17 17 84401 83204 5 1032761 74958 112437 = true := by
  decide +kernel

private theorem partS575k17h17_58 : entry true policyS575k17h17 17 17 83204 82399 5 1021803 74958 112437 = true := by
  decide +kernel

private theorem partS575k17h17_59 : entry true policyS575k17h17 17 17 82399 81869 5 1014355 74958 112437 = true := by
  decide +kernel

private theorem partS575k17h17_60 : entry true policyS575k17h17 17 17 81869 81498 5 1009415 74958 112437 = true := by
  decide +kernel

private theorem partS575k17h17_61 : entry true policyS575k17h17 17 17 81498 81275 5 1005941 74958 112437 = true := by
  decide +kernel

private theorem partS575k17h17_63 : entry true policyS575k17h17 17 17 81275 78885 4 448421452266 74958 93697 = true := by
  decide +kernel

private theorem partS575k17h17_64 : entry true policyS575k17h17 17 17 78885 75632 4 457917438972 74958 93697 = true := by
  decide +kernel

private theorem partS575k17h17_65 : entry true policyS575k17h17 17 17 75632 71272 4 470913419904 74958 93697 = true := by
  decide +kernel

private theorem partS575k17h17_66 : entry true policyS575k17h17 17 17 71272 65341 4 488465392332 74958 93697 = true := by
  decide +kernel

private theorem partS575k17h17_67 : entry true policyS575k17h17 17 17 65341 57212 4 512597350324 74958 93697 = true := by
  decide +kernel

private theorem partS575k17h17_68 : entry true policyS575k17h17 17 17 57212 45856 4 546163281142 74958 93697 = true := by
  decide +kernel

private theorem partS575k17h17_69 : entry true policyS575k17h17 17 17 45856 28700 4 549036 74958 93697 = true := by
  decide +kernel

private theorem chainS575k17h17_70 : ChainAt true policyS575k17h17 17 17 28700 74958 93697 :=
  ChainAt.close (by decide +kernel : min 93697 (Maple.exteriorCost 28700) < 74958)

private theorem partS575k17h17_71 : entry true policyS575k17h17 17 17 81275 79175 5 956373 93697 112437 = true := by
  decide +kernel

private theorem partS575k17h17_72 : entry true policyS575k17h17 17 17 79175 77691 5 934103 93697 112437 = true := by
  decide +kernel

private theorem partS575k17h17_73 : entry true policyS575k17h17 17 17 77691 75651 4 393769311720 93697 112437 = true := by
  decide +kernel

private theorem partS575k17h17_74 : entry true policyS575k17h17 17 17 75651 72875 4 401851296996 93697 112437 = true := by
  decide +kernel

private theorem partS575k17h17_75 : entry true policyS575k17h17 17 17 72875 69054 4 412903275774 93697 112437 = true := by
  decide +kernel

private theorem partS575k17h17_76 : entry true policyS575k17h17 17 17 69054 63775 4 428217243944 93697 112437 = true := by
  decide +kernel

private theorem partS575k17h17_77 : entry true policyS575k17h17 17 17 63775 56430 4 449569193592 93697 112437 = true := by
  decide +kernel

private theorem partS575k17h17_78 : entry true policyS575k17h17 17 17 56430 45781 4 479667104646 93697 112437 = true := by
  decide +kernel

private theorem partS575k17h17_79 : entry true policyS575k17h17 17 17 45781 22313 5 480092805298 93697 112437 = true := by
  decide +kernel

private theorem chainS575k17h17_80 : ChainAt true policyS575k17h17 17 17 22313 93697 112437 :=
  ChainAt.close (by decide +kernel : min 112437 (Maple.exteriorCost 22313) < 93697)

private theorem chainS575k17h17_78 : ChainAt true policyS575k17h17 17 17 56430 93697 112437 :=
  ChainAt.cons partS575k17h17_78 (ChainAt.cons partS575k17h17_79 (chainS575k17h17_80))

private theorem chainS575k17h17_62 : ChainAt true policyS575k17h17 17 17 81275 74958 112437 :=
  ChainAt.split (mid:=93697) (ChainAt.cons partS575k17h17_63 (ChainAt.cons partS575k17h17_64 (ChainAt.cons partS575k17h17_65 (ChainAt.cons partS575k17h17_66 (ChainAt.cons partS575k17h17_67 (ChainAt.cons partS575k17h17_68 (ChainAt.cons partS575k17h17_69 (chainS575k17h17_70)))))))) (ChainAt.cons partS575k17h17_71 (ChainAt.cons partS575k17h17_72 (ChainAt.cons partS575k17h17_73 (ChainAt.cons partS575k17h17_74 (ChainAt.cons partS575k17h17_75 (ChainAt.cons partS575k17h17_76 (ChainAt.cons partS575k17h17_77 (chainS575k17h17_78))))))))

private theorem chainS575k17h17_56 : ChainAt true policyS575k17h17 17 17 86035 74958 112437 :=
  ChainAt.cons partS575k17h17_56 (ChainAt.cons partS575k17h17_57 (ChainAt.cons partS575k17h17_58 (ChainAt.cons partS575k17h17_59 (ChainAt.cons partS575k17h17_60 (ChainAt.cons partS575k17h17_61 (chainS575k17h17_62))))))

private theorem partS575k17h17_81 : entry true policyS575k17h17 17 17 88464 85318 5 981045 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_82 : entry true policyS575k17h17 17 17 85318 83015 5 946829 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_83 : entry true policyS575k17h17 17 17 83015 81040 5 920709 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_84 : entry true policyS575k17h17 17 17 81040 79485 5 897499 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_85 : entry true policyS575k17h17 17 17 79485 78295 5 878641 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_86 : entry true policyS575k17h17 17 17 78295 77396 5 863833 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_87 : entry true policyS575k17h17 17 17 77396 76673 5 852411 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_88 : entry true policyS575k17h17 17 17 76673 75843 5 843073 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_89 : entry true policyS575k17h17 17 17 75843 75117 5 832175 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_90 : entry true policyS575k17h17 17 17 75117 74542 5 822477 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_91 : entry true policyS575k17h17 17 17 74542 74041 5 814683 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_92 : entry true policyS575k17h17 17 17 74041 73622 5 807807 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_93 : entry true policyS575k17h17 17 17 73622 73267 5 801993 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_94 : entry true policyS575k17h17 17 17 73267 72996 5 797019 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_95 : entry true policyS575k17h17 17 17 72996 72749 5 793195 112437 149916 = true := by
  decide +kernel

private theorem partS575k17h17_97 : entry true policyS575k17h17 17 17 72749 70052 4 344877134560 112437 131176 = true := by
  decide +kernel

private theorem partS575k17h17_98 : entry true policyS575k17h17 17 17 70052 66190 4 355575105404 112437 131176 = true := by
  decide +kernel

private theorem partS575k17h17_99 : entry true policyS575k17h17 17 17 66190 60616 4 370995057760 112437 131176 = true := by
  decide +kernel

private theorem partS575k17h17_100 : entry true policyS575k17h17 17 17 60616 51272 5 351164927296 112437 131176 = true := by
  decide +kernel

private theorem chainS575k17h17_101 : ChainAt true policyS575k17h17 17 17 51272 112437 131176 :=
  ChainAt.close (by decide +kernel : min 131176 (Maple.exteriorCost 51272) < 112437)

private theorem partS575k17h17_102 : entry true policyS575k17h17 17 17 72749 68729 5 694121 131176 149916 = true := by
  decide +kernel

private theorem partS575k17h17_103 : entry true policyS575k17h17 17 17 68729 63111 5 251464862414 131176 149916 = true := by
  decide +kernel

private theorem partS575k17h17_104 : entry true policyS575k17h17 17 17 63111 48994 5 273340710074 131176 149916 = true := by
  decide +kernel

private theorem chainS575k17h17_105 : ChainAt true policyS575k17h17 17 17 48994 131176 149916 :=
  ChainAt.close (by decide +kernel : min 149916 (Maple.exteriorCost 48994) < 131176)

private theorem chainS575k17h17_96 : ChainAt true policyS575k17h17 17 17 72749 112437 149916 :=
  ChainAt.split (mid:=131176) (ChainAt.cons partS575k17h17_97 (ChainAt.cons partS575k17h17_98 (ChainAt.cons partS575k17h17_99 (ChainAt.cons partS575k17h17_100 (chainS575k17h17_101))))) (ChainAt.cons partS575k17h17_102 (ChainAt.cons partS575k17h17_103 (ChainAt.cons partS575k17h17_104 (chainS575k17h17_105))))

private theorem chainS575k17h17_82 : ChainAt true policyS575k17h17 17 17 85318 112437 149916 :=
  ChainAt.cons partS575k17h17_82 (ChainAt.cons partS575k17h17_83 (ChainAt.cons partS575k17h17_84 (ChainAt.cons partS575k17h17_85 (ChainAt.cons partS575k17h17_86 (ChainAt.cons partS575k17h17_87 (ChainAt.cons partS575k17h17_88 (ChainAt.cons partS575k17h17_89 (ChainAt.cons partS575k17h17_90 (ChainAt.cons partS575k17h17_91 (ChainAt.cons partS575k17h17_92 (ChainAt.cons partS575k17h17_93 (ChainAt.cons partS575k17h17_94 (ChainAt.cons partS575k17h17_95 (chainS575k17h17_96))))))))))))))

private theorem chainS575k17h17_54 : ChainAt true policyS575k17h17 17 17 88464 74958 149916 :=
  ChainAt.split (mid:=112437) (ChainAt.cons partS575k17h17_55 (chainS575k17h17_56)) (ChainAt.cons partS575k17h17_81 (chainS575k17h17_82))

private theorem chainS575k17h17_17 : ChainAt true policyS575k17h17 17 17 98259 0 149916 :=
  ChainAt.split (mid:=74958) (ChainAt.cons partS575k17h17_18 (ChainAt.cons partS575k17h17_19 (ChainAt.cons partS575k17h17_20 (ChainAt.cons partS575k17h17_21 (ChainAt.cons partS575k17h17_22 (ChainAt.cons partS575k17h17_23 (chainS575k17h17_24))))))) (ChainAt.cons partS575k17h17_47 (ChainAt.cons partS575k17h17_48 (ChainAt.cons partS575k17h17_49 (ChainAt.cons partS575k17h17_50 (ChainAt.cons partS575k17h17_51 (ChainAt.cons partS575k17h17_52 (ChainAt.cons partS575k17h17_53 (chainS575k17h17_54))))))))

private theorem chainS575k17h17_13 : ChainAt true policyS575k17h17 17 17 101880 0 149916 :=
  ChainAt.cons partS575k17h17_13 (ChainAt.cons partS575k17h17_14 (ChainAt.cons partS575k17h17_15 (ChainAt.cons partS575k17h17_16 (chainS575k17h17_17))))

private theorem partS575k17h17_106 : entry true policyS575k17h17 17 17 127441 116707 4 1267515 149916 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_107 : entry true policyS575k17h17 17 17 116707 109255 4 1173909 149916 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_108 : entry true policyS575k17h17 17 17 109255 103357 5 1102501 149916 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_109 : entry true policyS575k17h17 17 17 103357 97910 5 1041099 149916 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_110 : entry true policyS575k17h17 17 17 97910 92742 5 979459 149916 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_111 : entry true policyS575k17h17 17 17 92742 87750 5 915261 149916 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_112 : entry true policyS575k17h17 17 17 87750 82461 5 846089 149916 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_113 : entry true policyS575k17h17 17 17 82461 76365 5 761543 149916 1000000 = true := by
  decide +kernel

private theorem partS575k17h17_114 : entry true policyS575k17h17 17 17 76365 68479 5 638621 149916 1000000 = true := by
  decide +kernel

private theorem chainS575k17h17_115 : ChainAt true policyS575k17h17 17 17 68479 149916 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 68479) < 149916)

private theorem chainS575k17h17_110 : ChainAt true policyS575k17h17 17 17 97910 149916 1000000 :=
  ChainAt.cons partS575k17h17_110 (ChainAt.cons partS575k17h17_111 (ChainAt.cons partS575k17h17_112 (ChainAt.cons partS575k17h17_113 (ChainAt.cons partS575k17h17_114 (chainS575k17h17_115)))))

private theorem chainS575k17h17_8 : ChainAt true policyS575k17h17 17 17 127441 0 1000000 :=
  ChainAt.split (mid:=149916) (ChainAt.cons partS575k17h17_9 (ChainAt.cons partS575k17h17_10 (ChainAt.cons partS575k17h17_11 (ChainAt.cons partS575k17h17_12 (chainS575k17h17_13))))) (ChainAt.cons partS575k17h17_106 (ChainAt.cons partS575k17h17_107 (ChainAt.cons partS575k17h17_108 (ChainAt.cons partS575k17h17_109 (chainS575k17h17_110)))))

private theorem coverS575k17h17 : Covers true policyS575k17h17 17 17 :=
  ChainAt.cons partS575k17h17_0 (ChainAt.cons partS575k17h17_1 (ChainAt.cons partS575k17h17_2 (ChainAt.cons partS575k17h17_3 (ChainAt.cons partS575k17h17_4 (ChainAt.cons partS575k17h17_5 (ChainAt.cons partS575k17h17_6 (ChainAt.cons partS575k17h17_7 (chainS575k17h17_8))))))))

theorem rangeS575k17h17 : Section true 575 589 17 17 :=
  section_of (p:=10546) (u:=101608) (P:=41973) coverS575k17h17 tollS575k17h17 gainS575k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
