module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 603, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k18h18 : Mid.Policy := ⟨575, 603, 8, 5, 11304, 102395, false⟩

private theorem gainS575k18h18 : WorstPoint.Gram.checkGain true 18 44747 575 29 = true := by
  decide +kernel

private theorem tollS575k18h18 : WorstPoint.crestToll policyS575k18h18 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k18h18_0 : entry true policyS575k18h18 18 18 254000 173082 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_1 : entry true policyS575k18h18 18 18 173082 159697 4 1667637 0 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_2 : entry true policyS575k18h18 18 18 159697 153516 4 1601997 0 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_3 : entry true policyS575k18h18 18 18 153516 150420 4 1570757 0 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_4 : entry true policyS575k18h18 18 18 150420 148966 4 1554873 0 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_5 : entry true policyS575k18h18 18 18 148966 148289 5 1547357 0 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_6 : entry true policyS575k18h18 18 18 148289 147960 5 1543845 0 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_8 : entry true policyS575k18h18 18 18 147960 137677 5 1542135 0 180563 = true := by
  decide +kernel

private theorem partS575k18h18_9 : entry true policyS575k18h18 18 18 137677 133546 5 1487707 0 180563 = true := by
  decide +kernel

private theorem partS575k18h18_10 : entry true policyS575k18h18 18 18 133546 131611 5 1465269 0 180563 = true := by
  decide +kernel

private theorem partS575k18h18_11 : entry true policyS575k18h18 18 18 131611 130862 5 1454641 0 180563 = true := by
  decide +kernel

private theorem partS575k18h18_12 : entry true policyS575k18h18 18 18 130862 130587 5 1450507 0 180563 = true := by
  decide +kernel

private theorem partS575k18h18_14 : entry true policyS575k18h18 18 18 130587 123326 5 1448985 0 90281 = true := by
  decide +kernel

private theorem partS575k18h18_15 : entry true policyS575k18h18 18 18 123326 117396 5 1408225 0 90281 = true := by
  decide +kernel

private theorem partS575k18h18_16 : entry true policyS575k18h18 18 18 117396 113090 5 1374035 0 90281 = true := by
  decide +kernel

private theorem partS575k18h18_17 : entry true policyS575k18h18 18 18 113090 110265 5 1348667 0 90281 = true := by
  decide +kernel

private theorem partS575k18h18_18 : entry true policyS575k18h18 18 18 110265 108511 5 1331759 0 90281 = true := by
  decide +kernel

private theorem partS575k18h18_19 : entry true policyS575k18h18 18 18 108511 107505 5 1321153 0 90281 = true := by
  decide +kernel

private theorem partS575k18h18_20 : entry true policyS575k18h18 18 18 107505 106964 5 1315031 0 90281 = true := by
  decide +kernel

private theorem partS575k18h18_21 : entry true policyS575k18h18 18 18 106964 106676 5 1311727 0 90281 = true := by
  decide +kernel

private theorem partS575k18h18_23 : entry true policyS575k18h18 18 18 106676 100735 4 615315925276 0 45140 = true := by
  decide +kernel

private theorem partS575k18h18_24 : entry true policyS575k18h18 18 18 100735 92997 4 638617911678 0 45140 = true := by
  decide +kernel

private theorem partS575k18h18_25 : entry true policyS575k18h18 18 18 92997 83127 4 669375892702 0 45140 = true := by
  decide +kernel

private theorem partS575k18h18_26 : entry true policyS575k18h18 18 18 83127 70635 4 709307866088 0 45140 = true := by
  decide +kernel

private theorem partS575k18h18_27 : entry true policyS575k18h18 18 18 70635 54971 4 761047827646 0 45140 = true := by
  decide +kernel

private theorem partS575k18h18_28 : entry true policyS575k18h18 18 18 54971 35160 4 827981769326 0 45140 = true := by
  decide +kernel

private theorem partS575k18h18_29 : entry true policyS575k18h18 18 18 35160 6545 4 753550 0 45140 = true := by
  decide +kernel

private theorem partS575k18h18_30 : entry true policyS575k18h18 18 18 6545 0 2 327116 0 45140 = true := by
  decide +kernel

private theorem chainS575k18h18_27 : ChainAt true policyS575k18h18 18 18 70635 0 45140 :=
  ChainAt.cons partS575k18h18_27 (ChainAt.cons partS575k18h18_28 (ChainAt.cons partS575k18h18_29 (ChainAt.endAt partS575k18h18_30)))

private theorem partS575k18h18_31 : entry true policyS575k18h18 18 18 106676 104698 5 1257341 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_32 : entry true policyS575k18h18 18 18 104698 102555 4 455245698904 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_33 : entry true policyS575k18h18 18 18 102555 99839 4 463459692110 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_34 : entry true policyS575k18h18 18 18 99839 96446 4 473917683258 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_35 : entry true policyS575k18h18 18 18 96446 92258 4 487057671794 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_36 : entry true policyS575k18h18 18 18 92258 87070 4 503391656972 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_37 : entry true policyS575k18h18 18 18 87070 80774 4 523811637478 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_38 : entry true policyS575k18h18 18 18 80774 73034 4 548869611892 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_39 : entry true policyS575k18h18 18 18 73034 63582 4 580113576994 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_40 : entry true policyS575k18h18 18 18 63582 52057 4 618955527818 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_41 : entry true policyS575k18h18 18 18 52057 35826 4 786570 45140 90281 = true := by
  decide +kernel

private theorem partS575k18h18_42 : entry true policyS575k18h18 18 18 35826 8636 4 563096 45140 90281 = true := by
  decide +kernel

private theorem chainS575k18h18_43 : ChainAt true policyS575k18h18 18 18 8636 45140 90281 :=
  ChainAt.close (by decide +kernel : min 90281 (Maple.exteriorCost 8636) < 45140)

private theorem chainS575k18h18_35 : ChainAt true policyS575k18h18 18 18 96446 45140 90281 :=
  ChainAt.cons partS575k18h18_35 (ChainAt.cons partS575k18h18_36 (ChainAt.cons partS575k18h18_37 (ChainAt.cons partS575k18h18_38 (ChainAt.cons partS575k18h18_39 (ChainAt.cons partS575k18h18_40 (ChainAt.cons partS575k18h18_41 (ChainAt.cons partS575k18h18_42 (chainS575k18h18_43))))))))

private theorem chainS575k18h18_22 : ChainAt true policyS575k18h18 18 18 106676 0 90281 :=
  ChainAt.split (mid:=45140) (ChainAt.cons partS575k18h18_23 (ChainAt.cons partS575k18h18_24 (ChainAt.cons partS575k18h18_25 (ChainAt.cons partS575k18h18_26 (chainS575k18h18_27))))) (ChainAt.cons partS575k18h18_31 (ChainAt.cons partS575k18h18_32 (ChainAt.cons partS575k18h18_33 (ChainAt.cons partS575k18h18_34 (chainS575k18h18_35)))))

private theorem partS575k18h18_44 : entry true policyS575k18h18 18 18 130587 122517 5 1367183 90281 180563 = true := by
  decide +kernel

private theorem partS575k18h18_45 : entry true policyS575k18h18 18 18 122517 117859 5 1311295 90281 180563 = true := by
  decide +kernel

private theorem partS575k18h18_46 : entry true policyS575k18h18 18 18 117859 115144 5 1277737 90281 180563 = true := by
  decide +kernel

private theorem partS575k18h18_47 : entry true policyS575k18h18 18 18 115144 113280 5 1257693 90281 180563 = true := by
  decide +kernel

private theorem partS575k18h18_48 : entry true policyS575k18h18 18 18 113280 112177 5 1243713 90281 180563 = true := by
  decide +kernel

private theorem partS575k18h18_49 : entry true policyS575k18h18 18 18 112177 111298 5 1235353 90281 180563 = true := by
  decide +kernel

private theorem partS575k18h18_50 : entry true policyS575k18h18 18 18 111298 110785 5 1228643 90281 180563 = true := by
  decide +kernel

private theorem partS575k18h18_51 : entry true policyS575k18h18 18 18 110785 110487 5 1224705 90281 180563 = true := by
  decide +kernel

private theorem partS575k18h18_53 : entry true policyS575k18h18 18 18 110487 107696 5 1222413 90281 135422 = true := by
  decide +kernel

private theorem partS575k18h18_54 : entry true policyS575k18h18 18 18 107696 106058 5 1200681 90281 135422 = true := by
  decide +kernel

private theorem partS575k18h18_55 : entry true policyS575k18h18 18 18 106058 105070 5 1187709 90281 135422 = true := by
  decide +kernel

private theorem partS575k18h18_56 : entry true policyS575k18h18 18 18 105070 104407 5 1179803 90281 135422 = true := by
  decide +kernel

private theorem partS575k18h18_57 : entry true policyS575k18h18 18 18 104407 103939 5 1174461 90281 135422 = true := by
  decide +kernel

private theorem partS575k18h18_58 : entry true policyS575k18h18 18 18 103939 103630 5 1170673 90281 135422 = true := by
  decide +kernel

private theorem partS575k18h18_60 : entry true policyS575k18h18 18 18 103630 101182 5 252601420764 90281 112851 = true := by
  decide +kernel

private theorem partS575k18h18_61 : entry true policyS575k18h18 18 18 101182 98073 5 261631409688 90281 112851 = true := by
  decide +kernel

private theorem partS575k18h18_62 : entry true policyS575k18h18 18 18 98073 94188 5 273155395056 90281 112851 = true := by
  decide +kernel

private theorem partS575k18h18_63 : entry true policyS575k18h18 18 18 94188 89275 5 287641375794 90281 112851 = true := by
  decide +kernel

private theorem partS575k18h18_64 : entry true policyS575k18h18 18 18 89275 83104 5 306101349682 90281 112851 = true := by
  decide +kernel

private theorem partS575k18h18_65 : entry true policyS575k18h18 18 18 83104 75285 5 329519313602 90281 112851 = true := by
  decide +kernel

private theorem partS575k18h18_66 : entry true policyS575k18h18 18 18 75285 65162 5 359573261220 90281 112851 = true := by
  decide +kernel

private theorem partS575k18h18_67 : entry true policyS575k18h18 18 18 65162 51860 5 399143177308 90281 112851 = true := by
  decide +kernel

private theorem partS575k18h18_68 : entry true policyS575k18h18 18 18 51860 31762 5 558392 90281 112851 = true := by
  decide +kernel

private theorem chainS575k18h18_69 : ChainAt true policyS575k18h18 18 18 31762 90281 112851 :=
  ChainAt.close (by decide +kernel : min 112851 (Maple.exteriorCost 31762) < 90281)

private theorem partS575k18h18_70 : entry true policyS575k18h18 18 18 103630 101836 5 1127107 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_71 : entry true policyS575k18h18 18 18 101836 100569 5 178331289308 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_72 : entry true policyS575k18h18 18 18 100569 98942 5 182969282374 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_73 : entry true policyS575k18h18 18 18 98942 96900 5 188939273256 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_74 : entry true policyS575k18h18 18 18 96900 94275 5 196457261452 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_75 : entry true policyS575k18h18 18 18 94275 90929 5 206159245638 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_76 : entry true policyS575k18h18 18 18 90929 86623 5 218591224332 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_77 : entry true policyS575k18h18 18 18 86623 81062 5 234695194730 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_78 : entry true policyS575k18h18 18 18 81062 73879 5 255675152064 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_79 : entry true policyS575k18h18 18 18 73879 64329 5 283085086926 112851 135422 = true := by
  decide +kernel

private theorem partS575k18h18_80 : entry true policyS575k18h18 18 18 64329 50770 5 320098970496 112851 135422 = true := by
  decide +kernel

private theorem chainS575k18h18_81 : ChainAt true policyS575k18h18 18 18 50770 112851 135422 :=
  ChainAt.close (by decide +kernel : min 135422 (Maple.exteriorCost 50770) < 112851)

private theorem chainS575k18h18_59 : ChainAt true policyS575k18h18 18 18 103630 90281 135422 :=
  ChainAt.split (mid:=112851) (ChainAt.cons partS575k18h18_60 (ChainAt.cons partS575k18h18_61 (ChainAt.cons partS575k18h18_62 (ChainAt.cons partS575k18h18_63 (ChainAt.cons partS575k18h18_64 (ChainAt.cons partS575k18h18_65 (ChainAt.cons partS575k18h18_66 (ChainAt.cons partS575k18h18_67 (ChainAt.cons partS575k18h18_68 (chainS575k18h18_69)))))))))) (ChainAt.cons partS575k18h18_70 (ChainAt.cons partS575k18h18_71 (ChainAt.cons partS575k18h18_72 (ChainAt.cons partS575k18h18_73 (ChainAt.cons partS575k18h18_74 (ChainAt.cons partS575k18h18_75 (ChainAt.cons partS575k18h18_76 (ChainAt.cons partS575k18h18_77 (ChainAt.cons partS575k18h18_78 (ChainAt.cons partS575k18h18_79 (ChainAt.cons partS575k18h18_80 (chainS575k18h18_81))))))))))))

private theorem chainS575k18h18_57 : ChainAt true policyS575k18h18 18 18 104407 90281 135422 :=
  ChainAt.cons partS575k18h18_57 (ChainAt.cons partS575k18h18_58 (chainS575k18h18_59))

private theorem partS575k18h18_82 : entry true policyS575k18h18 18 18 110487 107827 5 1144857 135422 180563 = true := by
  decide +kernel

private theorem partS575k18h18_83 : entry true policyS575k18h18 18 18 107827 106107 5 1120059 135422 180563 = true := by
  decide +kernel

private theorem partS575k18h18_84 : entry true policyS575k18h18 18 18 106107 104986 5 1103629 135422 180563 = true := by
  decide +kernel

private theorem partS575k18h18_85 : entry true policyS575k18h18 18 18 104986 104137 5 1092743 135422 180563 = true := by
  decide +kernel

private theorem partS575k18h18_86 : entry true policyS575k18h18 18 18 104137 103416 5 1084401 135422 180563 = true := by
  decide +kernel

private theorem partS575k18h18_87 : entry true policyS575k18h18 18 18 103416 102947 5 1077249 135422 180563 = true := by
  decide +kernel

private theorem partS575k18h18_88 : entry true policyS575k18h18 18 18 102947 102645 5 1072561 135422 180563 = true := by
  decide +kernel

private theorem partS575k18h18_90 : entry true policyS575k18h18 18 18 102645 100907 5 1069529 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_91 : entry true policyS575k18h18 18 18 100907 99665 5 1051847 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_92 : entry true policyS575k18h18 18 18 99665 98832 5 1038961 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_93 : entry true policyS575k18h18 18 18 98832 97974 5 109063139256 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_94 : entry true policyS575k18h18 18 18 97974 96880 5 112189133246 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_95 : entry true policyS575k18h18 18 18 96880 95461 5 116183125426 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_96 : entry true policyS575k18h18 18 18 95461 93584 5 121375115004 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_97 : entry true policyS575k18h18 18 18 93584 91175 5 128261100702 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_98 : entry true policyS575k18h18 18 18 91175 87975 5 137131081396 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_99 : entry true policyS575k18h18 18 18 87975 83720 5 148969053862 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_100 : entry true policyS575k18h18 18 18 83720 77935 5 164811013186 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_101 : entry true policyS575k18h18 18 18 77935 69881 5 186538947658 135422 157992 = true := by
  decide +kernel

private theorem partS575k18h18_102 : entry true policyS575k18h18 18 18 69881 56104 5 217166820270 135422 157992 = true := by
  decide +kernel

private theorem chainS575k18h18_103 : ChainAt true policyS575k18h18 18 18 56104 135422 157992 :=
  ChainAt.close (by decide +kernel : min 157992 (Maple.exteriorCost 56104) < 135422)

private theorem chainS575k18h18_100 : ChainAt true policyS575k18h18 18 18 83720 135422 157992 :=
  ChainAt.cons partS575k18h18_100 (ChainAt.cons partS575k18h18_101 (ChainAt.cons partS575k18h18_102 (chainS575k18h18_103)))

private theorem partS575k18h18_104 : entry true policyS575k18h18 18 18 102645 100180 5 1011037 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_105 : entry true policyS575k18h18 18 18 100180 98357 5 981909 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_106 : entry true policyS575k18h18 18 18 98357 96985 5 959513 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_107 : entry true policyS575k18h18 18 18 96985 95917 5 942127 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_108 : entry true policyS575k18h18 18 18 95917 94665 5 40024968274 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_109 : entry true policyS575k18h18 18 18 94665 92947 5 44572956140 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_110 : entry true policyS575k18h18 18 18 92947 90633 5 50826938706 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_111 : entry true policyS575k18h18 18 18 90633 87476 5 59276913596 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_112 : entry true policyS575k18h18 18 18 87476 82821 5 70860875666 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_113 : entry true policyS575k18h18 18 18 82821 75914 5 88054808854 157992 180563 = true := by
  decide +kernel

private theorem partS575k18h18_114 : entry true policyS575k18h18 18 18 75914 60812 5 113822658114 157992 180563 = true := by
  decide +kernel

private theorem chainS575k18h18_115 : ChainAt true policyS575k18h18 18 18 60812 157992 180563 :=
  ChainAt.close (by decide +kernel : min 180563 (Maple.exteriorCost 60812) < 157992)

private theorem chainS575k18h18_114 : ChainAt true policyS575k18h18 18 18 75914 157992 180563 :=
  ChainAt.cons partS575k18h18_114 (chainS575k18h18_115)

private theorem chainS575k18h18_89 : ChainAt true policyS575k18h18 18 18 102645 135422 180563 :=
  ChainAt.split (mid:=157992) (ChainAt.cons partS575k18h18_90 (ChainAt.cons partS575k18h18_91 (ChainAt.cons partS575k18h18_92 (ChainAt.cons partS575k18h18_93 (ChainAt.cons partS575k18h18_94 (ChainAt.cons partS575k18h18_95 (ChainAt.cons partS575k18h18_96 (ChainAt.cons partS575k18h18_97 (ChainAt.cons partS575k18h18_98 (ChainAt.cons partS575k18h18_99 (chainS575k18h18_100))))))))))) (ChainAt.cons partS575k18h18_104 (ChainAt.cons partS575k18h18_105 (ChainAt.cons partS575k18h18_106 (ChainAt.cons partS575k18h18_107 (ChainAt.cons partS575k18h18_108 (ChainAt.cons partS575k18h18_109 (ChainAt.cons partS575k18h18_110 (ChainAt.cons partS575k18h18_111 (ChainAt.cons partS575k18h18_112 (ChainAt.cons partS575k18h18_113 (chainS575k18h18_114)))))))))))

private theorem chainS575k18h18_86 : ChainAt true policyS575k18h18 18 18 104137 135422 180563 :=
  ChainAt.cons partS575k18h18_86 (ChainAt.cons partS575k18h18_87 (ChainAt.cons partS575k18h18_88 (chainS575k18h18_89)))

private theorem chainS575k18h18_52 : ChainAt true policyS575k18h18 18 18 110487 90281 180563 :=
  ChainAt.split (mid:=135422) (ChainAt.cons partS575k18h18_53 (ChainAt.cons partS575k18h18_54 (ChainAt.cons partS575k18h18_55 (ChainAt.cons partS575k18h18_56 (chainS575k18h18_57))))) (ChainAt.cons partS575k18h18_82 (ChainAt.cons partS575k18h18_83 (ChainAt.cons partS575k18h18_84 (ChainAt.cons partS575k18h18_85 (chainS575k18h18_86)))))

private theorem chainS575k18h18_13 : ChainAt true policyS575k18h18 18 18 130587 0 180563 :=
  ChainAt.split (mid:=90281) (ChainAt.cons partS575k18h18_14 (ChainAt.cons partS575k18h18_15 (ChainAt.cons partS575k18h18_16 (ChainAt.cons partS575k18h18_17 (ChainAt.cons partS575k18h18_18 (ChainAt.cons partS575k18h18_19 (ChainAt.cons partS575k18h18_20 (ChainAt.cons partS575k18h18_21 (chainS575k18h18_22))))))))) (ChainAt.cons partS575k18h18_44 (ChainAt.cons partS575k18h18_45 (ChainAt.cons partS575k18h18_46 (ChainAt.cons partS575k18h18_47 (ChainAt.cons partS575k18h18_48 (ChainAt.cons partS575k18h18_49 (ChainAt.cons partS575k18h18_50 (ChainAt.cons partS575k18h18_51 (chainS575k18h18_52)))))))))

private theorem partS575k18h18_116 : entry true policyS575k18h18 18 18 147960 138638 5 1390927 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_117 : entry true policyS575k18h18 18 18 138638 131643 5 1315489 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_118 : entry true policyS575k18h18 18 18 131643 126078 5 1254691 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_119 : entry true policyS575k18h18 18 18 126078 121382 5 1203181 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_120 : entry true policyS575k18h18 18 18 121382 117687 5 1157115 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_121 : entry true policyS575k18h18 18 18 117687 114473 5 1118893 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_122 : entry true policyS575k18h18 18 18 114473 111592 5 1083997 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_123 : entry true policyS575k18h18 18 18 111592 108954 5 1051209 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_124 : entry true policyS575k18h18 18 18 108954 106563 5 1019751 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_125 : entry true policyS575k18h18 18 18 106563 104391 5 989871 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_126 : entry true policyS575k18h18 18 18 104391 101980 5 961433 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_127 : entry true policyS575k18h18 18 18 101980 99590 5 928187 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_128 : entry true policyS575k18h18 18 18 99590 97159 5 893171 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_129 : entry true policyS575k18h18 18 18 97159 94591 5 854997 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_130 : entry true policyS575k18h18 18 18 94591 91483 5 811139 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_131 : entry true policyS575k18h18 18 18 91483 87529 5 751466 180563 1000000 = true := by
  decide +kernel

private theorem partS575k18h18_132 : entry true policyS575k18h18 18 18 87529 78810 5 658528 180563 1000000 = true := by
  decide +kernel

private theorem chainS575k18h18_133 : ChainAt true policyS575k18h18 18 18 78810 180563 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 78810) < 180563)

private theorem chainS575k18h18_121 : ChainAt true policyS575k18h18 18 18 117687 180563 1000000 :=
  ChainAt.cons partS575k18h18_121 (ChainAt.cons partS575k18h18_122 (ChainAt.cons partS575k18h18_123 (ChainAt.cons partS575k18h18_124 (ChainAt.cons partS575k18h18_125 (ChainAt.cons partS575k18h18_126 (ChainAt.cons partS575k18h18_127 (ChainAt.cons partS575k18h18_128 (ChainAt.cons partS575k18h18_129 (ChainAt.cons partS575k18h18_130 (ChainAt.cons partS575k18h18_131 (ChainAt.cons partS575k18h18_132 (chainS575k18h18_133))))))))))))

private theorem chainS575k18h18_7 : ChainAt true policyS575k18h18 18 18 147960 0 1000000 :=
  ChainAt.split (mid:=180563) (ChainAt.cons partS575k18h18_8 (ChainAt.cons partS575k18h18_9 (ChainAt.cons partS575k18h18_10 (ChainAt.cons partS575k18h18_11 (ChainAt.cons partS575k18h18_12 (chainS575k18h18_13)))))) (ChainAt.cons partS575k18h18_116 (ChainAt.cons partS575k18h18_117 (ChainAt.cons partS575k18h18_118 (ChainAt.cons partS575k18h18_119 (ChainAt.cons partS575k18h18_120 (chainS575k18h18_121))))))

private theorem coverS575k18h18 : Covers true policyS575k18h18 18 18 :=
  ChainAt.cons partS575k18h18_0 (ChainAt.cons partS575k18h18_1 (ChainAt.cons partS575k18h18_2 (ChainAt.cons partS575k18h18_3 (ChainAt.cons partS575k18h18_4 (ChainAt.cons partS575k18h18_5 (ChainAt.cons partS575k18h18_6 (chainS575k18h18_7)))))))

theorem rangeS575k18h18 : Section true 575 603 18 18 :=
  section_of (p:=11304) (u:=102395) (P:=44747) coverS575k18h18 tollS575k18h18 gainS575k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
