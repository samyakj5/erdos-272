module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 590 to 596, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL590k18h18 : Mid.Policy := ⟨590, 596, 8, 5, 10138, 103459, false⟩

private theorem gainL590k18h18 : WorstPoint.Gram.checkGain true 17 43074 590 7 = true := by
  decide +kernel

private theorem tollL590k18h18 : WorstPoint.crestToll policyL590k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL590k18h18_0 : entry false policyL590k18h18 18 18 254000 163255 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_1 : entry false policyL590k18h18 18 18 163255 146399 4 1619705 0 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_2 : entry false policyL590k18h18 18 18 146399 138278 4 1533997 0 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_3 : entry false policyL590k18h18 18 18 138278 134139 4 1490941 0 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_4 : entry false policyL590k18h18 18 18 134139 132094 4 1468511 0 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_5 : entry false policyL590k18h18 18 18 132094 130982 4 1457301 0 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_6 : entry false policyL590k18h18 18 18 130982 130455 4 1451169 0 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_7 : entry false policyL590k18h18 18 18 130455 130128 4 1448255 0 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_9 : entry false policyL590k18h18 18 18 130128 121328 4 1446443 0 153775 = true := by
  decide +kernel

private theorem partL590k18h18_10 : entry false policyL590k18h18 18 18 121328 113663 4 1396799 0 153775 = true := by
  decide +kernel

private theorem partL590k18h18_11 : entry false policyL590k18h18 18 18 113663 108549 5 1352069 0 153775 = true := by
  decide +kernel

private theorem partL590k18h18_12 : entry false policyL590k18h18 18 18 108549 105502 5 1321383 0 153775 = true := by
  decide +kernel

private theorem partL590k18h18_13 : entry false policyL590k18h18 18 18 105502 103418 5 1302755 0 153775 = true := by
  decide +kernel

private theorem partL590k18h18_14 : entry false policyL590k18h18 18 18 103418 102233 5 1289859 0 153775 = true := by
  decide +kernel

private theorem partL590k18h18_15 : entry false policyL590k18h18 18 18 102233 101562 5 1282467 0 153775 = true := by
  decide +kernel

private theorem partL590k18h18_16 : entry false policyL590k18h18 18 18 101562 101207 5 1278263 0 153775 = true := by
  decide +kernel

private theorem partL590k18h18_18 : entry false policyL590k18h18 18 18 101207 96642 5 1276033 0 76887 = true := by
  decide +kernel

private theorem partL590k18h18_19 : entry false policyL590k18h18 18 18 96642 93848 5 1247003 0 76887 = true := by
  decide +kernel

private theorem partL590k18h18_20 : entry false policyL590k18h18 18 18 93848 92125 5 1228897 0 76887 = true := by
  decide +kernel

private theorem partL590k18h18_21 : entry false policyL590k18h18 18 18 92125 91192 5 1217597 0 76887 = true := by
  decide +kernel

private theorem partL590k18h18_22 : entry false policyL590k18h18 18 18 91192 90512 5 1211433 0 76887 = true := by
  decide +kernel

private theorem partL590k18h18_23 : entry false policyL590k18h18 18 18 90512 90129 5 1206921 0 76887 = true := by
  decide +kernel

private theorem partL590k18h18_25 : entry false policyL590k18h18 18 18 90129 85101 4 699775904144 0 38443 = true := by
  decide +kernel

private theorem partL590k18h18_26 : entry false policyL590k18h18 18 18 85101 78259 4 720333890726 0 38443 = true := by
  decide +kernel

private theorem partL590k18h18_27 : entry false policyL590k18h18 18 18 78259 69062 4 748661871164 0 38443 = true := by
  decide +kernel

private theorem partL590k18h18_28 : entry false policyL590k18h18 18 18 69062 56727 4 787413842108 0 38443 = true := by
  decide +kernel

private theorem partL590k18h18_29 : entry false policyL590k18h18 18 18 56727 40027 4 840679796886 0 38443 = true := by
  decide +kernel

private theorem partL590k18h18_30 : entry false policyL590k18h18 18 18 40027 16505 4 803780 0 38443 = true := by
  decide +kernel

private theorem partL590k18h18_31 : entry false policyL590k18h18 18 18 16505 0 2 517398 0 38443 = true := by
  decide +kernel

private theorem chainL590k18h18_27 : ChainAt false policyL590k18h18 18 18 78259 0 38443 :=
  ChainAt.cons partL590k18h18_27 (ChainAt.cons partL590k18h18_28 (ChainAt.cons partL590k18h18_29 (ChainAt.cons partL590k18h18_30 (ChainAt.endAt partL590k18h18_31))))

private theorem partL590k18h18_32 : entry false policyL590k18h18 18 18 90129 88081 5 1148307 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_33 : entry false policyL590k18h18 18 18 88081 86384 4 563285696136 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_34 : entry false policyL590k18h18 18 18 86384 84169 4 570081689954 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_35 : entry false policyL590k18h18 18 18 84169 81222 4 578987681670 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_36 : entry false policyL590k18h18 18 18 81222 77368 4 590899670254 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_37 : entry false policyL590k18h18 18 18 77368 72355 4 606587654586 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_38 : entry false policyL590k18h18 18 18 72355 65795 4 627181632806 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_39 : entry false policyL590k18h18 18 18 65795 57235 4 654467601516 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_40 : entry false policyL590k18h18 18 18 57235 46054 4 690669554728 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_41 : entry false policyL590k18h18 18 18 46054 29101 4 740118 38443 76887 = true := by
  decide +kernel

private theorem partL590k18h18_42 : entry false policyL590k18h18 18 18 29101 0 4 485346 38443 76887 = true := by
  decide +kernel

private theorem chainL590k18h18_34 : ChainAt false policyL590k18h18 18 18 86384 38443 76887 :=
  ChainAt.cons partL590k18h18_34 (ChainAt.cons partL590k18h18_35 (ChainAt.cons partL590k18h18_36 (ChainAt.cons partL590k18h18_37 (ChainAt.cons partL590k18h18_38 (ChainAt.cons partL590k18h18_39 (ChainAt.cons partL590k18h18_40 (ChainAt.cons partL590k18h18_41 (ChainAt.endAt partL590k18h18_42))))))))

private theorem chainL590k18h18_24 : ChainAt false policyL590k18h18 18 18 90129 0 76887 :=
  ChainAt.split (mid:=38443) (ChainAt.cons partL590k18h18_25 (ChainAt.cons partL590k18h18_26 (chainL590k18h18_27))) (ChainAt.cons partL590k18h18_32 (ChainAt.cons partL590k18h18_33 (chainL590k18h18_34)))

private theorem partL590k18h18_43 : entry false policyL590k18h18 18 18 101207 98016 5 1171121 76887 153775 = true := by
  decide +kernel

private theorem partL590k18h18_44 : entry false policyL590k18h18 18 18 98016 95749 5 1145621 76887 153775 = true := by
  decide +kernel

private theorem partL590k18h18_45 : entry false policyL590k18h18 18 18 95749 94267 5 1127097 76887 153775 = true := by
  decide +kernel

private theorem partL590k18h18_46 : entry false policyL590k18h18 18 18 94267 93265 5 1114795 76887 153775 = true := by
  decide +kernel

private theorem partL590k18h18_47 : entry false policyL590k18h18 18 18 93265 92660 5 1106385 76887 153775 = true := by
  decide +kernel

private theorem partL590k18h18_48 : entry false policyL590k18h18 18 18 92660 92274 5 1101273 76887 153775 = true := by
  decide +kernel

private theorem partL590k18h18_49 : entry false policyL590k18h18 18 18 92274 92031 5 1097995 76887 153775 = true := by
  decide +kernel

private theorem partL590k18h18_51 : entry false policyL590k18h18 18 18 92031 89591 5 1095927 76887 115331 = true := by
  decide +kernel

private theorem partL590k18h18_52 : entry false policyL590k18h18 18 18 89591 87936 5 1074895 76887 115331 = true := by
  decide +kernel

private theorem partL590k18h18_53 : entry false policyL590k18h18 18 18 87936 86861 5 1060351 76887 115331 = true := by
  decide +kernel

private theorem partL590k18h18_54 : entry false policyL590k18h18 18 18 86861 86140 5 1050777 76887 115331 = true := by
  decide +kernel

private theorem partL590k18h18_55 : entry false policyL590k18h18 18 18 86140 85713 5 1044299 76887 115331 = true := by
  decide +kernel

private theorem partL590k18h18_56 : entry false policyL590k18h18 18 18 85713 85433 5 1040439 76887 115331 = true := by
  decide +kernel

private theorem partL590k18h18_58 : entry false policyL590k18h18 18 18 85433 82679 4 431337469234 76887 96109 = true := by
  decide +kernel

private theorem partL590k18h18_59 : entry false policyL590k18h18 18 18 82679 78954 4 442217454728 76887 96109 = true := by
  decide +kernel

private theorem partL590k18h18_60 : entry false policyL590k18h18 18 18 78954 73981 4 457029433956 76887 96109 = true := by
  decide +kernel

private theorem partL590k18h18_61 : entry false policyL590k18h18 18 18 73981 67296 4 476973403832 76887 96109 = true := by
  decide +kernel

private theorem partL590k18h18_62 : entry false policyL590k18h18 18 18 67296 58255 4 504105358014 76887 96109 = true := by
  decide +kernel

private theorem partL590k18h18_63 : entry false policyL590k18h18 18 18 58255 45862 4 541409282328 76887 96109 = true := by
  decide +kernel

private theorem partL590k18h18_64 : entry false policyL590k18h18 18 18 45862 27027 4 534568 76887 96109 = true := by
  decide +kernel

private theorem chainL590k18h18_65 : ChainAt false policyL590k18h18 18 18 27027 76887 96109 :=
  ChainAt.close (by decide +kernel : min 96109 (Maple.exteriorCost 27027) < 76887)

private theorem partL590k18h18_66 : entry false policyL590k18h18 18 18 85433 83400 5 992601 96109 115331 = true := by
  decide +kernel

private theorem partL590k18h18_67 : entry false policyL590k18h18 18 18 83400 81751 4 368901340822 96109 115331 = true := by
  decide +kernel

private theorem partL590k18h18_68 : entry false policyL590k18h18 18 18 81751 79514 4 375373330108 96109 115331 = true := by
  decide +kernel

private theorem partL590k18h18_69 : entry false policyL590k18h18 18 18 79514 76550 4 384185314964 96109 115331 = true := by
  decide +kernel

private theorem partL590k18h18_70 : entry false policyL590k18h18 18 18 76550 72552 4 395923293702 96109 115331 = true := by
  decide +kernel

private theorem partL590k18h18_71 : entry false policyL590k18h18 18 18 72552 67130 4 411863262502 96109 115331 = true := by
  decide +kernel

private theorem partL590k18h18_72 : entry false policyL590k18h18 18 18 67130 59669 4 433687214356 96109 115331 = true := by
  decide +kernel

private theorem partL590k18h18_73 : entry false policyL590k18h18 18 18 59669 49063 5 422881090604 96109 115331 = true := by
  decide +kernel

private theorem partL590k18h18_74 : entry false policyL590k18h18 18 18 49063 27944 5 466040892168 96109 115331 = true := by
  decide +kernel

private theorem chainL590k18h18_75 : ChainAt false policyL590k18h18 18 18 27944 96109 115331 :=
  ChainAt.close (by decide +kernel : min 115331 (Maple.exteriorCost 27944) < 96109)

private theorem chainL590k18h18_74 : ChainAt false policyL590k18h18 18 18 49063 96109 115331 :=
  ChainAt.cons partL590k18h18_74 (chainL590k18h18_75)

private theorem chainL590k18h18_57 : ChainAt false policyL590k18h18 18 18 85433 76887 115331 :=
  ChainAt.split (mid:=96109) (ChainAt.cons partL590k18h18_58 (ChainAt.cons partL590k18h18_59 (ChainAt.cons partL590k18h18_60 (ChainAt.cons partL590k18h18_61 (ChainAt.cons partL590k18h18_62 (ChainAt.cons partL590k18h18_63 (ChainAt.cons partL590k18h18_64 (chainL590k18h18_65)))))))) (ChainAt.cons partL590k18h18_66 (ChainAt.cons partL590k18h18_67 (ChainAt.cons partL590k18h18_68 (ChainAt.cons partL590k18h18_69 (ChainAt.cons partL590k18h18_70 (ChainAt.cons partL590k18h18_71 (ChainAt.cons partL590k18h18_72 (ChainAt.cons partL590k18h18_73 (chainL590k18h18_74)))))))))

private theorem chainL590k18h18_52 : ChainAt false policyL590k18h18 18 18 89591 76887 115331 :=
  ChainAt.cons partL590k18h18_52 (ChainAt.cons partL590k18h18_53 (ChainAt.cons partL590k18h18_54 (ChainAt.cons partL590k18h18_55 (ChainAt.cons partL590k18h18_56 (chainL590k18h18_57)))))

private theorem partL590k18h18_76 : entry false policyL590k18h18 18 18 92031 89113 5 1010739 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_77 : entry false policyL590k18h18 18 18 89113 86856 5 980073 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_78 : entry false policyL590k18h18 18 18 86856 85231 5 955459 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_79 : entry false policyL590k18h18 18 18 85231 84066 5 937205 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_80 : entry false policyL590k18h18 18 18 84066 83160 5 923821 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_81 : entry false policyL590k18h18 18 18 83160 82269 5 913229 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_82 : entry false policyL590k18h18 18 18 82269 81549 5 902651 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_83 : entry false policyL590k18h18 18 18 81549 80991 5 893977 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_84 : entry false policyL590k18h18 18 18 80991 80556 5 887177 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_85 : entry false policyL590k18h18 18 18 80556 80255 5 881825 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_86 : entry false policyL590k18h18 18 18 80255 79984 5 878097 115331 153775 = true := by
  decide +kernel

private theorem partL590k18h18_88 : entry false policyL590k18h18 18 18 79984 78513 5 874721 115331 134553 = true := by
  decide +kernel

private theorem partL590k18h18_89 : entry false policyL590k18h18 18 18 78513 76682 4 318081174158 115331 134553 = true := by
  decide +kernel

private theorem partL590k18h18_90 : entry false policyL590k18h18 18 18 76682 74140 4 325271157330 115331 134553 = true := by
  decide +kernel

private theorem partL590k18h18_91 : entry false policyL590k18h18 18 18 74140 70530 5 295609092628 115331 134553 = true := by
  decide +kernel

private theorem partL590k18h18_92 : entry false policyL590k18h18 18 18 70530 65344 5 309651052780 115331 134553 = true := by
  decide +kernel

private theorem partL590k18h18_93 : entry false policyL590k18h18 18 18 65344 57371 5 329994983764 115331 134553 = true := by
  decide +kernel

private theorem partL590k18h18_94 : entry false policyL590k18h18 18 18 57371 40219 5 361676816060 115331 134553 = true := by
  decide +kernel

private theorem chainL590k18h18_95 : ChainAt false policyL590k18h18 18 18 40219 115331 134553 :=
  ChainAt.close (by decide +kernel : min 134553 (Maple.exteriorCost 40219) < 115331)

private theorem chainL590k18h18_91 : ChainAt false policyL590k18h18 18 18 74140 115331 134553 :=
  ChainAt.cons partL590k18h18_91 (ChainAt.cons partL590k18h18_92 (ChainAt.cons partL590k18h18_93 (ChainAt.cons partL590k18h18_94 (chainL590k18h18_95))))

private theorem partL590k18h18_96 : entry false policyL590k18h18 18 18 79984 76709 5 797725 134553 153775 = true := by
  decide +kernel

private theorem partL590k18h18_97 : entry false policyL590k18h18 18 18 76709 73727 5 745205 134553 153775 = true := by
  decide +kernel

private theorem partL590k18h18_98 : entry false policyL590k18h18 18 18 73727 69641 5 227902919596 134553 153775 = true := by
  decide +kernel

private theorem partL590k18h18_99 : entry false policyL590k18h18 18 18 69641 62097 5 243678848334 134553 153775 = true := by
  decide +kernel

private theorem chainL590k18h18_100 : ChainAt false policyL590k18h18 18 18 62097 134553 153775 :=
  ChainAt.close (by decide +kernel : min 153775 (Maple.exteriorCost 62097) < 134553)

private theorem chainL590k18h18_99 : ChainAt false policyL590k18h18 18 18 69641 134553 153775 :=
  ChainAt.cons partL590k18h18_99 (chainL590k18h18_100)

private theorem chainL590k18h18_87 : ChainAt false policyL590k18h18 18 18 79984 115331 153775 :=
  ChainAt.split (mid:=134553) (ChainAt.cons partL590k18h18_88 (ChainAt.cons partL590k18h18_89 (ChainAt.cons partL590k18h18_90 (chainL590k18h18_91)))) (ChainAt.cons partL590k18h18_96 (ChainAt.cons partL590k18h18_97 (ChainAt.cons partL590k18h18_98 (chainL590k18h18_99))))

private theorem chainL590k18h18_77 : ChainAt false policyL590k18h18 18 18 89113 115331 153775 :=
  ChainAt.cons partL590k18h18_77 (ChainAt.cons partL590k18h18_78 (ChainAt.cons partL590k18h18_79 (ChainAt.cons partL590k18h18_80 (ChainAt.cons partL590k18h18_81 (ChainAt.cons partL590k18h18_82 (ChainAt.cons partL590k18h18_83 (ChainAt.cons partL590k18h18_84 (ChainAt.cons partL590k18h18_85 (ChainAt.cons partL590k18h18_86 (chainL590k18h18_87))))))))))

private theorem chainL590k18h18_50 : ChainAt false policyL590k18h18 18 18 92031 76887 153775 :=
  ChainAt.split (mid:=115331) (ChainAt.cons partL590k18h18_51 (chainL590k18h18_52)) (ChainAt.cons partL590k18h18_76 (chainL590k18h18_77))

private theorem chainL590k18h18_17 : ChainAt false policyL590k18h18 18 18 101207 0 153775 :=
  ChainAt.split (mid:=76887) (ChainAt.cons partL590k18h18_18 (ChainAt.cons partL590k18h18_19 (ChainAt.cons partL590k18h18_20 (ChainAt.cons partL590k18h18_21 (ChainAt.cons partL590k18h18_22 (ChainAt.cons partL590k18h18_23 (chainL590k18h18_24))))))) (ChainAt.cons partL590k18h18_43 (ChainAt.cons partL590k18h18_44 (ChainAt.cons partL590k18h18_45 (ChainAt.cons partL590k18h18_46 (ChainAt.cons partL590k18h18_47 (ChainAt.cons partL590k18h18_48 (ChainAt.cons partL590k18h18_49 (chainL590k18h18_50))))))))

private theorem chainL590k18h18_13 : ChainAt false policyL590k18h18 18 18 105502 0 153775 :=
  ChainAt.cons partL590k18h18_13 (ChainAt.cons partL590k18h18_14 (ChainAt.cons partL590k18h18_15 (ChainAt.cons partL590k18h18_16 (chainL590k18h18_17))))

private theorem partL590k18h18_101 : entry false policyL590k18h18 18 18 130128 119974 4 1283911 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_102 : entry false policyL590k18h18 18 18 119974 113169 5 1196483 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_103 : entry false policyL590k18h18 18 18 113169 107364 5 1132701 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_104 : entry false policyL590k18h18 18 18 107364 102193 5 1074089 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_105 : entry false policyL590k18h18 18 18 102193 97398 5 1017797 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_106 : entry false policyL590k18h18 18 18 97398 92856 5 961259 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_107 : entry false policyL590k18h18 18 18 92856 88396 5 902741 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_108 : entry false policyL590k18h18 18 18 88396 83629 5 839005 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_109 : entry false policyL590k18h18 18 18 83629 78130 5 761007 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_110 : entry false policyL590k18h18 18 18 78130 71142 5 649391 153775 1000000 = true := by
  decide +kernel

private theorem partL590k18h18_111 : entry false policyL590k18h18 18 18 71142 55547 5 169024531650 153775 1000000 = true := by
  decide +kernel

private theorem chainL590k18h18_112 : ChainAt false policyL590k18h18 18 18 55547 153775 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 55547) < 153775)

private theorem chainL590k18h18_105 : ChainAt false policyL590k18h18 18 18 102193 153775 1000000 :=
  ChainAt.cons partL590k18h18_105 (ChainAt.cons partL590k18h18_106 (ChainAt.cons partL590k18h18_107 (ChainAt.cons partL590k18h18_108 (ChainAt.cons partL590k18h18_109 (ChainAt.cons partL590k18h18_110 (ChainAt.cons partL590k18h18_111 (chainL590k18h18_112)))))))

private theorem chainL590k18h18_8 : ChainAt false policyL590k18h18 18 18 130128 0 1000000 :=
  ChainAt.split (mid:=153775) (ChainAt.cons partL590k18h18_9 (ChainAt.cons partL590k18h18_10 (ChainAt.cons partL590k18h18_11 (ChainAt.cons partL590k18h18_12 (chainL590k18h18_13))))) (ChainAt.cons partL590k18h18_101 (ChainAt.cons partL590k18h18_102 (ChainAt.cons partL590k18h18_103 (ChainAt.cons partL590k18h18_104 (chainL590k18h18_105)))))

private theorem coverL590k18h18 : Covers false policyL590k18h18 18 18 :=
  ChainAt.cons partL590k18h18_0 (ChainAt.cons partL590k18h18_1 (ChainAt.cons partL590k18h18_2 (ChainAt.cons partL590k18h18_3 (ChainAt.cons partL590k18h18_4 (ChainAt.cons partL590k18h18_5 (ChainAt.cons partL590k18h18_6 (ChainAt.cons partL590k18h18_7 (chainL590k18h18_8))))))))

theorem rangeL590k18h18 : Section 590 596 18 18 :=
  section_of (p:=10138) (u:=103459) (P:=43074) coverL590k18h18 tollL590k18h18 gainL590k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
