module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 581 to 582, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL581k17h17 : Mid.Policy := ⟨581, 582, 8, 5, 9967, 102587, false⟩

private theorem gainL581k17h17 : WorstPoint.Gram.checkGain true 16 40065 581 2 = true := by
  decide +kernel

private theorem tollL581k17h17 : WorstPoint.crestToll policyL581k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL581k17h17_0 : entry false policyL581k17h17 17 17 254000 158918 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_1 : entry false policyL581k17h17 17 17 158918 140293 4 1598093 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_2 : entry false policyL581k17h17 17 17 140293 130555 4 1501741 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_3 : entry false policyL581k17h17 17 17 130555 125168 4 1448807 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_4 : entry false policyL581k17h17 17 17 125168 122316 4 1418675 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_5 : entry false policyL581k17h17 17 17 122316 115275 4 1402461 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_6 : entry false policyL581k17h17 17 17 115275 109575 4 1361599 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_7 : entry false policyL581k17h17 17 17 109575 105497 4 1327597 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_8 : entry false policyL581k17h17 17 17 105497 102681 4 1302725 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_9 : entry false policyL581k17h17 17 17 102681 100919 4 1285267 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_10 : entry false policyL581k17h17 17 17 100919 99735 4 1274223 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_11 : entry false policyL581k17h17 17 17 99735 98941 4 1266745 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_12 : entry false policyL581k17h17 17 17 98941 98462 4 1261707 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_13 : entry false policyL581k17h17 17 17 98462 98187 4 1258659 0 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_15 : entry false policyL581k17h17 17 17 98187 92182 4 1256905 0 110368 = true := by
  decide +kernel

private theorem partL581k17h17_16 : entry false policyL581k17h17 17 17 92182 88968 4 1217971 0 110368 = true := by
  decide +kernel

private theorem partL581k17h17_17 : entry false policyL581k17h17 17 17 88968 87475 4 1196613 0 110368 = true := by
  decide +kernel

private theorem partL581k17h17_18 : entry false policyL581k17h17 17 17 87475 86686 4 1186559 0 110368 = true := by
  decide +kernel

private theorem partL581k17h17_19 : entry false policyL581k17h17 17 17 86686 85998 4 1181211 0 110368 = true := by
  decide +kernel

private theorem partL581k17h17_20 : entry false policyL581k17h17 17 17 85998 85703 4 1176529 0 110368 = true := by
  decide +kernel

private theorem partL581k17h17_22 : entry false policyL581k17h17 17 17 85703 82572 4 1174515 0 55184 = true := by
  decide +kernel

private theorem partL581k17h17_23 : entry false policyL581k17h17 17 17 82572 80970 4 1152925 0 55184 = true := by
  decide +kernel

private theorem partL581k17h17_24 : entry false policyL581k17h17 17 17 80970 80203 4 1141721 0 55184 = true := by
  decide +kernel

private theorem partL581k17h17_25 : entry false policyL581k17h17 17 17 80203 79847 4 1136317 0 55184 = true := by
  decide +kernel

private theorem partL581k17h17_27 : entry false policyL581k17h17 17 17 79847 78025 4 1133801 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_28 : entry false policyL581k17h17 17 17 78025 77037 4 1120831 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_29 : entry false policyL581k17h17 17 17 77037 76183 4 756627870358 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_30 : entry false policyL581k17h17 17 17 76183 74931 4 760207867768 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_31 : entry false policyL581k17h17 17 17 74931 73075 4 765469863920 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_32 : entry false policyL581k17h17 17 17 73075 70314 4 773295858100 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_33 : entry false policyL581k17h17 17 17 70314 66230 4 784997849178 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_34 : entry false policyL581k17h17 17 17 66230 60156 4 802441835358 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_35 : entry false policyL581k17h17 17 17 60156 51154 4 828691813270 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_36 : entry false policyL581k17h17 17 17 51154 37657 4 868301776502 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_37 : entry false policyL581k17h17 17 17 37657 17004 4 929379709106 0 27592 = true := by
  decide +kernel

private theorem partL581k17h17_38 : entry false policyL581k17h17 17 17 17004 0 2 525108 0 27592 = true := by
  decide +kernel

private theorem chainL581k17h17_27 : ChainAt false policyL581k17h17 17 17 79847 0 27592 :=
  ChainAt.cons partL581k17h17_27 (ChainAt.cons partL581k17h17_28 (ChainAt.cons partL581k17h17_29 (ChainAt.cons partL581k17h17_30 (ChainAt.cons partL581k17h17_31 (ChainAt.cons partL581k17h17_32 (ChainAt.cons partL581k17h17_33 (ChainAt.cons partL581k17h17_34 (ChainAt.cons partL581k17h17_35 (ChainAt.cons partL581k17h17_36 (ChainAt.cons partL581k17h17_37 (ChainAt.endAt partL581k17h17_38)))))))))))

private theorem partL581k17h17_39 : entry false policyL581k17h17 17 17 79847 78589 4 1088191 27592 55184 = true := by
  decide +kernel

private theorem partL581k17h17_40 : entry false policyL581k17h17 17 17 78589 77938 4 1078369 27592 55184 = true := by
  decide +kernel

private theorem partL581k17h17_41 : entry false policyL581k17h17 17 17 77938 77563 4 1073249 27592 55184 = true := by
  decide +kernel

private theorem partL581k17h17_43 : entry false policyL581k17h17 17 17 77563 75808 4 649483719768 27592 41388 = true := by
  decide +kernel

private theorem partL581k17h17_44 : entry false policyL581k17h17 17 17 75808 73234 4 656719713028 27592 41388 = true := by
  decide +kernel

private theorem partL581k17h17_45 : entry false policyL581k17h17 17 17 73234 69383 4 667383702834 27592 41388 = true := by
  decide +kernel

private theorem partL581k17h17_46 : entry false policyL581k17h17 17 17 69383 63626 4 683449686832 27592 41388 = true := by
  decide +kernel

private theorem partL581k17h17_47 : entry false policyL581k17h17 17 17 63626 54994 4 707721661024 27592 41388 = true := by
  decide +kernel

private theorem partL581k17h17_48 : entry false policyL581k17h17 17 17 54994 41963 4 744711617170 27592 41388 = true := by
  decide +kernel

private theorem partL581k17h17_49 : entry false policyL581k17h17 17 17 41963 21773 4 801999534278 27592 41388 = true := by
  decide +kernel

private theorem partL581k17h17_50 : entry false policyL581k17h17 17 17 21773 0 3 420188 27592 41388 = true := by
  decide +kernel

private theorem partL581k17h17_51 : entry false policyL581k17h17 17 17 77563 76655 4 1043761 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_52 : entry false policyL581k17h17 17 17 76655 75533 4 601235637378 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_53 : entry false policyL581k17h17 17 17 75533 73866 4 605831632476 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_54 : entry false policyL581k17h17 17 17 73866 71426 4 612681625036 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_55 : entry false policyL581k17h17 17 17 71426 67772 4 622751613782 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_56 : entry false policyL581k17h17 17 17 67772 62319 4 637927596050 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_57 : entry false policyL581k17h17 17 17 62319 54113 4 660805567366 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_58 : entry false policyL581k17h17 17 17 54113 41732 4 695761517952 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_59 : entry false policyL581k17h17 17 17 41732 22469 4 749781422122 41388 55184 = true := by
  decide +kernel

private theorem partL581k17h17_60 : entry false policyL581k17h17 17 17 22469 0 3 274042 41388 55184 = true := by
  decide +kernel

private theorem chainL581k17h17_42 : ChainAt false policyL581k17h17 17 17 77563 27592 55184 :=
  ChainAt.split (mid:=41388) (ChainAt.cons partL581k17h17_43 (ChainAt.cons partL581k17h17_44 (ChainAt.cons partL581k17h17_45 (ChainAt.cons partL581k17h17_46 (ChainAt.cons partL581k17h17_47 (ChainAt.cons partL581k17h17_48 (ChainAt.cons partL581k17h17_49 (ChainAt.endAt partL581k17h17_50)))))))) (ChainAt.cons partL581k17h17_51 (ChainAt.cons partL581k17h17_52 (ChainAt.cons partL581k17h17_53 (ChainAt.cons partL581k17h17_54 (ChainAt.cons partL581k17h17_55 (ChainAt.cons partL581k17h17_56 (ChainAt.cons partL581k17h17_57 (ChainAt.cons partL581k17h17_58 (ChainAt.cons partL581k17h17_59 (ChainAt.endAt partL581k17h17_60))))))))))

private theorem chainL581k17h17_39 : ChainAt false policyL581k17h17 17 17 79847 27592 55184 :=
  ChainAt.cons partL581k17h17_39 (ChainAt.cons partL581k17h17_40 (ChainAt.cons partL581k17h17_41 (chainL581k17h17_42)))

private theorem chainL581k17h17_26 : ChainAt false policyL581k17h17 17 17 79847 0 55184 :=
  ChainAt.split (mid:=27592) (chainL581k17h17_27) (chainL581k17h17_39)

private theorem partL581k17h17_61 : entry false policyL581k17h17 17 17 85703 83565 4 1084425 55184 110368 = true := by
  decide +kernel

private theorem partL581k17h17_62 : entry false policyL581k17h17 17 17 83565 82421 4 1066639 55184 110368 = true := by
  decide +kernel

private theorem partL581k17h17_63 : entry false policyL581k17h17 17 17 82421 81814 4 1056983 55184 110368 = true := by
  decide +kernel

private theorem partL581k17h17_64 : entry false policyL581k17h17 17 17 81814 81531 4 1051821 55184 110368 = true := by
  decide +kernel

private theorem partL581k17h17_66 : entry false policyL581k17h17 17 17 81531 79783 4 1049403 55184 82776 = true := by
  decide +kernel

private theorem partL581k17h17_67 : entry false policyL581k17h17 17 17 79783 78891 4 1034335 55184 82776 = true := by
  decide +kernel

private theorem partL581k17h17_68 : entry false policyL581k17h17 17 17 78891 78363 4 1026549 55184 82776 = true := by
  decide +kernel

private theorem partL581k17h17_69 : entry false policyL581k17h17 17 17 78363 78093 4 1021909 55184 82776 = true := by
  decide +kernel

private theorem partL581k17h17_71 : entry false policyL581k17h17 17 17 78093 76976 4 1019527 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_72 : entry false policyL581k17h17 17 17 76976 76432 4 1009607 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_73 : entry false policyL581k17h17 17 17 76432 76123 4 1004735 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_74 : entry false policyL581k17h17 17 17 76123 75774 4 551739553692 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_75 : entry false policyL581k17h17 17 17 75774 75229 4 553159551962 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_76 : entry false policyL581k17h17 17 17 75229 74433 4 555377549240 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_77 : entry false policyL581k17h17 17 17 74433 73240 4 558623545220 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_78 : entry false policyL581k17h17 17 17 73240 71468 4 563495539086 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_79 : entry false policyL581k17h17 17 17 71468 68840 4 570757529736 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_80 : entry false policyL581k17h17 17 17 68840 64908 4 581575515300 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_81 : entry false policyL581k17h17 17 17 64908 59064 4 597875492290 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_82 : entry false policyL581k17h17 17 17 59064 50235 4 622361454384 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_83 : entry false policyL581k17h17 17 17 50235 36674 4 659963385780 55184 68980 = true := by
  decide +kernel

private theorem partL581k17h17_84 : entry false policyL581k17h17 17 17 36674 14349 4 510732 55184 68980 = true := by
  decide +kernel

private theorem chainL581k17h17_85 : ChainAt false policyL581k17h17 17 17 14349 55184 68980 :=
  ChainAt.close (by decide +kernel : min 68980 (Maple.exteriorCost 14349) < 55184)

private theorem chainL581k17h17_80 : ChainAt false policyL581k17h17 17 17 68840 55184 68980 :=
  ChainAt.cons partL581k17h17_80 (ChainAt.cons partL581k17h17_81 (ChainAt.cons partL581k17h17_82 (ChainAt.cons partL581k17h17_83 (ChainAt.cons partL581k17h17_84 (chainL581k17h17_85)))))

private theorem partL581k17h17_86 : entry false policyL581k17h17 17 17 78093 76961 4 988043 68980 82776 = true := by
  decide +kernel

private theorem partL581k17h17_87 : entry false policyL581k17h17 17 17 76961 76361 4 977277 68980 82776 = true := by
  decide +kernel

private theorem partL581k17h17_88 : entry false policyL581k17h17 17 17 76361 76039 4 971513 68980 82776 = true := by
  decide +kernel

private theorem partL581k17h17_90 : entry false policyL581k17h17 17 17 76039 74932 4 500731469134 68980 75878 = true := by
  decide +kernel

private theorem partL581k17h17_91 : entry false policyL581k17h17 17 17 74932 73246 4 505205462828 68980 75878 = true := by
  decide +kernel

private theorem partL581k17h17_92 : entry false policyL581k17h17 17 17 73246 70693 4 512037452962 68980 75878 = true := by
  decide +kernel

private theorem partL581k17h17_93 : entry false policyL581k17h17 17 17 70693 66856 4 522429437386 68980 75878 = true := by
  decide +kernel

private theorem partL581k17h17_94 : entry false policyL581k17h17 17 17 66856 61011 4 538151412348 68980 75878 = true := by
  decide +kernel

private theorem partL581k17h17_95 : entry false policyL581k17h17 17 17 61011 52096 4 562347369676 68980 75878 = true := by
  decide +kernel

private theorem partL581k17h17_96 : entry false policyL581k17h17 17 17 52096 38173 4 599853289710 68980 75878 = true := by
  decide +kernel

private theorem partL581k17h17_97 : entry false policyL581k17h17 17 17 38173 14635 4 659969080654 68980 75878 = true := by
  decide +kernel

private theorem chainL581k17h17_98 : ChainAt false policyL581k17h17 17 17 14635 68980 75878 :=
  ChainAt.close (by decide +kernel : min 75878 (Maple.exteriorCost 14635) < 68980)

private theorem chainL581k17h17_95 : ChainAt false policyL581k17h17 17 17 61011 68980 75878 :=
  ChainAt.cons partL581k17h17_95 (ChainAt.cons partL581k17h17_96 (ChainAt.cons partL581k17h17_97 (chainL581k17h17_98)))

private theorem partL581k17h17_99 : entry false policyL581k17h17 17 17 76039 75224 5 950649 75878 82776 = true := by
  decide +kernel

private theorem partL581k17h17_100 : entry false policyL581k17h17 17 17 75224 74080 4 478455420862 75878 82776 = true := by
  decide +kernel

private theorem partL581k17h17_101 : entry false policyL581k17h17 17 17 74080 72369 4 483069413762 75878 82776 = true := by
  decide +kernel

private theorem partL581k17h17_102 : entry false policyL581k17h17 17 17 72369 69805 4 489989402824 75878 82776 = true := by
  decide +kernel

private theorem partL581k17h17_103 : entry false policyL581k17h17 17 17 69805 65899 4 500407385664 75878 82776 = true := by
  decide +kernel

private theorem partL581k17h17_104 : entry false policyL581k17h17 17 17 65899 59936 4 516383357498 75878 82776 = true := by
  decide +kernel

private theorem partL581k17h17_105 : entry false policyL581k17h17 17 17 59936 50752 4 541027308650 75878 82776 = true := by
  decide +kernel

private theorem partL581k17h17_106 : entry false policyL581k17h17 17 17 50752 36196 4 579615212414 75878 82776 = true := by
  decide +kernel

private theorem chainL581k17h17_107 : ChainAt false policyL581k17h17 17 17 36196 75878 82776 :=
  ChainAt.close (by decide +kernel : min 82776 (Maple.exteriorCost 36196) < 75878)

private theorem chainL581k17h17_104 : ChainAt false policyL581k17h17 17 17 65899 75878 82776 :=
  ChainAt.cons partL581k17h17_104 (ChainAt.cons partL581k17h17_105 (ChainAt.cons partL581k17h17_106 (chainL581k17h17_107)))

private theorem chainL581k17h17_89 : ChainAt false policyL581k17h17 17 17 76039 68980 82776 :=
  ChainAt.split (mid:=75878) (ChainAt.cons partL581k17h17_90 (ChainAt.cons partL581k17h17_91 (ChainAt.cons partL581k17h17_92 (ChainAt.cons partL581k17h17_93 (ChainAt.cons partL581k17h17_94 (chainL581k17h17_95)))))) (ChainAt.cons partL581k17h17_99 (ChainAt.cons partL581k17h17_100 (ChainAt.cons partL581k17h17_101 (ChainAt.cons partL581k17h17_102 (ChainAt.cons partL581k17h17_103 (chainL581k17h17_104))))))

private theorem chainL581k17h17_70 : ChainAt false policyL581k17h17 17 17 78093 55184 82776 :=
  ChainAt.split (mid:=68980) (ChainAt.cons partL581k17h17_71 (ChainAt.cons partL581k17h17_72 (ChainAt.cons partL581k17h17_73 (ChainAt.cons partL581k17h17_74 (ChainAt.cons partL581k17h17_75 (ChainAt.cons partL581k17h17_76 (ChainAt.cons partL581k17h17_77 (ChainAt.cons partL581k17h17_78 (ChainAt.cons partL581k17h17_79 (chainL581k17h17_80)))))))))) (ChainAt.cons partL581k17h17_86 (ChainAt.cons partL581k17h17_87 (ChainAt.cons partL581k17h17_88 (chainL581k17h17_89))))

private theorem chainL581k17h17_66 : ChainAt false policyL581k17h17 17 17 81531 55184 82776 :=
  ChainAt.cons partL581k17h17_66 (ChainAt.cons partL581k17h17_67 (ChainAt.cons partL581k17h17_68 (ChainAt.cons partL581k17h17_69 (chainL581k17h17_70))))

private theorem partL581k17h17_108 : entry false policyL581k17h17 17 17 81531 79808 4 987413 82776 110368 = true := by
  decide +kernel

private theorem partL581k17h17_109 : entry false policyL581k17h17 17 17 79808 78860 4 970393 82776 110368 = true := by
  decide +kernel

private theorem partL581k17h17_110 : entry false policyL581k17h17 17 17 78860 78275 4 960871 82776 110368 = true := by
  decide +kernel

private theorem partL581k17h17_111 : entry false policyL581k17h17 17 17 78275 77926 4 954939 82776 110368 = true := by
  decide +kernel

private theorem partL581k17h17_113 : entry false policyL581k17h17 17 17 77926 76769 4 951379 82776 96572 = true := by
  decide +kernel

private theorem partL581k17h17_114 : entry false policyL581k17h17 17 17 76769 76135 4 939455 82776 96572 = true := by
  decide +kernel

private theorem partL581k17h17_115 : entry false policyL581k17h17 17 17 76135 75772 4 932843 82776 96572 = true := by
  decide +kernel

private theorem partL581k17h17_116 : entry false policyL581k17h17 17 17 75772 75510 5 929033 82776 96572 = true := by
  decide +kernel

private theorem partL581k17h17_117 : entry false policyL581k17h17 17 17 75510 75269 5 926269 82776 96572 = true := by
  decide +kernel

private theorem partL581k17h17_119 : entry false policyL581k17h17 17 17 75269 74300 5 923719 82776 89674 = true := by
  decide +kernel

private theorem partL581k17h17_120 : entry false policyL581k17h17 17 17 74300 73061 4 456679370052 82776 89674 = true := by
  decide +kernel

private theorem partL581k17h17_121 : entry false policyL581k17h17 17 17 73061 71186 4 461667361602 82776 89674 = true := by
  decide +kernel

private theorem partL581k17h17_122 : entry false policyL581k17h17 17 17 71186 68342 4 469241348356 82776 89674 = true := by
  decide +kernel

private theorem partL581k17h17_123 : entry false policyL581k17h17 17 17 68342 64039 4 480785327100 82776 89674 = true := by
  decide +kernel

private theorem partL581k17h17_124 : entry false policyL581k17h17 17 17 64039 57438 4 498381291802 82776 89674 = true := by
  decide +kernel

private theorem partL581k17h17_125 : entry false policyL581k17h17 17 17 57438 47073 4 525687227860 82776 89674 = true := by
  decide +kernel

private theorem partL581k17h17_126 : entry false policyL581k17h17 17 17 47073 29943 4 569367082474 82776 89674 = true := by
  decide +kernel

private theorem chainL581k17h17_127 : ChainAt false policyL581k17h17 17 17 29943 82776 89674 :=
  ChainAt.close (by decide +kernel : min 89674 (Maple.exteriorCost 29943) < 82776)

private theorem chainL581k17h17_122 : ChainAt false policyL581k17h17 17 17 71186 82776 89674 :=
  ChainAt.cons partL581k17h17_122 (ChainAt.cons partL581k17h17_123 (ChainAt.cons partL581k17h17_124 (ChainAt.cons partL581k17h17_125 (ChainAt.cons partL581k17h17_126 (chainL581k17h17_127)))))

private theorem partL581k17h17_128 : entry false policyL581k17h17 17 17 75269 73987 5 903331 89674 96572 = true := by
  decide +kernel

private theorem partL581k17h17_129 : entry false policyL581k17h17 17 17 73987 72882 5 888951 89674 96572 = true := by
  decide +kernel

private theorem partL581k17h17_130 : entry false policyL581k17h17 17 17 72882 71242 4 436945313262 89674 96572 = true := by
  decide +kernel

private theorem partL581k17h17_131 : entry false policyL581k17h17 17 17 71242 68747 4 443547300680 89674 96572 = true := by
  decide +kernel

private theorem partL581k17h17_132 : entry false policyL581k17h17 17 17 68747 64929 4 453635280486 89674 96572 = true := by
  decide +kernel

private theorem partL581k17h17_133 : entry false policyL581k17h17 17 17 64929 59056 4 469169246702 89674 96572 = true := by
  decide +kernel

private theorem partL581k17h17_134 : entry false policyL581k17h17 17 17 59056 49805 4 493309185744 89674 96572 = true := by
  decide +kernel

private theorem partL581k17h17_135 : entry false policyL581k17h17 17 17 49805 34440 4 531957048962 89674 96572 = true := by
  decide +kernel

private theorem chainL581k17h17_136 : ChainAt false policyL581k17h17 17 17 34440 89674 96572 :=
  ChainAt.close (by decide +kernel : min 96572 (Maple.exteriorCost 34440) < 89674)

private theorem chainL581k17h17_131 : ChainAt false policyL581k17h17 17 17 71242 89674 96572 :=
  ChainAt.cons partL581k17h17_131 (ChainAt.cons partL581k17h17_132 (ChainAt.cons partL581k17h17_133 (ChainAt.cons partL581k17h17_134 (ChainAt.cons partL581k17h17_135 (chainL581k17h17_136)))))

private theorem chainL581k17h17_118 : ChainAt false policyL581k17h17 17 17 75269 82776 96572 :=
  ChainAt.split (mid:=89674) (ChainAt.cons partL581k17h17_119 (ChainAt.cons partL581k17h17_120 (ChainAt.cons partL581k17h17_121 (chainL581k17h17_122)))) (ChainAt.cons partL581k17h17_128 (ChainAt.cons partL581k17h17_129 (ChainAt.cons partL581k17h17_130 (chainL581k17h17_131))))

private theorem partL581k17h17_137 : entry false policyL581k17h17 17 17 77926 76511 4 911879 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_138 : entry false policyL581k17h17 17 17 76511 75359 5 895873 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_139 : entry false policyL581k17h17 17 17 75359 74327 5 882567 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_140 : entry false policyL581k17h17 17 17 74327 73456 5 870421 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_141 : entry false policyL581k17h17 17 17 73456 72685 5 859999 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_142 : entry false policyL581k17h17 17 17 72685 72058 5 850635 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_143 : entry false policyL581k17h17 17 17 72058 71494 5 842919 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_144 : entry false policyL581k17h17 17 17 71494 71030 5 835899 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_145 : entry false policyL581k17h17 17 17 71030 70453 4 419013249078 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_146 : entry false policyL581k17h17 17 17 70453 69585 4 421333244068 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_147 : entry false policyL581k17h17 17 17 69585 68260 4 424829236372 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_148 : entry false policyL581k17h17 17 17 68260 66214 4 430179224234 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_149 : entry false policyL581k17h17 17 17 66214 63056 4 438467204466 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_150 : entry false policyL581k17h17 17 17 63056 58097 4 451329171074 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_151 : entry false policyL581k17h17 17 17 58097 50298 4 471697109124 96572 110368 = true := by
  decide +kernel

private theorem partL581k17h17_152 : entry false policyL581k17h17 17 17 50298 35582 4 504172964450 96572 110368 = true := by
  decide +kernel

private theorem chainL581k17h17_153 : ChainAt false policyL581k17h17 17 17 35582 96572 110368 :=
  ChainAt.close (by decide +kernel : min 110368 (Maple.exteriorCost 35582) < 96572)

private theorem chainL581k17h17_146 : ChainAt false policyL581k17h17 17 17 70453 96572 110368 :=
  ChainAt.cons partL581k17h17_146 (ChainAt.cons partL581k17h17_147 (ChainAt.cons partL581k17h17_148 (ChainAt.cons partL581k17h17_149 (ChainAt.cons partL581k17h17_150 (ChainAt.cons partL581k17h17_151 (ChainAt.cons partL581k17h17_152 (chainL581k17h17_153)))))))

private theorem chainL581k17h17_112 : ChainAt false policyL581k17h17 17 17 77926 82776 110368 :=
  ChainAt.split (mid:=96572) (ChainAt.cons partL581k17h17_113 (ChainAt.cons partL581k17h17_114 (ChainAt.cons partL581k17h17_115 (ChainAt.cons partL581k17h17_116 (ChainAt.cons partL581k17h17_117 (chainL581k17h17_118)))))) (ChainAt.cons partL581k17h17_137 (ChainAt.cons partL581k17h17_138 (ChainAt.cons partL581k17h17_139 (ChainAt.cons partL581k17h17_140 (ChainAt.cons partL581k17h17_141 (ChainAt.cons partL581k17h17_142 (ChainAt.cons partL581k17h17_143 (ChainAt.cons partL581k17h17_144 (ChainAt.cons partL581k17h17_145 (chainL581k17h17_146))))))))))

private theorem chainL581k17h17_108 : ChainAt false policyL581k17h17 17 17 81531 82776 110368 :=
  ChainAt.cons partL581k17h17_108 (ChainAt.cons partL581k17h17_109 (ChainAt.cons partL581k17h17_110 (ChainAt.cons partL581k17h17_111 (chainL581k17h17_112))))

private theorem chainL581k17h17_65 : ChainAt false policyL581k17h17 17 17 81531 55184 110368 :=
  ChainAt.split (mid:=82776) (chainL581k17h17_66) (chainL581k17h17_108)

private theorem chainL581k17h17_21 : ChainAt false policyL581k17h17 17 17 85703 0 110368 :=
  ChainAt.split (mid:=55184) (ChainAt.cons partL581k17h17_22 (ChainAt.cons partL581k17h17_23 (ChainAt.cons partL581k17h17_24 (ChainAt.cons partL581k17h17_25 (chainL581k17h17_26))))) (ChainAt.cons partL581k17h17_61 (ChainAt.cons partL581k17h17_62 (ChainAt.cons partL581k17h17_63 (ChainAt.cons partL581k17h17_64 (chainL581k17h17_65)))))

private theorem partL581k17h17_154 : entry false policyL581k17h17 17 17 98187 94047 4 1082603 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_155 : entry false policyL581k17h17 17 17 94047 90937 4 1043109 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_156 : entry false policyL581k17h17 17 17 90937 88701 4 1012139 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_157 : entry false policyL581k17h17 17 17 88701 87099 4 989099 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_158 : entry false policyL581k17h17 17 17 87099 85939 4 972155 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_159 : entry false policyL581k17h17 17 17 85939 84838 4 959643 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_160 : entry false policyL581k17h17 17 17 84838 83995 4 947565 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_161 : entry false policyL581k17h17 17 17 83995 83393 4 938181 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_162 : entry false policyL581k17h17 17 17 83393 82954 4 931403 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_163 : entry false policyL581k17h17 17 17 82954 82630 4 926419 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_164 : entry false policyL581k17h17 17 17 82630 82358 4 922719 110368 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_166 : entry false policyL581k17h17 17 17 82358 80294 4 919595 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_167 : entry false policyL581k17h17 17 17 80294 79031 4 895429 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_168 : entry false policyL581k17h17 17 17 79031 78220 4 880203 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_169 : entry false policyL581k17h17 17 17 78220 77680 4 870235 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_170 : entry false policyL581k17h17 17 17 77680 77063 5 863513 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_171 : entry false policyL581k17h17 17 17 77063 76555 5 855745 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_172 : entry false policyL581k17h17 17 17 76555 76094 5 849277 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_173 : entry false policyL581k17h17 17 17 76094 75717 5 843347 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_174 : entry false policyL581k17h17 17 17 75717 75385 5 838457 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_175 : entry false policyL581k17h17 17 17 75385 74978 5 834117 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_176 : entry false policyL581k17h17 17 17 74978 74588 5 828755 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_177 : entry false policyL581k17h17 17 17 74588 74226 5 823571 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_178 : entry false policyL581k17h17 17 17 74226 73899 5 818719 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_179 : entry false policyL581k17h17 17 17 73899 73589 5 814303 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_180 : entry false policyL581k17h17 17 17 73589 73313 5 810085 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_181 : entry false policyL581k17h17 17 17 73313 73073 5 806303 110368 145743 = true := by
  decide +kernel

private theorem partL581k17h17_183 : entry false policyL581k17h17 17 17 73073 71497 5 802995 110368 128055 = true := by
  decide +kernel

private theorem partL581k17h17_184 : entry false policyL581k17h17 17 17 71497 69994 5 780785 110368 128055 = true := by
  decide +kernel

private theorem partL581k17h17_185 : entry false policyL581k17h17 17 17 69994 68340 5 758743 110368 128055 = true := by
  decide +kernel

private theorem partL581k17h17_186 : entry false policyL581k17h17 17 17 68340 66672 5 733385 110368 128055 = true := by
  decide +kernel

private theorem partL581k17h17_187 : entry false policyL581k17h17 17 17 66672 64886 4 385933092396 110368 128055 = true := by
  decide +kernel

private theorem partL581k17h17_188 : entry false policyL581k17h17 17 17 64886 62088 4 393139069000 110368 128055 = true := by
  decide +kernel

private theorem partL581k17h17_189 : entry false policyL581k17h17 17 17 62088 57440 4 404481027712 110368 128055 = true := by
  decide +kernel

private theorem partL581k17h17_190 : entry false policyL581k17h17 17 17 57440 47873 4 423466938952 110368 128055 = true := by
  decide +kernel

private theorem chainL581k17h17_191 : ChainAt false policyL581k17h17 17 17 47873 110368 128055 :=
  ChainAt.close (by decide +kernel : min 128055 (Maple.exteriorCost 47873) < 110368)

private theorem partL581k17h17_192 : entry false policyL581k17h17 17 17 73073 68982 5 718229 128055 145743 = true := by
  decide +kernel

private theorem partL581k17h17_193 : entry false policyL581k17h17 17 17 68982 63932 5 640233 128055 145743 = true := by
  decide +kernel

private theorem partL581k17h17_194 : entry false policyL581k17h17 17 17 63932 56026 5 512731 128055 145743 = true := by
  decide +kernel

private theorem chainL581k17h17_195 : ChainAt false policyL581k17h17 17 17 56026 128055 145743 :=
  ChainAt.close (by decide +kernel : min 145743 (Maple.exteriorCost 56026) < 128055)

private theorem chainL581k17h17_182 : ChainAt false policyL581k17h17 17 17 73073 110368 145743 :=
  ChainAt.split (mid:=128055) (ChainAt.cons partL581k17h17_183 (ChainAt.cons partL581k17h17_184 (ChainAt.cons partL581k17h17_185 (ChainAt.cons partL581k17h17_186 (ChainAt.cons partL581k17h17_187 (ChainAt.cons partL581k17h17_188 (ChainAt.cons partL581k17h17_189 (ChainAt.cons partL581k17h17_190 (chainL581k17h17_191))))))))) (ChainAt.cons partL581k17h17_192 (ChainAt.cons partL581k17h17_193 (ChainAt.cons partL581k17h17_194 (chainL581k17h17_195))))

private theorem chainL581k17h17_180 : ChainAt false policyL581k17h17 17 17 73589 110368 145743 :=
  ChainAt.cons partL581k17h17_180 (ChainAt.cons partL581k17h17_181 (chainL581k17h17_182))

private theorem chainL581k17h17_166 : ChainAt false policyL581k17h17 17 17 82358 110368 145743 :=
  ChainAt.cons partL581k17h17_166 (ChainAt.cons partL581k17h17_167 (ChainAt.cons partL581k17h17_168 (ChainAt.cons partL581k17h17_169 (ChainAt.cons partL581k17h17_170 (ChainAt.cons partL581k17h17_171 (ChainAt.cons partL581k17h17_172 (ChainAt.cons partL581k17h17_173 (ChainAt.cons partL581k17h17_174 (ChainAt.cons partL581k17h17_175 (ChainAt.cons partL581k17h17_176 (ChainAt.cons partL581k17h17_177 (ChainAt.cons partL581k17h17_178 (ChainAt.cons partL581k17h17_179 (chainL581k17h17_180))))))))))))))

private theorem partL581k17h17_196 : entry false policyL581k17h17 17 17 82358 77464 5 781565 145743 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_197 : entry false policyL581k17h17 17 17 77464 70877 5 693049 145743 1000000 = true := by
  decide +kernel

private theorem partL581k17h17_198 : entry false policyL581k17h17 17 17 70877 59858 5 525329 145743 1000000 = true := by
  decide +kernel

private theorem chainL581k17h17_199 : ChainAt false policyL581k17h17 17 17 59858 145743 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 59858) < 145743)

private theorem chainL581k17h17_196 : ChainAt false policyL581k17h17 17 17 82358 145743 1000000 :=
  ChainAt.cons partL581k17h17_196 (ChainAt.cons partL581k17h17_197 (ChainAt.cons partL581k17h17_198 (chainL581k17h17_199)))

private theorem chainL581k17h17_165 : ChainAt false policyL581k17h17 17 17 82358 110368 1000000 :=
  ChainAt.split (mid:=145743) (chainL581k17h17_166) (chainL581k17h17_196)

private theorem chainL581k17h17_14 : ChainAt false policyL581k17h17 17 17 98187 0 1000000 :=
  ChainAt.split (mid:=110368) (ChainAt.cons partL581k17h17_15 (ChainAt.cons partL581k17h17_16 (ChainAt.cons partL581k17h17_17 (ChainAt.cons partL581k17h17_18 (ChainAt.cons partL581k17h17_19 (ChainAt.cons partL581k17h17_20 (chainL581k17h17_21))))))) (ChainAt.cons partL581k17h17_154 (ChainAt.cons partL581k17h17_155 (ChainAt.cons partL581k17h17_156 (ChainAt.cons partL581k17h17_157 (ChainAt.cons partL581k17h17_158 (ChainAt.cons partL581k17h17_159 (ChainAt.cons partL581k17h17_160 (ChainAt.cons partL581k17h17_161 (ChainAt.cons partL581k17h17_162 (ChainAt.cons partL581k17h17_163 (ChainAt.cons partL581k17h17_164 (chainL581k17h17_165))))))))))))

private theorem chainL581k17h17_13 : ChainAt false policyL581k17h17 17 17 98462 0 1000000 :=
  ChainAt.cons partL581k17h17_13 (chainL581k17h17_14)

private theorem coverL581k17h17 : Covers false policyL581k17h17 17 17 :=
  ChainAt.cons partL581k17h17_0 (ChainAt.cons partL581k17h17_1 (ChainAt.cons partL581k17h17_2 (ChainAt.cons partL581k17h17_3 (ChainAt.cons partL581k17h17_4 (ChainAt.cons partL581k17h17_5 (ChainAt.cons partL581k17h17_6 (ChainAt.cons partL581k17h17_7 (ChainAt.cons partL581k17h17_8 (ChainAt.cons partL581k17h17_9 (ChainAt.cons partL581k17h17_10 (ChainAt.cons partL581k17h17_11 (ChainAt.cons partL581k17h17_12 (chainL581k17h17_13)))))))))))))

theorem rangeL581k17h17 : Section 581 582 17 17 :=
  section_of (p:=9967) (u:=102587) (P:=40065) coverL581k17h17 tollL581k17h17 gainL581k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
