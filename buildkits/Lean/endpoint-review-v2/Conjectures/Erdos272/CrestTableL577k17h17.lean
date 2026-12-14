module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 577 to 577, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL577k17h17 : Mid.Policy := ⟨577, 577, 8, 5, 10070, 102344, false⟩

private theorem gainL577k17h17 : WorstPoint.Gram.checkGain true 16 39172 577 1 = true := by
  decide +kernel

private theorem tollL577k17h17 : WorstPoint.crestToll policyL577k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL577k17h17_0 : entry false policyL577k17h17 17 17 254000 160643 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_1 : entry false policyL577k17h17 17 17 160643 142590 4 1606723 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_2 : entry false policyL577k17h17 17 17 142590 133107 4 1513955 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_3 : entry false policyL577k17h17 17 17 133107 128094 4 1462865 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_4 : entry false policyL577k17h17 17 17 128094 125334 4 1435121 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_5 : entry false policyL577k17h17 17 17 125334 123821 4 1419613 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_6 : entry false policyL577k17h17 17 17 123821 117957 4 1411041 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_7 : entry false policyL577k17h17 17 17 117957 112971 4 1377307 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_8 : entry false policyL577k17h17 17 17 112971 109009 4 1347959 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_9 : entry false policyL577k17h17 17 17 109009 106440 4 1324173 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_10 : entry false policyL577k17h17 17 17 106440 104669 4 1308517 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_11 : entry false policyL577k17h17 17 17 104669 103575 4 1297615 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_12 : entry false policyL577k17h17 17 17 103575 102819 4 1290835 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_13 : entry false policyL577k17h17 17 17 102819 102356 4 1286129 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_14 : entry false policyL577k17h17 17 17 102356 102085 4 1283237 0 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_16 : entry false policyL577k17h17 17 17 102085 95760 4 1281541 0 115403 = true := by
  decide +kernel

private theorem partL577k17h17_17 : entry false policyL577k17h17 17 17 95760 92414 4 1241317 0 115403 = true := by
  decide +kernel

private theorem partL577k17h17_18 : entry false policyL577k17h17 17 17 92414 90703 4 1219499 0 115403 = true := by
  decide +kernel

private theorem partL577k17h17_19 : entry false policyL577k17h17 17 17 90703 89860 4 1208189 0 115403 = true := by
  decide +kernel

private theorem partL577k17h17_20 : entry false policyL577k17h17 17 17 89860 89471 4 1202579 0 115403 = true := by
  decide +kernel

private theorem partL577k17h17_22 : entry false policyL577k17h17 17 17 89471 86015 4 1199981 0 57701 = true := by
  decide +kernel

private theorem partL577k17h17_23 : entry false policyL577k17h17 17 17 86015 84145 4 1176645 0 57701 = true := by
  decide +kernel

private theorem partL577k17h17_24 : entry false policyL577k17h17 17 17 84145 83212 4 1163823 0 57701 = true := by
  decide +kernel

private theorem partL577k17h17_25 : entry false policyL577k17h17 17 17 83212 82781 4 1157371 0 57701 = true := by
  decide +kernel

private theorem partL577k17h17_26 : entry false policyL577k17h17 17 17 82781 82547 4 1154379 0 57701 = true := by
  decide +kernel

private theorem partL577k17h17_28 : entry false policyL577k17h17 17 17 82547 80584 4 1152751 0 28850 = true := by
  decide +kernel

private theorem partL577k17h17_29 : entry false policyL577k17h17 17 17 80584 79640 4 1139005 0 28850 = true := by
  decide +kernel

private theorem partL577k17h17_30 : entry false policyL577k17h17 17 17 79640 79122 4 1132335 0 28850 = true := by
  decide +kernel

private theorem partL577k17h17_31 : entry false policyL577k17h17 17 17 79122 78864 4 1128657 0 28850 = true := by
  decide +kernel

private theorem partL577k17h17_33 : entry false policyL577k17h17 17 17 78864 75970 4 747273874092 0 14425 = true := by
  decide +kernel

private theorem partL577k17h17_34 : entry false policyL577k17h17 17 17 75970 71600 4 759373865390 0 14425 = true := by
  decide +kernel

private theorem partL577k17h17_35 : entry false policyL577k17h17 17 17 71600 65007 4 777791851628 0 14425 = true := by
  decide +kernel

private theorem partL577k17h17_36 : entry false policyL577k17h17 17 17 65007 55080 4 805925829294 0 14425 = true := by
  decide +kernel

private theorem partL577k17h17_37 : entry false policyL577k17h17 17 17 55080 39925 4 849105791380 0 14425 = true := by
  decide +kernel

private theorem partL577k17h17_38 : entry false policyL577k17h17 17 17 39925 16224 4 917081719840 0 14425 = true := by
  decide +kernel

private theorem partL577k17h17_39 : entry false policyL577k17h17 17 17 16224 0 2 513004 0 14425 = true := by
  decide +kernel

private theorem partL577k17h17_40 : entry false policyL577k17h17 17 17 78864 76846 4 692299795760 14425 28850 = true := by
  decide +kernel

private theorem partL577k17h17_41 : entry false policyL577k17h17 17 17 76846 73846 4 700655788936 14425 28850 = true := by
  decide +kernel

private theorem partL577k17h17_42 : entry false policyL577k17h17 17 17 73846 69325 4 713147778448 14425 28850 = true := by
  decide +kernel

private theorem partL577k17h17_43 : entry false policyL577k17h17 17 17 69325 62605 4 732127761800 14425 28850 = true := by
  decide +kernel

private theorem partL577k17h17_44 : entry false policyL577k17h17 17 17 62605 52523 4 760695734922 14425 28850 = true := by
  decide +kernel

private theorem partL577k17h17_45 : entry false policyL577k17h17 17 17 52523 37337 4 804397688696 14425 28850 = true := by
  decide +kernel

private theorem partL577k17h17_46 : entry false policyL577k17h17 17 17 37337 13649 4 872271599486 14425 28850 = true := by
  decide +kernel

private theorem partL577k17h17_47 : entry false policyL577k17h17 17 17 13649 0 2 354566 14425 28850 = true := by
  decide +kernel

private theorem chainL577k17h17_32 : ChainAt false policyL577k17h17 17 17 78864 0 28850 :=
  ChainAt.split (mid:=14425) (ChainAt.cons partL577k17h17_33 (ChainAt.cons partL577k17h17_34 (ChainAt.cons partL577k17h17_35 (ChainAt.cons partL577k17h17_36 (ChainAt.cons partL577k17h17_37 (ChainAt.cons partL577k17h17_38 (ChainAt.endAt partL577k17h17_39))))))) (ChainAt.cons partL577k17h17_40 (ChainAt.cons partL577k17h17_41 (ChainAt.cons partL577k17h17_42 (ChainAt.cons partL577k17h17_43 (ChainAt.cons partL577k17h17_44 (ChainAt.cons partL577k17h17_45 (ChainAt.cons partL577k17h17_46 (ChainAt.endAt partL577k17h17_47))))))))

private theorem partL577k17h17_48 : entry false policyL577k17h17 17 17 82547 81278 4 1106813 28850 57701 = true := by
  decide +kernel

private theorem partL577k17h17_49 : entry false policyL577k17h17 17 17 81278 80658 4 1097059 28850 57701 = true := by
  decide +kernel

private theorem partL577k17h17_50 : entry false policyL577k17h17 17 17 80658 80330 4 1092259 28850 57701 = true := by
  decide +kernel

private theorem partL577k17h17_52 : entry false policyL577k17h17 17 17 80330 79220 4 1089711 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_53 : entry false policyL577k17h17 17 17 79220 78479 4 636241717280 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_54 : entry false policyL577k17h17 17 17 78479 77365 4 639277714486 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_55 : entry false policyL577k17h17 17 17 77365 75747 4 643851710232 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_56 : entry false policyL577k17h17 17 17 75747 73345 4 650515703936 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_57 : entry false policyL577k17h17 17 17 73345 69801 4 660449694310 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_58 : entry false policyL577k17h17 17 17 69801 64567 4 675201679462 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_59 : entry false policyL577k17h17 17 17 64567 56766 4 697199655962 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_60 : entry false policyL577k17h17 17 17 56766 45058 4 730467616774 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_61 : entry false policyL577k17h17 17 17 45058 27087 4 781545545220 28850 43275 = true := by
  decide +kernel

private theorem partL577k17h17_62 : entry false policyL577k17h17 17 17 27087 0 4 514996 28850 43275 = true := by
  decide +kernel

private theorem chainL577k17h17_61 : ChainAt false policyL577k17h17 17 17 45058 28850 43275 :=
  ChainAt.cons partL577k17h17_61 (ChainAt.endAt partL577k17h17_62)

private theorem partL577k17h17_63 : entry false policyL577k17h17 17 17 80330 79429 4 1062981 43275 57701 = true := by
  decide +kernel

private theorem partL577k17h17_64 : entry false policyL577k17h17 17 17 79429 78896 4 1055543 43275 57701 = true := by
  decide +kernel

private theorem partL577k17h17_65 : entry false policyL577k17h17 17 17 78896 78631 4 1051117 43275 57701 = true := by
  decide +kernel

private theorem partL577k17h17_67 : entry false policyL577k17h17 17 17 78631 77057 4 584413633320 43275 50488 = true := by
  decide +kernel

private theorem partL577k17h17_68 : entry false policyL577k17h17 17 17 77057 74757 4 590825626508 43275 50488 = true := by
  decide +kernel

private theorem partL577k17h17_69 : entry false policyL577k17h17 17 17 74757 71317 4 600233616254 43275 50488 = true := by
  decide +kernel

private theorem partL577k17h17_70 : entry false policyL577k17h17 17 17 71317 66151 4 614391600198 43275 50488 = true := by
  decide +kernel

private theorem partL577k17h17_71 : entry false policyL577k17h17 17 17 66151 58396 4 635847574262 43275 50488 = true := by
  decide +kernel

private theorem partL577k17h17_72 : entry false policyL577k17h17 17 17 58396 46630 4 668515530344 43275 50488 = true := by
  decide +kernel

private theorem partL577k17h17_73 : entry false policyL577k17h17 17 17 46630 28351 4 719193447510 43275 50488 = true := by
  decide +kernel

private theorem partL577k17h17_74 : entry false policyL577k17h17 17 17 28351 0 4 800829229868 43275 50488 = true := by
  decide +kernel

private theorem chainL577k17h17_72 : ChainAt false policyL577k17h17 17 17 58396 43275 50488 :=
  ChainAt.cons partL577k17h17_72 (ChainAt.cons partL577k17h17_73 (ChainAt.endAt partL577k17h17_74))

private theorem partL577k17h17_75 : entry false policyL577k17h17 17 17 78631 77578 4 557427591638 50488 57701 = true := by
  decide +kernel

private theorem partL577k17h17_76 : entry false policyL577k17h17 17 17 77578 76055 4 561697586802 50488 57701 = true := by
  decide +kernel

private theorem partL577k17h17_77 : entry false policyL577k17h17 17 17 76055 73757 4 567891579666 50488 57701 = true := by
  decide +kernel

private theorem partL577k17h17_78 : entry false policyL577k17h17 17 17 73757 70345 4 577273568554 50488 57701 = true := by
  decide +kernel

private theorem partL577k17h17_79 : entry false policyL577k17h17 17 17 70345 65237 4 591287551234 50488 57701 = true := by
  decide +kernel

private theorem partL577k17h17_80 : entry false policyL577k17h17 17 17 65237 57578 4 612457523220 50488 57701 = true := by
  decide +kernel

private theorem partL577k17h17_81 : entry false policyL577k17h17 17 17 57578 45881 4 644647475452 50488 57701 = true := by
  decide +kernel

private theorem partL577k17h17_82 : entry false policyL577k17h17 17 17 45881 27690 4 694895382808 50488 57701 = true := by
  decide +kernel

private theorem partL577k17h17_83 : entry false policyL577k17h17 17 17 27690 0 4 326596 50488 57701 = true := by
  decide +kernel

private theorem chainL577k17h17_80 : ChainAt false policyL577k17h17 17 17 65237 50488 57701 :=
  ChainAt.cons partL577k17h17_80 (ChainAt.cons partL577k17h17_81 (ChainAt.cons partL577k17h17_82 (ChainAt.endAt partL577k17h17_83)))

private theorem chainL577k17h17_66 : ChainAt false policyL577k17h17 17 17 78631 43275 57701 :=
  ChainAt.split (mid:=50488) (ChainAt.cons partL577k17h17_67 (ChainAt.cons partL577k17h17_68 (ChainAt.cons partL577k17h17_69 (ChainAt.cons partL577k17h17_70 (ChainAt.cons partL577k17h17_71 (chainL577k17h17_72)))))) (ChainAt.cons partL577k17h17_75 (ChainAt.cons partL577k17h17_76 (ChainAt.cons partL577k17h17_77 (ChainAt.cons partL577k17h17_78 (ChainAt.cons partL577k17h17_79 (chainL577k17h17_80))))))

private theorem chainL577k17h17_51 : ChainAt false policyL577k17h17 17 17 80330 28850 57701 :=
  ChainAt.split (mid:=43275) (ChainAt.cons partL577k17h17_52 (ChainAt.cons partL577k17h17_53 (ChainAt.cons partL577k17h17_54 (ChainAt.cons partL577k17h17_55 (ChainAt.cons partL577k17h17_56 (ChainAt.cons partL577k17h17_57 (ChainAt.cons partL577k17h17_58 (ChainAt.cons partL577k17h17_59 (ChainAt.cons partL577k17h17_60 (chainL577k17h17_61)))))))))) (ChainAt.cons partL577k17h17_63 (ChainAt.cons partL577k17h17_64 (ChainAt.cons partL577k17h17_65 (chainL577k17h17_66))))

private theorem chainL577k17h17_27 : ChainAt false policyL577k17h17 17 17 82547 0 57701 :=
  ChainAt.split (mid:=28850) (ChainAt.cons partL577k17h17_28 (ChainAt.cons partL577k17h17_29 (ChainAt.cons partL577k17h17_30 (ChainAt.cons partL577k17h17_31 (chainL577k17h17_32))))) (ChainAt.cons partL577k17h17_48 (ChainAt.cons partL577k17h17_49 (ChainAt.cons partL577k17h17_50 (chainL577k17h17_51))))

private theorem partL577k17h17_84 : entry false policyL577k17h17 17 17 89471 87326 4 1110501 57701 115403 = true := by
  decide +kernel

private theorem partL577k17h17_85 : entry false policyL577k17h17 17 17 87326 85908 4 1093043 57701 115403 = true := by
  decide +kernel

private theorem partL577k17h17_86 : entry false policyL577k17h17 17 17 85908 85111 4 1081327 57701 115403 = true := by
  decide +kernel

private theorem partL577k17h17_87 : entry false policyL577k17h17 17 17 85111 84723 4 1074679 57701 115403 = true := by
  decide +kernel

private theorem partL577k17h17_88 : entry false policyL577k17h17 17 17 84723 84489 4 1071425 57701 115403 = true := by
  decide +kernel

private theorem partL577k17h17_90 : entry false policyL577k17h17 17 17 84489 82736 4 1069457 57701 86552 = true := by
  decide +kernel

private theorem partL577k17h17_91 : entry false policyL577k17h17 17 17 82736 81811 4 1054587 57701 86552 = true := by
  decide +kernel

private theorem partL577k17h17_92 : entry false policyL577k17h17 17 17 81811 81303 4 1046645 57701 86552 = true := by
  decide +kernel

private theorem partL577k17h17_93 : entry false policyL577k17h17 17 17 81303 81069 4 1042255 57701 86552 = true := by
  decide +kernel

private theorem partL577k17h17_95 : entry false policyL577k17h17 17 17 81069 79947 4 1040225 57701 72126 = true := by
  decide +kernel

private theorem partL577k17h17_96 : entry false policyL577k17h17 17 17 79947 79309 4 1030431 57701 72126 = true := by
  decide +kernel

private theorem partL577k17h17_97 : entry false policyL577k17h17 17 17 79309 78948 4 1024813 57701 72126 = true := by
  decide +kernel

private theorem partL577k17h17_99 : entry false policyL577k17h17 17 17 78948 78193 4 1021619 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_100 : entry false policyL577k17h17 17 17 78193 77497 4 532295547196 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_101 : entry false policyL577k17h17 17 17 77497 76452 4 535109543774 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_102 : entry false policyL577k17h17 17 17 76452 74918 4 539341538560 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_103 : entry false policyL577k17h17 17 17 74918 72619 4 545569530736 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_104 : entry false policyL577k17h17 17 17 72619 69191 4 554941518610 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_105 : entry false policyL577k17h17 17 17 69191 64011 4 568999499554 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_106 : entry false policyL577k17h17 17 17 64011 56188 4 590435468218 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_107 : entry false policyL577k17h17 17 17 56188 44222 4 623271413538 57701 64913 = true := by
  decide +kernel

private theorem partL577k17h17_108 : entry false policyL577k17h17 17 17 44222 25418 4 674633302722 57701 64913 = true := by
  decide +kernel

private theorem chainL577k17h17_109 : ChainAt false policyL577k17h17 17 17 25418 57701 64913 :=
  ChainAt.close (by decide +kernel : min 64913 (Maple.exteriorCost 25418) < 57701)

private theorem chainL577k17h17_103 : ChainAt false policyL577k17h17 17 17 74918 57701 64913 :=
  ChainAt.cons partL577k17h17_103 (ChainAt.cons partL577k17h17_104 (ChainAt.cons partL577k17h17_105 (ChainAt.cons partL577k17h17_106 (ChainAt.cons partL577k17h17_107 (ChainAt.cons partL577k17h17_108 (chainL577k17h17_109))))))

private theorem partL577k17h17_110 : entry false policyL577k17h17 17 17 78948 78203 4 1005529 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_111 : entry false policyL577k17h17 17 17 78203 77789 4 998669 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_112 : entry false policyL577k17h17 17 17 77789 77378 4 507109501940 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_113 : entry false policyL577k17h17 17 17 77378 76783 4 508765499772 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_114 : entry false policyL577k17h17 17 17 76783 75900 4 511163496602 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_115 : entry false policyL577k17h17 17 17 75900 74572 4 514731491838 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_116 : entry false policyL577k17h17 17 17 74572 72595 4 520107484528 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_117 : entry false policyL577k17h17 17 17 72595 69616 4 528137473304 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_118 : entry false policyL577k17h17 17 17 69616 65151 4 540301455562 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_119 : entry false policyL577k17h17 17 17 65151 58439 4 558675426836 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_120 : entry false policyL577k17h17 17 17 58439 48168 4 586627377668 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_121 : entry false policyL577k17h17 17 17 48168 32055 4 630215281468 64913 72126 = true := by
  decide +kernel

private theorem partL577k17h17_122 : entry false policyL577k17h17 17 17 32055 1507 4 700726936194 64913 72126 = true := by
  decide +kernel

private theorem chainL577k17h17_123 : ChainAt false policyL577k17h17 17 17 1507 64913 72126 :=
  ChainAt.close (by decide +kernel : min 72126 (Maple.exteriorCost 1507) < 64913)

private theorem chainL577k17h17_114 : ChainAt false policyL577k17h17 17 17 76783 64913 72126 :=
  ChainAt.cons partL577k17h17_114 (ChainAt.cons partL577k17h17_115 (ChainAt.cons partL577k17h17_116 (ChainAt.cons partL577k17h17_117 (ChainAt.cons partL577k17h17_118 (ChainAt.cons partL577k17h17_119 (ChainAt.cons partL577k17h17_120 (ChainAt.cons partL577k17h17_121 (ChainAt.cons partL577k17h17_122 (chainL577k17h17_123)))))))))

private theorem chainL577k17h17_98 : ChainAt false policyL577k17h17 17 17 78948 57701 72126 :=
  ChainAt.split (mid:=64913) (ChainAt.cons partL577k17h17_99 (ChainAt.cons partL577k17h17_100 (ChainAt.cons partL577k17h17_101 (ChainAt.cons partL577k17h17_102 (chainL577k17h17_103))))) (ChainAt.cons partL577k17h17_110 (ChainAt.cons partL577k17h17_111 (ChainAt.cons partL577k17h17_112 (ChainAt.cons partL577k17h17_113 (chainL577k17h17_114)))))

private theorem partL577k17h17_124 : entry false policyL577k17h17 17 17 81069 80005 4 1008523 72126 86552 = true := by
  decide +kernel

private theorem partL577k17h17_125 : entry false policyL577k17h17 17 17 80005 79392 4 998575 72126 86552 = true := by
  decide +kernel

private theorem partL577k17h17_126 : entry false policyL577k17h17 17 17 79392 79035 4 992793 72126 86552 = true := by
  decide +kernel

private theorem partL577k17h17_128 : entry false policyL577k17h17 17 17 79035 78242 4 989405 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_129 : entry false policyL577k17h17 17 17 78242 77816 4 981833 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_130 : entry false policyL577k17h17 17 17 77816 77575 4 977737 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_131 : entry false policyL577k17h17 17 17 77575 77447 4 975411 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_132 : entry false policyL577k17h17 17 17 77447 77356 4 481745455916 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_133 : entry false policyL577k17h17 17 17 77356 77227 4 482111455402 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_134 : entry false policyL577k17h17 17 17 77227 77026 4 482629454668 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_135 : entry false policyL577k17h17 17 17 77026 76723 4 483437453522 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_136 : entry false policyL577k17h17 17 17 76723 76265 4 484655451788 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_137 : entry false policyL577k17h17 17 17 76265 75557 4 486497449146 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_138 : entry false policyL577k17h17 17 17 75557 74524 4 489349445018 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_139 : entry false policyL577k17h17 17 17 74524 72992 4 493517438890 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_140 : entry false policyL577k17h17 17 17 72992 70707 4 499713429570 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_141 : entry false policyL577k17h17 17 17 70707 67250 4 508993415116 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_142 : entry false policyL577k17h17 17 17 67250 62000 4 523115391850 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_143 : entry false policyL577k17h17 17 17 62000 54030 4 544761352674 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_144 : entry false policyL577k17h17 17 17 54030 41671 4 578091281084 72126 79339 = true := by
  decide +kernel

private theorem partL577k17h17_145 : entry false policyL577k17h17 17 17 41671 21321 4 630969111202 72126 79339 = true := by
  decide +kernel

private theorem chainL577k17h17_146 : ChainAt false policyL577k17h17 17 17 21321 72126 79339 :=
  ChainAt.close (by decide +kernel : min 79339 (Maple.exteriorCost 21321) < 72126)

private theorem chainL577k17h17_132 : ChainAt false policyL577k17h17 17 17 77447 72126 79339 :=
  ChainAt.cons partL577k17h17_132 (ChainAt.cons partL577k17h17_133 (ChainAt.cons partL577k17h17_134 (ChainAt.cons partL577k17h17_135 (ChainAt.cons partL577k17h17_136 (ChainAt.cons partL577k17h17_137 (ChainAt.cons partL577k17h17_138 (ChainAt.cons partL577k17h17_139 (ChainAt.cons partL577k17h17_140 (ChainAt.cons partL577k17h17_141 (ChainAt.cons partL577k17h17_142 (ChainAt.cons partL577k17h17_143 (ChainAt.cons partL577k17h17_144 (ChainAt.cons partL577k17h17_145 (chainL577k17h17_146))))))))))))))

private theorem partL577k17h17_147 : entry false policyL577k17h17 17 17 79035 78220 4 971527 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_148 : entry false policyL577k17h17 17 17 78220 77745 4 963431 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_149 : entry false policyL577k17h17 17 17 77745 77473 4 958673 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_150 : entry false policyL577k17h17 17 17 77473 77323 4 955937 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_151 : entry false policyL577k17h17 17 17 77323 77249 4 954423 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_152 : entry false policyL577k17h17 17 17 77249 77202 5 953677 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_153 : entry false policyL577k17h17 17 17 77202 77122 5 953201 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_154 : entry false policyL577k17h17 17 17 77122 77053 5 952391 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_155 : entry false policyL577k17h17 17 17 77053 77012 5 951693 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_156 : entry false policyL577k17h17 17 17 77012 76981 5 951277 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_157 : entry false policyL577k17h17 17 17 76981 76951 5 950963 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_158 : entry false policyL577k17h17 17 17 76951 76928 5 950659 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_159 : entry false policyL577k17h17 17 17 76928 76911 5 950425 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_160 : entry false policyL577k17h17 17 17 76911 76897 5 950253 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_161 : entry false policyL577k17h17 17 17 76897 76883 5 950111 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_162 : entry false policyL577k17h17 17 17 76883 76863 5 949969 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_163 : entry false policyL577k17h17 17 17 76863 76849 5 949765 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_164 : entry false policyL577k17h17 17 17 76849 76837 5 949623 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_165 : entry false policyL577k17h17 17 17 76837 76830 5 949501 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_166 : entry false policyL577k17h17 17 17 76830 76825 5 949429 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_167 : entry false policyL577k17h17 17 17 76825 76815 5 949379 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_168 : entry false policyL577k17h17 17 17 76815 76809 5 949277 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_169 : entry false policyL577k17h17 17 17 76809 76806 5 949217 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_170 : entry false policyL577k17h17 17 17 76806 76804 5 949187 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_171 : entry false policyL577k17h17 17 17 76804 76803 5 949165 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_172 : entry false policyL577k17h17 17 17 76803 76802 5 949155 79339 86552 = true := by
  decide +kernel

private theorem partL577k17h17_174 : entry false policyL577k17h17 17 17 76802 75947 4 457671406814 79339 82945 = true := by
  decide +kernel

private theorem partL577k17h17_175 : entry false policyL577k17h17 17 17 75947 74637 4 461099401502 79339 82945 = true := by
  decide +kernel

private theorem partL577k17h17_176 : entry false policyL577k17h17 17 17 74637 72691 4 466361393178 79339 82945 = true := by
  decide +kernel

private theorem partL577k17h17_177 : entry false policyL577k17h17 17 17 72691 69768 4 474205380384 79339 82945 = true := by
  decide +kernel

private theorem partL577k17h17_178 : entry false policyL577k17h17 17 17 69768 65300 4 486045360100 79339 82945 = true := by
  decide +kernel

private theorem partL577k17h17_179 : entry false policyL577k17h17 17 17 65300 58499 4 504283326218 79339 82945 = true := by
  decide +kernel

private theorem partL577k17h17_180 : entry false policyL577k17h17 17 17 58499 47919 4 532375265922 79339 82945 = true := by
  decide +kernel

private theorem partL577k17h17_181 : entry false policyL577k17h17 17 17 47919 30710 4 576911135546 79339 82945 = true := by
  decide +kernel

private theorem chainL577k17h17_182 : ChainAt false policyL577k17h17 17 17 30710 79339 82945 :=
  ChainAt.close (by decide +kernel : min 82945 (Maple.exteriorCost 30710) < 79339)

private theorem chainL577k17h17_179 : ChainAt false policyL577k17h17 17 17 65300 79339 82945 :=
  ChainAt.cons partL577k17h17_179 (ChainAt.cons partL577k17h17_180 (ChainAt.cons partL577k17h17_181 (chainL577k17h17_182)))

private theorem partL577k17h17_183 : entry false policyL577k17h17 17 17 76802 76145 4 444371383700 82945 86552 = true := by
  decide +kernel

private theorem partL577k17h17_184 : entry false policyL577k17h17 17 17 76145 75140 4 446999379472 82945 86552 = true := by
  decide +kernel

private theorem partL577k17h17_185 : entry false policyL577k17h17 17 17 75140 73628 4 451027372890 82945 86552 = true := by
  decide +kernel

private theorem partL577k17h17_186 : entry false policyL577k17h17 17 17 73628 71349 4 457101362712 82945 86552 = true := by
  decide +kernel

private theorem partL577k17h17_187 : entry false policyL577k17h17 17 17 71349 67905 4 466291346706 82945 86552 = true := by
  decide +kernel

private theorem partL577k17h17_188 : entry false policyL577k17h17 17 17 67905 62642 4 480261320808 82945 86552 = true := by
  decide +kernel

private theorem partL577k17h17_189 : entry false policyL577k17h17 17 17 62642 54507 4 501803276374 82945 86552 = true := by
  decide +kernel

private theorem partL577k17h17_190 : entry false policyL577k17h17 17 17 54507 41646 4 535581190852 82945 86552 = true := by
  decide +kernel

private theorem partL577k17h17_191 : entry false policyL577k17h17 17 17 41646 19019 4 590232933690 82945 86552 = true := by
  decide +kernel

private theorem chainL577k17h17_192 : ChainAt false policyL577k17h17 17 17 19019 82945 86552 :=
  ChainAt.close (by decide +kernel : min 86552 (Maple.exteriorCost 19019) < 82945)

private theorem chainL577k17h17_188 : ChainAt false policyL577k17h17 17 17 67905 82945 86552 :=
  ChainAt.cons partL577k17h17_188 (ChainAt.cons partL577k17h17_189 (ChainAt.cons partL577k17h17_190 (ChainAt.cons partL577k17h17_191 (chainL577k17h17_192))))

private theorem chainL577k17h17_173 : ChainAt false policyL577k17h17 17 17 76802 79339 86552 :=
  ChainAt.split (mid:=82945) (ChainAt.cons partL577k17h17_174 (ChainAt.cons partL577k17h17_175 (ChainAt.cons partL577k17h17_176 (ChainAt.cons partL577k17h17_177 (ChainAt.cons partL577k17h17_178 (chainL577k17h17_179)))))) (ChainAt.cons partL577k17h17_183 (ChainAt.cons partL577k17h17_184 (ChainAt.cons partL577k17h17_185 (ChainAt.cons partL577k17h17_186 (ChainAt.cons partL577k17h17_187 (chainL577k17h17_188))))))

private theorem chainL577k17h17_165 : ChainAt false policyL577k17h17 17 17 76837 79339 86552 :=
  ChainAt.cons partL577k17h17_165 (ChainAt.cons partL577k17h17_166 (ChainAt.cons partL577k17h17_167 (ChainAt.cons partL577k17h17_168 (ChainAt.cons partL577k17h17_169 (ChainAt.cons partL577k17h17_170 (ChainAt.cons partL577k17h17_171 (ChainAt.cons partL577k17h17_172 (chainL577k17h17_173))))))))

private theorem chainL577k17h17_151 : ChainAt false policyL577k17h17 17 17 77323 79339 86552 :=
  ChainAt.cons partL577k17h17_151 (ChainAt.cons partL577k17h17_152 (ChainAt.cons partL577k17h17_153 (ChainAt.cons partL577k17h17_154 (ChainAt.cons partL577k17h17_155 (ChainAt.cons partL577k17h17_156 (ChainAt.cons partL577k17h17_157 (ChainAt.cons partL577k17h17_158 (ChainAt.cons partL577k17h17_159 (ChainAt.cons partL577k17h17_160 (ChainAt.cons partL577k17h17_161 (ChainAt.cons partL577k17h17_162 (ChainAt.cons partL577k17h17_163 (ChainAt.cons partL577k17h17_164 (chainL577k17h17_165))))))))))))))

private theorem chainL577k17h17_127 : ChainAt false policyL577k17h17 17 17 79035 72126 86552 :=
  ChainAt.split (mid:=79339) (ChainAt.cons partL577k17h17_128 (ChainAt.cons partL577k17h17_129 (ChainAt.cons partL577k17h17_130 (ChainAt.cons partL577k17h17_131 (chainL577k17h17_132))))) (ChainAt.cons partL577k17h17_147 (ChainAt.cons partL577k17h17_148 (ChainAt.cons partL577k17h17_149 (ChainAt.cons partL577k17h17_150 (chainL577k17h17_151)))))

private theorem chainL577k17h17_94 : ChainAt false policyL577k17h17 17 17 81069 57701 86552 :=
  ChainAt.split (mid:=72126) (ChainAt.cons partL577k17h17_95 (ChainAt.cons partL577k17h17_96 (ChainAt.cons partL577k17h17_97 (chainL577k17h17_98)))) (ChainAt.cons partL577k17h17_124 (ChainAt.cons partL577k17h17_125 (ChainAt.cons partL577k17h17_126 (chainL577k17h17_127))))

private theorem partL577k17h17_193 : entry false policyL577k17h17 17 17 84489 82812 4 1006901 86552 115403 = true := by
  decide +kernel

private theorem partL577k17h17_194 : entry false policyL577k17h17 17 17 82812 81881 4 990583 86552 115403 = true := by
  decide +kernel

private theorem partL577k17h17_195 : entry false policyL577k17h17 17 17 81881 81332 4 981379 86552 115403 = true := by
  decide +kernel

private theorem partL577k17h17_196 : entry false policyL577k17h17 17 17 81332 81057 4 975903 86552 115403 = true := by
  decide +kernel

private theorem partL577k17h17_198 : entry false policyL577k17h17 17 17 81057 79910 4 973147 86552 100977 = true := by
  decide +kernel

private theorem partL577k17h17_199 : entry false policyL577k17h17 17 17 79910 79240 4 961543 86552 100977 = true := by
  decide +kernel

private theorem partL577k17h17_200 : entry false policyL577k17h17 17 17 79240 78827 4 954683 86552 100977 = true := by
  decide +kernel

private theorem partL577k17h17_201 : entry false policyL577k17h17 17 17 78827 78589 4 950425 86552 100977 = true := by
  decide +kernel

private theorem partL577k17h17_203 : entry false policyL577k17h17 17 17 78589 77882 4 947961 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_204 : entry false policyL577k17h17 17 17 77882 77419 5 940593 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_205 : entry false policyL577k17h17 17 17 77419 77064 5 935729 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_206 : entry false policyL577k17h17 17 17 77064 76771 5 931979 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_207 : entry false policyL577k17h17 17 17 76771 76493 5 928869 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_208 : entry false policyL577k17h17 17 17 76493 76293 5 925907 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_209 : entry false policyL577k17h17 17 17 76293 76147 5 923769 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_210 : entry false policyL577k17h17 17 17 76147 75983 5 922203 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_211 : entry false policyL577k17h17 17 17 75983 75851 5 920441 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_212 : entry false policyL577k17h17 17 17 75851 75749 5 919021 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_213 : entry false policyL577k17h17 17 17 75749 75630 4 435297353216 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_214 : entry false policyL577k17h17 17 17 75630 75462 4 435773352406 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_215 : entry false policyL577k17h17 17 17 75462 75215 4 436445351260 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_216 : entry false policyL577k17h17 17 17 75215 74817 4 437433349566 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_217 : entry false policyL577k17h17 17 17 74817 74229 4 439027346818 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_218 : entry false policyL577k17h17 17 17 74229 73354 4 441385342714 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_219 : entry false policyL577k17h17 17 17 73354 72029 4 444897336502 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_220 : entry false policyL577k17h17 17 17 72029 70011 4 450229326852 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_221 : entry false policyL577k17h17 17 17 70011 66980 4 458375311542 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_222 : entry false policyL577k17h17 17 17 66980 62345 4 470675287000 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_223 : entry false policyL577k17h17 17 17 62345 55186 4 489635245100 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_224 : entry false policyL577k17h17 17 17 55186 43882 4 519289165504 86552 93764 = true := by
  decide +kernel

private theorem partL577k17h17_225 : entry false policyL577k17h17 17 17 43882 23516 4 567068942834 86552 93764 = true := by
  decide +kernel

private theorem chainL577k17h17_226 : ChainAt false policyL577k17h17 17 17 23516 86552 93764 :=
  ChainAt.close (by decide +kernel : min 93764 (Maple.exteriorCost 23516) < 86552)

private theorem chainL577k17h17_220 : ChainAt false policyL577k17h17 17 17 72029 86552 93764 :=
  ChainAt.cons partL577k17h17_220 (ChainAt.cons partL577k17h17_221 (ChainAt.cons partL577k17h17_222 (ChainAt.cons partL577k17h17_223 (ChainAt.cons partL577k17h17_224 (ChainAt.cons partL577k17h17_225 (chainL577k17h17_226))))))

private theorem chainL577k17h17_206 : ChainAt false policyL577k17h17 17 17 77064 86552 93764 :=
  ChainAt.cons partL577k17h17_206 (ChainAt.cons partL577k17h17_207 (ChainAt.cons partL577k17h17_208 (ChainAt.cons partL577k17h17_209 (ChainAt.cons partL577k17h17_210 (ChainAt.cons partL577k17h17_211 (ChainAt.cons partL577k17h17_212 (ChainAt.cons partL577k17h17_213 (ChainAt.cons partL577k17h17_214 (ChainAt.cons partL577k17h17_215 (ChainAt.cons partL577k17h17_216 (ChainAt.cons partL577k17h17_217 (ChainAt.cons partL577k17h17_218 (ChainAt.cons partL577k17h17_219 (chainL577k17h17_220))))))))))))))

private theorem partL577k17h17_227 : entry false policyL577k17h17 17 17 78589 77699 5 927571 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_228 : entry false policyL577k17h17 17 17 77699 76948 5 917841 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_229 : entry false policyL577k17h17 17 17 76948 76354 5 909527 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_230 : entry false policyL577k17h17 17 17 76354 75864 5 902881 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_231 : entry false policyL577k17h17 17 17 75864 75403 5 897353 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_232 : entry false policyL577k17h17 17 17 75403 75036 5 892113 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_233 : entry false policyL577k17h17 17 17 75036 74682 5 887913 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_234 : entry false policyL577k17h17 17 17 74682 74379 4 413045296880 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_235 : entry false policyL577k17h17 17 17 74379 73919 4 414255294582 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_236 : entry false policyL577k17h17 17 17 73919 73203 4 416093291060 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_237 : entry false policyL577k17h17 17 17 73203 72135 4 418959285498 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_238 : entry false policyL577k17h17 17 17 72135 70529 4 423241277012 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_239 : entry false policyL577k17h17 17 17 70529 68069 4 429695263788 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_240 : entry false policyL577k17h17 17 17 68069 64307 4 439625242348 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_241 : entry false policyL577k17h17 17 17 64307 58491 4 454907206272 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_242 : entry false policyL577k17h17 17 17 58491 49247 4 478771139820 93764 100977 = true := by
  decide +kernel

private theorem partL577k17h17_243 : entry false policyL577k17h17 17 17 49247 33427 4 517314978550 93764 100977 = true := by
  decide +kernel

private theorem chainL577k17h17_244 : ChainAt false policyL577k17h17 17 17 33427 93764 100977 :=
  ChainAt.close (by decide +kernel : min 100977 (Maple.exteriorCost 33427) < 93764)

private theorem chainL577k17h17_230 : ChainAt false policyL577k17h17 17 17 76354 93764 100977 :=
  ChainAt.cons partL577k17h17_230 (ChainAt.cons partL577k17h17_231 (ChainAt.cons partL577k17h17_232 (ChainAt.cons partL577k17h17_233 (ChainAt.cons partL577k17h17_234 (ChainAt.cons partL577k17h17_235 (ChainAt.cons partL577k17h17_236 (ChainAt.cons partL577k17h17_237 (ChainAt.cons partL577k17h17_238 (ChainAt.cons partL577k17h17_239 (ChainAt.cons partL577k17h17_240 (ChainAt.cons partL577k17h17_241 (ChainAt.cons partL577k17h17_242 (ChainAt.cons partL577k17h17_243 (chainL577k17h17_244))))))))))))))

private theorem chainL577k17h17_202 : ChainAt false policyL577k17h17 17 17 78589 86552 100977 :=
  ChainAt.split (mid:=93764) (ChainAt.cons partL577k17h17_203 (ChainAt.cons partL577k17h17_204 (ChainAt.cons partL577k17h17_205 (chainL577k17h17_206)))) (ChainAt.cons partL577k17h17_227 (ChainAt.cons partL577k17h17_228 (ChainAt.cons partL577k17h17_229 (chainL577k17h17_230))))

private theorem partL577k17h17_245 : entry false policyL577k17h17 17 17 81057 79690 4 933395 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_246 : entry false policyL577k17h17 17 17 79690 78836 4 918213 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_247 : entry false policyL577k17h17 17 17 78836 78295 5 908563 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_248 : entry false policyL577k17h17 17 17 78295 77798 5 902381 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_249 : entry false policyL577k17h17 17 17 77798 77377 5 896651 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_250 : entry false policyL577k17h17 17 17 77377 77002 5 891761 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_251 : entry false policyL577k17h17 17 17 77002 76697 5 887377 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_252 : entry false policyL577k17h17 17 17 76697 76422 5 883789 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_253 : entry false policyL577k17h17 17 17 76422 76186 5 880537 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_254 : entry false policyL577k17h17 17 17 76186 75960 5 877735 100977 115403 = true := by
  decide +kernel

private theorem partL577k17h17_256 : entry false policyL577k17h17 17 17 75960 75042 5 875041 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_257 : entry false policyL577k17h17 17 17 75042 74222 5 863981 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_258 : entry false policyL577k17h17 17 17 74222 73552 5 853943 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_259 : entry false policyL577k17h17 17 17 73552 72916 5 845623 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_260 : entry false policyL577k17h17 17 17 72916 71978 4 393641231264 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_261 : entry false policyL577k17h17 17 17 71978 70529 4 397389223028 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_262 : entry false policyL577k17h17 17 17 70529 68298 4 403195209852 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_263 : entry false policyL577k17h17 17 17 68298 64852 4 412165188364 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_264 : entry false policyL577k17h17 17 17 64852 59493 4 426099151756 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_265 : entry false policyL577k17h17 17 17 59493 50876 4 447969083384 100977 108190 = true := by
  decide +kernel

private theorem partL577k17h17_266 : entry false policyL577k17h17 17 17 50876 35435 4 483658905884 100977 108190 = true := by
  decide +kernel

private theorem chainL577k17h17_267 : ChainAt false policyL577k17h17 17 17 35435 100977 108190 :=
  ChainAt.close (by decide +kernel : min 108190 (Maple.exteriorCost 35435) < 100977)

private theorem partL577k17h17_268 : entry false policyL577k17h17 17 17 75960 74439 5 849701 108190 115403 = true := by
  decide +kernel

private theorem partL577k17h17_269 : entry false policyL577k17h17 17 17 74439 73061 5 830075 108190 115403 = true := by
  decide +kernel

private theorem partL577k17h17_270 : entry false policyL577k17h17 17 17 73061 71810 5 811733 108190 115403 = true := by
  decide +kernel

private theorem partL577k17h17_271 : entry false policyL577k17h17 17 17 71810 70471 4 371661166234 108190 115403 = true := by
  decide +kernel

private theorem partL577k17h17_272 : entry false policyL577k17h17 17 17 70471 68398 4 377007152628 108190 115403 = true := by
  decide +kernel

private theorem partL577k17h17_273 : entry false policyL577k17h17 17 17 68398 65136 4 385311130242 108190 115403 = true := by
  decide +kernel

private theorem partL577k17h17_274 : entry false policyL577k17h17 17 17 65136 59954 4 398449091072 108190 115403 = true := by
  decide +kernel

private theorem partL577k17h17_275 : entry false policyL577k17h17 17 17 59954 51448 4 419501014310 108190 115403 = true := by
  decide +kernel

private theorem partL577k17h17_276 : entry false policyL577k17h17 17 17 51448 32748 4 454556741292 108190 115403 = true := by
  decide +kernel

private theorem chainL577k17h17_277 : ChainAt false policyL577k17h17 17 17 32748 108190 115403 :=
  ChainAt.close (by decide +kernel : min 115403 (Maple.exteriorCost 32748) < 108190)

private theorem chainL577k17h17_255 : ChainAt false policyL577k17h17 17 17 75960 100977 115403 :=
  ChainAt.split (mid:=108190) (ChainAt.cons partL577k17h17_256 (ChainAt.cons partL577k17h17_257 (ChainAt.cons partL577k17h17_258 (ChainAt.cons partL577k17h17_259 (ChainAt.cons partL577k17h17_260 (ChainAt.cons partL577k17h17_261 (ChainAt.cons partL577k17h17_262 (ChainAt.cons partL577k17h17_263 (ChainAt.cons partL577k17h17_264 (ChainAt.cons partL577k17h17_265 (ChainAt.cons partL577k17h17_266 (chainL577k17h17_267)))))))))))) (ChainAt.cons partL577k17h17_268 (ChainAt.cons partL577k17h17_269 (ChainAt.cons partL577k17h17_270 (ChainAt.cons partL577k17h17_271 (ChainAt.cons partL577k17h17_272 (ChainAt.cons partL577k17h17_273 (ChainAt.cons partL577k17h17_274 (ChainAt.cons partL577k17h17_275 (ChainAt.cons partL577k17h17_276 (chainL577k17h17_277))))))))))

private theorem chainL577k17h17_253 : ChainAt false policyL577k17h17 17 17 76422 100977 115403 :=
  ChainAt.cons partL577k17h17_253 (ChainAt.cons partL577k17h17_254 (chainL577k17h17_255))

private theorem chainL577k17h17_197 : ChainAt false policyL577k17h17 17 17 81057 86552 115403 :=
  ChainAt.split (mid:=100977) (ChainAt.cons partL577k17h17_198 (ChainAt.cons partL577k17h17_199 (ChainAt.cons partL577k17h17_200 (ChainAt.cons partL577k17h17_201 (chainL577k17h17_202))))) (ChainAt.cons partL577k17h17_245 (ChainAt.cons partL577k17h17_246 (ChainAt.cons partL577k17h17_247 (ChainAt.cons partL577k17h17_248 (ChainAt.cons partL577k17h17_249 (ChainAt.cons partL577k17h17_250 (ChainAt.cons partL577k17h17_251 (ChainAt.cons partL577k17h17_252 (chainL577k17h17_253)))))))))

private theorem chainL577k17h17_89 : ChainAt false policyL577k17h17 17 17 84489 57701 115403 :=
  ChainAt.split (mid:=86552) (ChainAt.cons partL577k17h17_90 (ChainAt.cons partL577k17h17_91 (ChainAt.cons partL577k17h17_92 (ChainAt.cons partL577k17h17_93 (chainL577k17h17_94))))) (ChainAt.cons partL577k17h17_193 (ChainAt.cons partL577k17h17_194 (ChainAt.cons partL577k17h17_195 (ChainAt.cons partL577k17h17_196 (chainL577k17h17_197)))))

private theorem chainL577k17h17_21 : ChainAt false policyL577k17h17 17 17 89471 0 115403 :=
  ChainAt.split (mid:=57701) (ChainAt.cons partL577k17h17_22 (ChainAt.cons partL577k17h17_23 (ChainAt.cons partL577k17h17_24 (ChainAt.cons partL577k17h17_25 (ChainAt.cons partL577k17h17_26 (chainL577k17h17_27)))))) (ChainAt.cons partL577k17h17_84 (ChainAt.cons partL577k17h17_85 (ChainAt.cons partL577k17h17_86 (ChainAt.cons partL577k17h17_87 (ChainAt.cons partL577k17h17_88 (chainL577k17h17_89))))))

private theorem partL577k17h17_278 : entry false policyL577k17h17 17 17 102085 97929 4 1108049 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_279 : entry false policyL577k17h17 17 17 97929 94889 4 1069131 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_280 : entry false policyL577k17h17 17 17 94889 92584 4 1039471 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_281 : entry false policyL577k17h17 17 17 92584 90875 4 1016233 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_282 : entry false policyL577k17h17 17 17 90875 89641 4 998547 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_283 : entry false policyL577k17h17 17 17 89641 88763 4 985519 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_284 : entry false policyL577k17h17 17 17 88763 88119 4 976111 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_285 : entry false policyL577k17h17 17 17 88119 87693 4 969131 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_286 : entry false policyL577k17h17 17 17 87693 87379 4 964479 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_287 : entry false policyL577k17h17 17 17 87379 86843 4 961031 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_288 : entry false policyL577k17h17 17 17 86843 86442 4 955107 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_289 : entry false policyL577k17h17 17 17 86442 86161 4 950641 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_290 : entry false policyL577k17h17 17 17 86161 85927 4 947497 115403 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_292 : entry false policyL577k17h17 17 17 85927 83748 4 944867 115403 152642 = true := by
  decide +kernel

private theorem partL577k17h17_293 : entry false policyL577k17h17 17 17 83748 82431 4 919895 115403 152642 = true := by
  decide +kernel

private theorem partL577k17h17_294 : entry false policyL577k17h17 17 17 82431 81632 4 904351 115403 152642 = true := by
  decide +kernel

private theorem partL577k17h17_295 : entry false policyL577k17h17 17 17 81632 81094 4 894741 115403 152642 = true := by
  decide +kernel

private theorem partL577k17h17_296 : entry false policyL577k17h17 17 17 81094 80787 4 888193 115403 152642 = true := by
  decide +kernel

private theorem partL577k17h17_298 : entry false policyL577k17h17 17 17 80787 79421 4 884425 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_299 : entry false policyL577k17h17 17 17 79421 78178 5 867393 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_300 : entry false policyL577k17h17 17 17 78178 76932 5 851485 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_301 : entry false policyL577k17h17 17 17 76932 75857 5 835117 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_302 : entry false policyL577k17h17 17 17 75857 74758 5 820627 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_303 : entry false policyL577k17h17 17 17 74758 73774 5 805435 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_304 : entry false policyL577k17h17 17 17 73774 72848 5 791481 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_305 : entry false policyL577k17h17 17 17 72848 71989 5 778023 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_306 : entry false policyL577k17h17 17 17 71989 71132 5 765233 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_307 : entry false policyL577k17h17 17 17 71132 70005 5 752159 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_308 : entry false policyL577k17h17 17 17 70005 68829 5 734445 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_309 : entry false policyL577k17h17 17 17 68829 67598 5 715267 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_310 : entry false policyL577k17h17 17 17 67598 66317 5 694335 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_311 : entry false policyL577k17h17 17 17 66317 64742 4 367285038774 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_312 : entry false policyL577k17h17 17 17 64742 62215 4 373623015272 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_313 : entry false policyL577k17h17 17 17 62215 57709 4 383830972390 115403 134022 = true := by
  decide +kernel

private theorem partL577k17h17_314 : entry false policyL577k17h17 17 17 57709 46778 4 402166867548 115403 134022 = true := by
  decide +kernel

private theorem chainL577k17h17_315 : ChainAt false policyL577k17h17 17 17 46778 115403 134022 :=
  ChainAt.close (by decide +kernel : min 134022 (Maple.exteriorCost 46778) < 115403)

private theorem chainL577k17h17_303 : ChainAt false policyL577k17h17 17 17 74758 115403 134022 :=
  ChainAt.cons partL577k17h17_303 (ChainAt.cons partL577k17h17_304 (ChainAt.cons partL577k17h17_305 (ChainAt.cons partL577k17h17_306 (ChainAt.cons partL577k17h17_307 (ChainAt.cons partL577k17h17_308 (ChainAt.cons partL577k17h17_309 (ChainAt.cons partL577k17h17_310 (ChainAt.cons partL577k17h17_311 (ChainAt.cons partL577k17h17_312 (ChainAt.cons partL577k17h17_313 (ChainAt.cons partL577k17h17_314 (chainL577k17h17_315))))))))))))

private theorem partL577k17h17_316 : entry false policyL577k17h17 17 17 80787 77607 5 812171 134022 152642 = true := by
  decide +kernel

private theorem partL577k17h17_317 : entry false policyL577k17h17 17 17 77607 74101 5 762865 134022 152642 = true := by
  decide +kernel

private theorem partL577k17h17_318 : entry false policyL577k17h17 17 17 74101 70222 5 702007 134022 152642 = true := by
  decide +kernel

private theorem partL577k17h17_319 : entry false policyL577k17h17 17 17 70222 65103 5 622589 134022 152642 = true := by
  decide +kernel

private theorem partL577k17h17_320 : entry false policyL577k17h17 17 17 65103 56185 5 474829 134022 152642 = true := by
  decide +kernel

private theorem chainL577k17h17_321 : ChainAt false policyL577k17h17 17 17 56185 134022 152642 :=
  ChainAt.close (by decide +kernel : min 152642 (Maple.exteriorCost 56185) < 134022)

private theorem chainL577k17h17_297 : ChainAt false policyL577k17h17 17 17 80787 115403 152642 :=
  ChainAt.split (mid:=134022) (ChainAt.cons partL577k17h17_298 (ChainAt.cons partL577k17h17_299 (ChainAt.cons partL577k17h17_300 (ChainAt.cons partL577k17h17_301 (ChainAt.cons partL577k17h17_302 (chainL577k17h17_303)))))) (ChainAt.cons partL577k17h17_316 (ChainAt.cons partL577k17h17_317 (ChainAt.cons partL577k17h17_318 (ChainAt.cons partL577k17h17_319 (ChainAt.cons partL577k17h17_320 (chainL577k17h17_321))))))

private theorem partL577k17h17_322 : entry false policyL577k17h17 17 17 85927 81694 5 805681 152642 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_323 : entry false policyL577k17h17 17 17 81694 76085 5 732077 152642 1000000 = true := by
  decide +kernel

private theorem partL577k17h17_324 : entry false policyL577k17h17 17 17 76085 67330 5 607831 152642 1000000 = true := by
  decide +kernel

private theorem chainL577k17h17_325 : ChainAt false policyL577k17h17 17 17 67330 152642 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 67330) < 152642)

private theorem chainL577k17h17_291 : ChainAt false policyL577k17h17 17 17 85927 115403 1000000 :=
  ChainAt.split (mid:=152642) (ChainAt.cons partL577k17h17_292 (ChainAt.cons partL577k17h17_293 (ChainAt.cons partL577k17h17_294 (ChainAt.cons partL577k17h17_295 (ChainAt.cons partL577k17h17_296 (chainL577k17h17_297)))))) (ChainAt.cons partL577k17h17_322 (ChainAt.cons partL577k17h17_323 (ChainAt.cons partL577k17h17_324 (chainL577k17h17_325))))

private theorem chainL577k17h17_289 : ChainAt false policyL577k17h17 17 17 86442 115403 1000000 :=
  ChainAt.cons partL577k17h17_289 (ChainAt.cons partL577k17h17_290 (chainL577k17h17_291))

private theorem chainL577k17h17_15 : ChainAt false policyL577k17h17 17 17 102085 0 1000000 :=
  ChainAt.split (mid:=115403) (ChainAt.cons partL577k17h17_16 (ChainAt.cons partL577k17h17_17 (ChainAt.cons partL577k17h17_18 (ChainAt.cons partL577k17h17_19 (ChainAt.cons partL577k17h17_20 (chainL577k17h17_21)))))) (ChainAt.cons partL577k17h17_278 (ChainAt.cons partL577k17h17_279 (ChainAt.cons partL577k17h17_280 (ChainAt.cons partL577k17h17_281 (ChainAt.cons partL577k17h17_282 (ChainAt.cons partL577k17h17_283 (ChainAt.cons partL577k17h17_284 (ChainAt.cons partL577k17h17_285 (ChainAt.cons partL577k17h17_286 (ChainAt.cons partL577k17h17_287 (ChainAt.cons partL577k17h17_288 (chainL577k17h17_289))))))))))))

private theorem chainL577k17h17_13 : ChainAt false policyL577k17h17 17 17 102819 0 1000000 :=
  ChainAt.cons partL577k17h17_13 (ChainAt.cons partL577k17h17_14 (chainL577k17h17_15))

private theorem coverL577k17h17 : Covers false policyL577k17h17 17 17 :=
  ChainAt.cons partL577k17h17_0 (ChainAt.cons partL577k17h17_1 (ChainAt.cons partL577k17h17_2 (ChainAt.cons partL577k17h17_3 (ChainAt.cons partL577k17h17_4 (ChainAt.cons partL577k17h17_5 (ChainAt.cons partL577k17h17_6 (ChainAt.cons partL577k17h17_7 (ChainAt.cons partL577k17h17_8 (ChainAt.cons partL577k17h17_9 (ChainAt.cons partL577k17h17_10 (ChainAt.cons partL577k17h17_11 (ChainAt.cons partL577k17h17_12 (chainL577k17h17_13)))))))))))))

theorem rangeL577k17h17 : Section 577 577 17 17 :=
  section_of (p:=10070) (u:=102344) (P:=39172) coverL577k17h17 tollL577k17h17 gainL577k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
