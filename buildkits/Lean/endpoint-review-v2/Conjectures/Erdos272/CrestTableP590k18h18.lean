module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 590 to 596, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP590k18h18 : Mid.Policy := ⟨590, 596, 8, 5, 10138, 99585, false⟩

private theorem gainP590k18h18 : WorstPoint.Gram.checkGain false 18 37588 590 7 = true := by
  decide +kernel

private theorem tollP590k18h18 : WorstPoint.crestToll policyP590k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP590k18h18_0 : entry false policyP590k18h18 18 18 254000 167129 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_1 : entry false policyP590k18h18 18 18 167129 144713 4 1638769 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_2 : entry false policyP590k18h18 18 18 144713 133842 4 1525159 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_3 : entry false policyP590k18h18 18 18 133842 128380 4 1466889 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_4 : entry false policyP590k18h18 18 18 128380 125597 4 1436719 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_5 : entry false policyP590k18h18 18 18 125597 124086 4 1421099 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_6 : entry false policyP590k18h18 18 18 124086 118664 4 1412545 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_7 : entry false policyP590k18h18 18 18 118664 114127 4 1381417 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_8 : entry false policyP590k18h18 18 18 114127 110888 4 1354819 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_9 : entry false policyP590k18h18 18 18 110888 108811 4 1335505 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_10 : entry false policyP590k18h18 18 18 108811 107533 4 1322973 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_11 : entry false policyP590k18h18 18 18 107533 106700 4 1315201 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_12 : entry false policyP590k18h18 18 18 106700 106226 4 1310111 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_13 : entry false policyP590k18h18 18 18 106226 105973 4 1307205 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_14 : entry false policyP590k18h18 18 18 105973 105588 4 1305651 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_15 : entry false policyP590k18h18 18 18 105588 105348 4 1303285 0 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_17 : entry false policyP590k18h18 18 18 105348 99155 4 1301807 0 119669 = true := by
  decide +kernel

private theorem partP590k18h18_18 : entry false policyP590k18h18 18 18 99155 95793 5 1263067 0 119669 = true := by
  decide +kernel

private theorem partP590k18h18_19 : entry false policyP590k18h18 18 18 95793 93612 5 1241529 0 119669 = true := by
  decide +kernel

private theorem partP590k18h18_20 : entry false policyP590k18h18 18 18 93612 92284 5 1227355 0 119669 = true := by
  decide +kernel

private theorem partP590k18h18_21 : entry false policyP590k18h18 18 18 92284 91565 5 1218643 0 119669 = true := by
  decide +kernel

private theorem partP590k18h18_22 : entry false policyP590k18h18 18 18 91565 91191 5 1213901 0 119669 = true := by
  decide +kernel

private theorem partP590k18h18_23 : entry false policyP590k18h18 18 18 91191 90760 5 1211425 0 119669 = true := by
  decide +kernel

private theorem partP590k18h18_24 : entry false policyP590k18h18 18 18 90760 90506 5 1208569 0 119669 = true := by
  decide +kernel

private theorem partP590k18h18_26 : entry false policyP590k18h18 18 18 90506 86901 5 1206881 0 59834 = true := by
  decide +kernel

private theorem partP590k18h18_27 : entry false policyP590k18h18 18 18 86901 84751 5 1182671 0 59834 = true := by
  decide +kernel

private theorem partP590k18h18_28 : entry false policyP590k18h18 18 18 84751 83437 5 1167993 0 59834 = true := by
  decide +kernel

private theorem partP590k18h18_29 : entry false policyP590k18h18 18 18 83437 82556 5 1158931 0 59834 = true := by
  decide +kernel

private theorem partP590k18h18_30 : entry false policyP590k18h18 18 18 82556 82043 5 1152815 0 59834 = true := by
  decide +kernel

private theorem partP590k18h18_31 : entry false policyP590k18h18 18 18 82043 81699 5 1149237 0 59834 = true := by
  decide +kernel

private theorem partP590k18h18_33 : entry false policyP590k18h18 18 18 81699 75538 4 734365881196 0 29917 = true := by
  decide +kernel

private theorem partP590k18h18_34 : entry false policyP590k18h18 18 18 75538 67150 4 760043862920 0 29917 = true := by
  decide +kernel

private theorem partP590k18h18_35 : entry false policyP590k18h18 18 18 67150 55716 4 795571835614 0 29917 = true := by
  decide +kernel

private theorem partP590k18h18_36 : entry false policyP590k18h18 18 18 55716 39958 4 845113792792 0 29917 = true := by
  decide +kernel

private theorem partP590k18h18_37 : entry false policyP590k18h18 18 18 39958 17983 4 915687718776 0 29917 = true := by
  decide +kernel

private theorem partP590k18h18_38 : entry false policyP590k18h18 18 18 17983 0 2 539914 0 29917 = true := by
  decide +kernel

private theorem partP590k18h18_39 : entry false policyP590k18h18 18 18 81699 78806 4 620989719432 29917 59834 = true := by
  decide +kernel

private theorem partP590k18h18_40 : entry false policyP590k18h18 18 18 78806 75004 4 632797708634 29917 59834 = true := by
  decide +kernel

private theorem partP590k18h18_41 : entry false policyP590k18h18 18 18 75004 69947 4 648425693760 29917 59834 = true := by
  decide +kernel

private theorem partP590k18h18_42 : entry false policyP590k18h18 18 18 69947 63234 4 669409672644 29917 59834 = true := by
  decide +kernel

private theorem partP590k18h18_43 : entry false policyP590k18h18 18 18 63234 54325 4 697625641870 29917 59834 = true := by
  decide +kernel

private theorem partP590k18h18_44 : entry false policyP590k18h18 18 18 54325 42319 4 735733594970 29917 59834 = true := by
  decide +kernel

private theorem partP590k18h18_45 : entry false policyP590k18h18 18 18 42319 25315 4 727686 29917 59834 = true := by
  decide +kernel

private theorem partP590k18h18_46 : entry false policyP590k18h18 18 18 25315 0 4 474786 29917 59834 = true := by
  decide +kernel

private theorem chainP590k18h18_32 : ChainAt false policyP590k18h18 18 18 81699 0 59834 :=
  ChainAt.split (mid:=29917) (ChainAt.cons partP590k18h18_33 (ChainAt.cons partP590k18h18_34 (ChainAt.cons partP590k18h18_35 (ChainAt.cons partP590k18h18_36 (ChainAt.cons partP590k18h18_37 (ChainAt.endAt partP590k18h18_38)))))) (ChainAt.cons partP590k18h18_39 (ChainAt.cons partP590k18h18_40 (ChainAt.cons partP590k18h18_41 (ChainAt.cons partP590k18h18_42 (ChainAt.cons partP590k18h18_43 (ChainAt.cons partP590k18h18_44 (ChainAt.cons partP590k18h18_45 (ChainAt.endAt partP590k18h18_46))))))))

private theorem chainP590k18h18_27 : ChainAt false policyP590k18h18 18 18 86901 0 59834 :=
  ChainAt.cons partP590k18h18_27 (ChainAt.cons partP590k18h18_28 (ChainAt.cons partP590k18h18_29 (ChainAt.cons partP590k18h18_30 (ChainAt.cons partP590k18h18_31 (chainP590k18h18_32)))))

private theorem partP590k18h18_47 : entry false policyP590k18h18 18 18 90506 87706 5 1115019 59834 119669 = true := by
  decide +kernel

private theorem partP590k18h18_48 : entry false policyP590k18h18 18 18 87706 85947 5 1092171 59834 119669 = true := by
  decide +kernel

private theorem partP590k18h18_49 : entry false policyP590k18h18 18 18 85947 84882 5 1077539 59834 119669 = true := by
  decide +kernel

private theorem partP590k18h18_50 : entry false policyP590k18h18 18 18 84882 84102 5 1068569 59834 119669 = true := by
  decide +kernel

private theorem partP590k18h18_51 : entry false policyP590k18h18 18 18 84102 83649 5 1061945 59834 119669 = true := by
  decide +kernel

private theorem partP590k18h18_52 : entry false policyP590k18h18 18 18 83649 83125 5 1058077 59834 119669 = true := by
  decide +kernel

private theorem partP590k18h18_53 : entry false policyP590k18h18 18 18 83125 82808 5 1053583 59834 119669 = true := by
  decide +kernel

private theorem partP590k18h18_55 : entry false policyP590k18h18 18 18 82808 80760 5 1050853 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_56 : entry false policyP590k18h18 18 18 80760 79416 5 1033019 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_57 : entry false policyP590k18h18 18 18 79416 78547 5 1021125 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_58 : entry false policyP590k18h18 18 18 78547 77981 5 1013349 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_59 : entry false policyP590k18h18 18 18 77981 77414 4 524115532360 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_60 : entry false policyP590k18h18 18 18 77414 76688 4 526405529510 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_61 : entry false policyP590k18h18 18 18 76688 75726 4 529339525820 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_62 : entry false policyP590k18h18 18 18 75726 74438 4 533235520858 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_63 : entry false policyP590k18h18 18 18 74438 72781 4 538461514080 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_64 : entry false policyP590k18h18 18 18 72781 70564 4 545207505132 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_65 : entry false policyP590k18h18 18 18 70564 67664 4 554267492720 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_66 : entry false policyP590k18h18 18 18 67664 63802 4 566183475664 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_67 : entry false policyP590k18h18 18 18 63802 58735 4 582167451322 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_68 : entry false policyP590k18h18 18 18 58735 51902 4 603343416020 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_69 : entry false policyP590k18h18 18 18 51902 42335 4 728224 59834 89751 = true := by
  decide +kernel

private theorem partP590k18h18_70 : entry false policyP590k18h18 18 18 42335 26197 4 584708 59834 89751 = true := by
  decide +kernel

private theorem chainP590k18h18_71 : ChainAt false policyP590k18h18 18 18 26197 59834 89751 :=
  ChainAt.close (by decide +kernel : min 89751 (Maple.exteriorCost 26197) < 59834)

private theorem chainP590k18h18_62 : ChainAt false policyP590k18h18 18 18 75726 59834 89751 :=
  ChainAt.cons partP590k18h18_62 (ChainAt.cons partP590k18h18_63 (ChainAt.cons partP590k18h18_64 (ChainAt.cons partP590k18h18_65 (ChainAt.cons partP590k18h18_66 (ChainAt.cons partP590k18h18_67 (ChainAt.cons partP590k18h18_68 (ChainAt.cons partP590k18h18_69 (ChainAt.cons partP590k18h18_70 (chainP590k18h18_71)))))))))

private theorem partP590k18h18_72 : entry false policyP590k18h18 18 18 82808 80369 5 982477 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_73 : entry false policyP590k18h18 18 18 80369 78674 5 957687 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_74 : entry false policyP590k18h18 18 18 78674 77462 5 939979 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_75 : entry false policyP590k18h18 18 18 77462 76608 5 927061 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_76 : entry false policyP590k18h18 18 18 76608 75968 5 917821 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_77 : entry false policyP590k18h18 18 18 75968 75302 5 910819 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_78 : entry false policyP590k18h18 18 18 75302 74788 5 903461 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_79 : entry false policyP590k18h18 18 18 74788 74459 5 897731 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_80 : entry false policyP590k18h18 18 18 74459 74239 5 894039 89751 119669 = true := by
  decide +kernel

private theorem partP590k18h18_82 : entry false policyP590k18h18 18 18 74239 71582 4 428477320034 89751 104710 = true := by
  decide +kernel

private theorem partP590k18h18_83 : entry false policyP590k18h18 18 18 71582 67985 4 439139300034 89751 104710 = true := by
  decide +kernel

private theorem partP590k18h18_84 : entry false policyP590k18h18 18 18 67985 63028 4 453667270692 89751 104710 = true := by
  decide +kernel

private theorem partP590k18h18_85 : entry false policyP590k18h18 18 18 63028 56162 4 473863224908 89751 104710 = true := by
  decide +kernel

private theorem partP590k18h18_86 : entry false policyP590k18h18 18 18 56162 46338 4 502185146504 89751 104710 = true := by
  decide +kernel

private theorem partP590k18h18_87 : entry false policyP590k18h18 18 18 46338 27899 5 500880919734 89751 104710 = true := by
  decide +kernel

private theorem chainP590k18h18_88 : ChainAt false policyP590k18h18 18 18 27899 89751 104710 :=
  ChainAt.close (by decide +kernel : min 104710 (Maple.exteriorCost 27899) < 89751)

private theorem partP590k18h18_89 : entry false policyP590k18h18 18 18 74239 72059 5 840627 104710 119669 = true := by
  decide +kernel

private theorem partP590k18h18_90 : entry false policyP590k18h18 18 18 72059 69808 4 382309194506 104710 119669 = true := by
  decide +kernel

private theorem partP590k18h18_91 : entry false policyP590k18h18 18 18 69808 66676 4 391309172662 104710 119669 = true := by
  decide +kernel

private theorem partP590k18h18_92 : entry false policyP590k18h18 18 18 66676 62246 4 403901139318 104710 119669 = true := by
  decide +kernel

private theorem partP590k18h18_93 : entry false policyP590k18h18 18 18 62246 55650 5 381013043512 104710 119669 = true := by
  decide +kernel

private theorem partP590k18h18_94 : entry false policyP590k18h18 18 18 55650 44519 5 407486931184 104710 119669 = true := by
  decide +kernel

private theorem chainP590k18h18_95 : ChainAt false policyP590k18h18 18 18 44519 104710 119669 :=
  ChainAt.close (by decide +kernel : min 119669 (Maple.exteriorCost 44519) < 104710)

private theorem chainP590k18h18_81 : ChainAt false policyP590k18h18 18 18 74239 89751 119669 :=
  ChainAt.split (mid:=104710) (ChainAt.cons partP590k18h18_82 (ChainAt.cons partP590k18h18_83 (ChainAt.cons partP590k18h18_84 (ChainAt.cons partP590k18h18_85 (ChainAt.cons partP590k18h18_86 (ChainAt.cons partP590k18h18_87 (chainP590k18h18_88))))))) (ChainAt.cons partP590k18h18_89 (ChainAt.cons partP590k18h18_90 (ChainAt.cons partP590k18h18_91 (ChainAt.cons partP590k18h18_92 (ChainAt.cons partP590k18h18_93 (ChainAt.cons partP590k18h18_94 (chainP590k18h18_95)))))))

private theorem chainP590k18h18_79 : ChainAt false policyP590k18h18 18 18 74788 89751 119669 :=
  ChainAt.cons partP590k18h18_79 (ChainAt.cons partP590k18h18_80 (chainP590k18h18_81))

private theorem chainP590k18h18_54 : ChainAt false policyP590k18h18 18 18 82808 59834 119669 :=
  ChainAt.split (mid:=89751) (ChainAt.cons partP590k18h18_55 (ChainAt.cons partP590k18h18_56 (ChainAt.cons partP590k18h18_57 (ChainAt.cons partP590k18h18_58 (ChainAt.cons partP590k18h18_59 (ChainAt.cons partP590k18h18_60 (ChainAt.cons partP590k18h18_61 (chainP590k18h18_62)))))))) (ChainAt.cons partP590k18h18_72 (ChainAt.cons partP590k18h18_73 (ChainAt.cons partP590k18h18_74 (ChainAt.cons partP590k18h18_75 (ChainAt.cons partP590k18h18_76 (ChainAt.cons partP590k18h18_77 (ChainAt.cons partP590k18h18_78 (chainP590k18h18_79))))))))

private theorem chainP590k18h18_48 : ChainAt false policyP590k18h18 18 18 87706 59834 119669 :=
  ChainAt.cons partP590k18h18_48 (ChainAt.cons partP590k18h18_49 (ChainAt.cons partP590k18h18_50 (ChainAt.cons partP590k18h18_51 (ChainAt.cons partP590k18h18_52 (ChainAt.cons partP590k18h18_53 (chainP590k18h18_54))))))

private theorem chainP590k18h18_25 : ChainAt false policyP590k18h18 18 18 90506 0 119669 :=
  ChainAt.split (mid:=59834) (ChainAt.cons partP590k18h18_26 (chainP590k18h18_27)) (ChainAt.cons partP590k18h18_47 (chainP590k18h18_48))

private theorem partP590k18h18_96 : entry false policyP590k18h18 18 18 105348 100704 5 1129133 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_97 : entry false policyP590k18h18 18 18 100704 97024 5 1086173 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_98 : entry false policyP590k18h18 18 18 97024 93751 5 1050511 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_99 : entry false policyP590k18h18 18 18 93751 90896 5 1017413 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_100 : entry false policyP590k18h18 18 18 90896 88284 5 987341 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_101 : entry false policyP590k18h18 18 18 88284 85978 5 958723 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_102 : entry false policyP590k18h18 18 18 85978 84002 5 932473 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_103 : entry false policyP590k18h18 18 18 84002 82239 5 909155 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_104 : entry false policyP590k18h18 18 18 82239 80348 5 887641 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_105 : entry false policyP590k18h18 18 18 80348 78646 5 863735 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_106 : entry false policyP590k18h18 18 18 78646 77017 5 841403 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_107 : entry false policyP590k18h18 18 18 77017 75454 5 819221 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_108 : entry false policyP590k18h18 18 18 75454 73654 5 797101 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_109 : entry false policyP590k18h18 18 18 73654 71904 5 770481 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_110 : entry false policyP590k18h18 18 18 71904 70119 5 743245 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_111 : entry false policyP590k18h18 18 18 70119 68169 5 713843 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_112 : entry false policyP590k18h18 18 18 68169 65935 5 679467 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_113 : entry false policyP590k18h18 18 18 65935 62777 5 311916948326 119669 1000000 = true := by
  decide +kernel

private theorem partP590k18h18_114 : entry false policyP590k18h18 18 18 62777 55602 5 324364890266 119669 1000000 = true := by
  decide +kernel

private theorem chainP590k18h18_115 : ChainAt false policyP590k18h18 18 18 55602 119669 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 55602) < 119669)

private theorem chainP590k18h18_106 : ChainAt false policyP590k18h18 18 18 78646 119669 1000000 :=
  ChainAt.cons partP590k18h18_106 (ChainAt.cons partP590k18h18_107 (ChainAt.cons partP590k18h18_108 (ChainAt.cons partP590k18h18_109 (ChainAt.cons partP590k18h18_110 (ChainAt.cons partP590k18h18_111 (ChainAt.cons partP590k18h18_112 (ChainAt.cons partP590k18h18_113 (ChainAt.cons partP590k18h18_114 (chainP590k18h18_115)))))))))

private theorem chainP590k18h18_16 : ChainAt false policyP590k18h18 18 18 105348 0 1000000 :=
  ChainAt.split (mid:=119669) (ChainAt.cons partP590k18h18_17 (ChainAt.cons partP590k18h18_18 (ChainAt.cons partP590k18h18_19 (ChainAt.cons partP590k18h18_20 (ChainAt.cons partP590k18h18_21 (ChainAt.cons partP590k18h18_22 (ChainAt.cons partP590k18h18_23 (ChainAt.cons partP590k18h18_24 (chainP590k18h18_25))))))))) (ChainAt.cons partP590k18h18_96 (ChainAt.cons partP590k18h18_97 (ChainAt.cons partP590k18h18_98 (ChainAt.cons partP590k18h18_99 (ChainAt.cons partP590k18h18_100 (ChainAt.cons partP590k18h18_101 (ChainAt.cons partP590k18h18_102 (ChainAt.cons partP590k18h18_103 (ChainAt.cons partP590k18h18_104 (ChainAt.cons partP590k18h18_105 (chainP590k18h18_106)))))))))))

private theorem chainP590k18h18_13 : ChainAt false policyP590k18h18 18 18 106226 0 1000000 :=
  ChainAt.cons partP590k18h18_13 (ChainAt.cons partP590k18h18_14 (ChainAt.cons partP590k18h18_15 (chainP590k18h18_16)))

private theorem coverP590k18h18 : Covers false policyP590k18h18 18 18 :=
  ChainAt.cons partP590k18h18_0 (ChainAt.cons partP590k18h18_1 (ChainAt.cons partP590k18h18_2 (ChainAt.cons partP590k18h18_3 (ChainAt.cons partP590k18h18_4 (ChainAt.cons partP590k18h18_5 (ChainAt.cons partP590k18h18_6 (ChainAt.cons partP590k18h18_7 (ChainAt.cons partP590k18h18_8 (ChainAt.cons partP590k18h18_9 (ChainAt.cons partP590k18h18_10 (ChainAt.cons partP590k18h18_11 (ChainAt.cons partP590k18h18_12 (chainP590k18h18_13)))))))))))))

theorem rangeP590k18h18 : Section false 590 596 18 18 :=
  section_of (p:=10138) (u:=99585) (P:=37588) coverP590k18h18 tollP590k18h18 gainP590k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
