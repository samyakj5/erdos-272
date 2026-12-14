module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 577 to 578, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP577k17h17 : Mid.Policy := ⟨577, 578, 8, 5, 10070, 98654, false⟩

private theorem gainP577k17h17 : WorstPoint.Gram.checkGain false 17 34458 577 2 = true := by
  decide +kernel

private theorem tollP577k17h17 : WorstPoint.crestToll policyP577k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP577k17h17_0 : entry false policyP577k17h17 17 17 254000 164358 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_1 : entry false policyP577k17h17 17 17 164358 141273 4 1625155 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_2 : entry false policyP577k17h17 17 17 141273 129200 4 1506965 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_3 : entry false policyP577k17h17 17 17 129200 122604 4 1441289 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_4 : entry false policyP577k17h17 17 17 122604 113622 4 1404107 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_5 : entry false policyP577k17h17 17 17 113622 106241 4 1351827 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_6 : entry false policyP577k17h17 17 17 106241 101279 4 1307297 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_7 : entry false policyP577k17h17 17 17 101279 98075 4 1276487 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_8 : entry false policyP577k17h17 17 17 98075 96044 4 1256189 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_9 : entry false policyP577k17h17 17 17 96044 94602 4 1243151 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_10 : entry false policyP577k17h17 17 17 94602 93694 4 1233809 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_11 : entry false policyP577k17h17 17 17 93694 93134 4 1227891 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_12 : entry false policyP577k17h17 17 17 93134 92798 4 1224227 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_13 : entry false policyP577k17h17 17 17 92798 92469 4 1222023 0 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_15 : entry false policyP577k17h17 17 17 92469 86795 4 1219861 0 103098 = true := by
  decide +kernel

private theorem partP577k17h17_16 : entry false policyP577k17h17 17 17 86795 83744 4 1181951 0 103098 = true := by
  decide +kernel

private theorem partP577k17h17_17 : entry false policyP577k17h17 17 17 83744 82200 4 1161055 0 103098 = true := by
  decide +kernel

private theorem partP577k17h17_18 : entry false policyP577k17h17 17 17 82200 81472 4 1150333 0 103098 = true := by
  decide +kernel

private theorem partP577k17h17_19 : entry false policyP577k17h17 17 17 81472 81079 4 1145245 0 103098 = true := by
  decide +kernel

private theorem partP577k17h17_21 : entry false policyP577k17h17 17 17 81079 78062 4 1142487 0 51549 = true := by
  decide +kernel

private theorem partP577k17h17_22 : entry false policyP577k17h17 17 17 78062 76540 4 1121095 0 51549 = true := by
  decide +kernel

private theorem partP577k17h17_23 : entry false policyP577k17h17 17 17 76540 75687 4 1110147 0 51549 = true := by
  decide +kernel

private theorem partP577k17h17_24 : entry false policyP577k17h17 17 17 75687 75193 4 1103963 0 51549 = true := by
  decide +kernel

private theorem partP577k17h17_26 : entry false policyP577k17h17 17 17 75193 73426 4 1100365 0 25774 = true := by
  decide +kernel

private theorem partP577k17h17_27 : entry false policyP577k17h17 17 17 73426 72450 4 1087401 0 25774 = true := by
  decide +kernel

private theorem partP577k17h17_28 : entry false policyP577k17h17 17 17 72450 71991 4 1080173 0 25774 = true := by
  decide +kernel

private theorem partP577k17h17_29 : entry false policyP577k17h17 17 17 71991 71767 4 1076757 0 25774 = true := by
  decide +kernel

private theorem partP577k17h17_31 : entry false policyP577k17h17 17 17 71767 68725 4 777085852170 0 12887 = true := by
  decide +kernel

private theorem partP577k17h17_32 : entry false policyP577k17h17 17 17 68725 64105 4 790007842136 0 12887 = true := by
  decide +kernel

private theorem partP577k17h17_33 : entry false policyP577k17h17 17 17 64105 57079 4 809807826076 0 12887 = true := by
  decide +kernel

private theorem partP577k17h17_34 : entry false policyP577k17h17 17 17 57079 46392 4 840327799486 0 12887 = true := by
  decide +kernel

private theorem partP577k17h17_35 : entry false policyP577k17h17 17 17 46392 29721 4 887757752820 0 12887 = true := by
  decide +kernel

private theorem partP577k17h17_36 : entry false policyP577k17h17 17 17 29721 3050 4 964377657478 0 12887 = true := by
  decide +kernel

private theorem partP577k17h17_37 : entry false policyP577k17h17 17 17 3050 0 2 224418 0 12887 = true := by
  decide +kernel

private theorem partP577k17h17_38 : entry false policyP577k17h17 17 17 71767 69618 4 727723779670 12887 25774 = true := by
  decide +kernel

private theorem partP577k17h17_39 : entry false policyP577k17h17 17 17 69618 66412 4 736771771766 12887 25774 = true := by
  decide +kernel

private theorem partP577k17h17_40 : entry false policyP577k17h17 17 17 66412 61586 4 750349759510 12887 25774 = true := by
  decide +kernel

private theorem partP577k17h17_41 : entry false policyP577k17h17 17 17 61586 54320 4 770977739912 12887 25774 = true := by
  decide +kernel

private theorem partP577k17h17_42 : entry false policyP577k17h17 17 17 54320 43322 4 802473707364 12887 25774 = true := by
  decide +kernel

private theorem partP577k17h17_43 : entry false policyP577k17h17 17 17 43322 26265 4 851205649072 12887 25774 = true := by
  decide +kernel

private theorem partP577k17h17_44 : entry false policyP577k17h17 17 17 26265 0 4 929541522570 12887 25774 = true := by
  decide +kernel

private theorem chainP577k17h17_30 : ChainAt false policyP577k17h17 17 17 71767 0 25774 :=
  ChainAt.split (mid:=12887) (ChainAt.cons partP577k17h17_31 (ChainAt.cons partP577k17h17_32 (ChainAt.cons partP577k17h17_33 (ChainAt.cons partP577k17h17_34 (ChainAt.cons partP577k17h17_35 (ChainAt.cons partP577k17h17_36 (ChainAt.endAt partP577k17h17_37))))))) (ChainAt.cons partP577k17h17_38 (ChainAt.cons partP577k17h17_39 (ChainAt.cons partP577k17h17_40 (ChainAt.cons partP577k17h17_41 (ChainAt.cons partP577k17h17_42 (ChainAt.cons partP577k17h17_43 (ChainAt.endAt partP577k17h17_44)))))))

private theorem chainP577k17h17_27 : ChainAt false policyP577k17h17 17 17 73426 0 25774 :=
  ChainAt.cons partP577k17h17_27 (ChainAt.cons partP577k17h17_28 (ChainAt.cons partP577k17h17_29 (chainP577k17h17_30)))

private theorem partP577k17h17_45 : entry false policyP577k17h17 17 17 75193 73929 4 1054837 25774 51549 = true := by
  decide +kernel

private theorem partP577k17h17_46 : entry false policyP577k17h17 17 17 73929 73240 4 1044671 25774 51549 = true := by
  decide +kernel

private theorem partP577k17h17_47 : entry false policyP577k17h17 17 17 73240 72875 4 1039085 25774 51549 = true := by
  decide +kernel

private theorem partP577k17h17_49 : entry false policyP577k17h17 17 17 72875 71860 4 1036113 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_50 : entry false policyP577k17h17 17 17 71860 70819 4 678281706080 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_51 : entry false policyP577k17h17 17 17 70819 69275 4 682623701822 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_52 : entry false policyP577k17h17 17 17 69275 67005 4 689083695386 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_53 : entry false policyP577k17h17 17 17 67005 63570 4 698621685636 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_54 : entry false policyP577k17h17 17 17 63570 58419 4 713145670192 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_55 : entry false policyP577k17h17 17 17 58419 50714 4 735137645280 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_56 : entry false policyP577k17h17 17 17 50714 38957 4 768525603256 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_57 : entry false policyP577k17h17 17 17 38957 20535 4 820683523644 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_58 : entry false policyP577k17h17 17 17 20535 0 3 408648 25774 38661 = true := by
  decide +kernel

private theorem partP577k17h17_59 : entry false policyP577k17h17 17 17 72875 71987 4 1009645 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_60 : entry false policyP577k17h17 17 17 71987 71512 4 1001965 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_61 : entry false policyP577k17h17 17 17 71512 71238 4 997831 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_62 : entry false policyP577k17h17 17 17 71238 70953 4 632105627540 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_63 : entry false policyP577k17h17 17 17 70953 70546 4 633287626226 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_64 : entry false policyP577k17h17 17 17 70546 69959 4 634973624334 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_65 : entry false policyP577k17h17 17 17 69959 69071 4 637411621590 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_66 : entry false policyP577k17h17 17 17 69071 67746 4 641101617380 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_67 : entry false policyP577k17h17 17 17 67746 65770 4 646623610986 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_68 : entry false policyP577k17h17 17 17 65770 62844 4 654887601174 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_69 : entry false policyP577k17h17 17 17 62844 58397 4 667191585994 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_70 : entry false policyP577k17h17 17 17 58397 51738 4 686045561258 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_71 : entry false policyP577k17h17 17 17 51738 41608 4 714637519692 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_72 : entry false policyP577k17h17 17 17 41608 25838 4 758999441844 38661 51549 = true := by
  decide +kernel

private theorem partP577k17h17_73 : entry false policyP577k17h17 17 17 25838 0 4 412644 38661 51549 = true := by
  decide +kernel

private theorem chainP577k17h17_70 : ChainAt false policyP577k17h17 17 17 58397 38661 51549 :=
  ChainAt.cons partP577k17h17_70 (ChainAt.cons partP577k17h17_71 (ChainAt.cons partP577k17h17_72 (ChainAt.endAt partP577k17h17_73)))

private theorem chainP577k17h17_48 : ChainAt false policyP577k17h17 17 17 72875 25774 51549 :=
  ChainAt.split (mid:=38661) (ChainAt.cons partP577k17h17_49 (ChainAt.cons partP577k17h17_50 (ChainAt.cons partP577k17h17_51 (ChainAt.cons partP577k17h17_52 (ChainAt.cons partP577k17h17_53 (ChainAt.cons partP577k17h17_54 (ChainAt.cons partP577k17h17_55 (ChainAt.cons partP577k17h17_56 (ChainAt.cons partP577k17h17_57 (ChainAt.endAt partP577k17h17_58)))))))))) (ChainAt.cons partP577k17h17_59 (ChainAt.cons partP577k17h17_60 (ChainAt.cons partP577k17h17_61 (ChainAt.cons partP577k17h17_62 (ChainAt.cons partP577k17h17_63 (ChainAt.cons partP577k17h17_64 (ChainAt.cons partP577k17h17_65 (ChainAt.cons partP577k17h17_66 (ChainAt.cons partP577k17h17_67 (ChainAt.cons partP577k17h17_68 (ChainAt.cons partP577k17h17_69 (chainP577k17h17_70))))))))))))

private theorem chainP577k17h17_46 : ChainAt false policyP577k17h17 17 17 73929 25774 51549 :=
  ChainAt.cons partP577k17h17_46 (ChainAt.cons partP577k17h17_47 (chainP577k17h17_48))

private theorem chainP577k17h17_25 : ChainAt false policyP577k17h17 17 17 75193 0 51549 :=
  ChainAt.split (mid:=25774) (ChainAt.cons partP577k17h17_26 (chainP577k17h17_27)) (ChainAt.cons partP577k17h17_45 (chainP577k17h17_46))

private theorem partP577k17h17_74 : entry false policyP577k17h17 17 17 81079 78936 4 1052919 51549 103098 = true := by
  decide +kernel

private theorem partP577k17h17_75 : entry false policyP577k17h17 17 17 78936 77762 4 1034625 51549 103098 = true := by
  decide +kernel

private theorem partP577k17h17_76 : entry false policyP577k17h17 17 17 77762 77168 4 1024449 51549 103098 = true := by
  decide +kernel

private theorem partP577k17h17_77 : entry false policyP577k17h17 17 17 77168 76806 4 1019257 51549 103098 = true := by
  decide +kernel

private theorem partP577k17h17_79 : entry false policyP577k17h17 17 17 76806 75109 4 1016079 51549 77323 = true := by
  decide +kernel

private theorem partP577k17h17_80 : entry false policyP577k17h17 17 17 75109 74143 4 1001027 51549 77323 = true := by
  decide +kernel

private theorem partP577k17h17_81 : entry false policyP577k17h17 17 17 74143 73668 4 992345 51549 77323 = true := by
  decide +kernel

private theorem partP577k17h17_82 : entry false policyP577k17h17 17 17 73668 73364 4 988043 51549 77323 = true := by
  decide +kernel

private theorem partP577k17h17_84 : entry false policyP577k17h17 17 17 73364 72293 4 985281 51549 64436 = true := by
  decide +kernel

private theorem partP577k17h17_85 : entry false policyP577k17h17 17 17 72293 71698 4 975475 51549 64436 = true := by
  decide +kernel

private theorem partP577k17h17_86 : entry false policyP577k17h17 17 17 71698 71373 4 969979 51549 64436 = true := by
  decide +kernel

private theorem partP577k17h17_88 : entry false policyP577k17h17 17 17 71373 70534 4 583075550034 51549 57992 = true := by
  decide +kernel

private theorem partP577k17h17_89 : entry false policyP577k17h17 17 17 70534 69273 4 586525545648 51549 57992 = true := by
  decide +kernel

private theorem partP577k17h17_90 : entry false policyP577k17h17 17 17 69273 67384 4 591725538932 51549 57992 = true := by
  decide +kernel

private theorem partP577k17h17_91 : entry false policyP577k17h17 17 17 67384 64508 4 599541528572 51549 57992 = true := by
  decide +kernel

private theorem partP577k17h17_92 : entry false policyP577k17h17 17 17 64508 60195 4 611501512064 51549 57992 = true := by
  decide +kernel

private theorem partP577k17h17_93 : entry false policyP577k17h17 17 17 60195 53607 4 629579485424 51549 57992 = true := by
  decide +kernel

private theorem partP577k17h17_94 : entry false policyP577k17h17 17 17 53607 43497 4 657529439378 51549 57992 = true := by
  decide +kernel

private theorem partP577k17h17_95 : entry false policyP577k17h17 17 17 43497 27499 4 701253350254 51549 57992 = true := by
  decide +kernel

private theorem partP577k17h17_96 : entry false policyP577k17h17 17 17 27499 0 4 302112 51549 57992 = true := by
  decide +kernel

private theorem chainP577k17h17_94 : ChainAt false policyP577k17h17 17 17 53607 51549 57992 :=
  ChainAt.cons partP577k17h17_94 (ChainAt.cons partP577k17h17_95 (ChainAt.endAt partP577k17h17_96))

private theorem partP577k17h17_97 : entry false policyP577k17h17 17 17 71373 70691 4 951051 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_98 : entry false policyP577k17h17 17 17 70691 69971 4 561747506210 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_99 : entry false policyP577k17h17 17 17 69971 68903 4 564703502154 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_100 : entry false policyP577k17h17 17 17 68903 67274 4 569095496032 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_101 : entry false policyP577k17h17 17 17 67274 64796 4 575813486446 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_102 : entry false policyP577k17h17 17 17 64796 61119 4 586079471244 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_103 : entry false policyP577k17h17 17 17 61119 55483 4 601415447146 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_104 : entry false policyP577k17h17 17 17 55483 46810 4 625161405900 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_105 : entry false policyP577k17h17 17 17 46810 33195 4 662299328122 57992 64436 = true := by
  decide +kernel

private theorem partP577k17h17_106 : entry false policyP577k17h17 17 17 33195 10178 4 722151125610 57992 64436 = true := by
  decide +kernel

private theorem chainP577k17h17_107 : ChainAt false policyP577k17h17 17 17 10178 57992 64436 :=
  ChainAt.close (by decide +kernel : min 64436 (Maple.exteriorCost 10178) < 57992)

private theorem chainP577k17h17_103 : ChainAt false policyP577k17h17 17 17 61119 57992 64436 :=
  ChainAt.cons partP577k17h17_103 (ChainAt.cons partP577k17h17_104 (ChainAt.cons partP577k17h17_105 (ChainAt.cons partP577k17h17_106 (chainP577k17h17_107))))

private theorem chainP577k17h17_87 : ChainAt false policyP577k17h17 17 17 71373 51549 64436 :=
  ChainAt.split (mid:=57992) (ChainAt.cons partP577k17h17_88 (ChainAt.cons partP577k17h17_89 (ChainAt.cons partP577k17h17_90 (ChainAt.cons partP577k17h17_91 (ChainAt.cons partP577k17h17_92 (ChainAt.cons partP577k17h17_93 (chainP577k17h17_94))))))) (ChainAt.cons partP577k17h17_97 (ChainAt.cons partP577k17h17_98 (ChainAt.cons partP577k17h17_99 (ChainAt.cons partP577k17h17_100 (ChainAt.cons partP577k17h17_101 (ChainAt.cons partP577k17h17_102 (chainP577k17h17_103)))))))

private theorem partP577k17h17_108 : entry false policyP577k17h17 17 17 73364 72288 4 953933 64436 77323 = true := by
  decide +kernel

private theorem partP577k17h17_109 : entry false policyP577k17h17 17 17 72288 71670 4 943389 64436 77323 = true := by
  decide +kernel

private theorem partP577k17h17_110 : entry false policyP577k17h17 17 17 71670 71332 4 937269 64436 77323 = true := by
  decide +kernel

private theorem partP577k17h17_112 : entry false policyP577k17h17 17 17 71332 70630 4 933903 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_113 : entry false policyP577k17h17 17 17 70630 70232 4 926865 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_114 : entry false policyP577k17h17 17 17 70232 69720 4 539557462402 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_115 : entry false policyP577k17h17 17 17 69720 68953 4 541653459300 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_116 : entry false policyP577k17h17 17 17 68953 67793 4 544797454590 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_117 : entry false policyP577k17h17 17 17 67793 66046 4 549563447326 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_118 : entry false policyP577k17h17 17 17 66046 63415 4 556761436040 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_119 : entry false policyP577k17h17 17 17 63415 59379 4 567651418198 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_120 : entry false policyP577k17h17 17 17 59379 53230 4 584479388564 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_121 : entry false policyP577k17h17 17 17 53230 43659 4 610405336756 64436 70879 = true := by
  decide +kernel

private theorem partP577k17h17_122 : entry false policyP577k17h17 17 17 43659 28325 4 651485230704 64436 70879 = true := by
  decide +kernel

private theorem chainP577k17h17_123 : ChainAt false policyP577k17h17 17 17 28325 64436 70879 :=
  ChainAt.close (by decide +kernel : min 70879 (Maple.exteriorCost 28325) < 64436)

private theorem chainP577k17h17_118 : ChainAt false policyP577k17h17 17 17 66046 64436 70879 :=
  ChainAt.cons partP577k17h17_118 (ChainAt.cons partP577k17h17_119 (ChainAt.cons partP577k17h17_120 (ChainAt.cons partP577k17h17_121 (ChainAt.cons partP577k17h17_122 (chainP577k17h17_123)))))

private theorem partP577k17h17_124 : entry false policyP577k17h17 17 17 71332 70571 4 916227 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_125 : entry false policyP577k17h17 17 17 70571 70007 5 908289 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_126 : entry false policyP577k17h17 17 17 70007 69557 5 902353 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_127 : entry false policyP577k17h17 17 17 69557 69109 4 518315415896 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_128 : entry false policyP577k17h17 17 17 69109 68427 4 520145412948 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_129 : entry false policyP577k17h17 17 17 68427 67399 4 522935408402 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_130 : entry false policyP577k17h17 17 17 67399 65833 4 527147401420 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_131 : entry false policyP577k17h17 17 17 65833 63476 4 533581390460 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_132 : entry false policyP577k17h17 17 17 63476 59862 4 543303373172 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_133 : entry false policyP577k17h17 17 17 59862 54340 4 558309344556 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_134 : entry false policyP577k17h17 17 17 54340 45756 4 581465294626 70879 77323 = true := by
  decide +kernel

private theorem partP577k17h17_135 : entry false policyP577k17h17 17 17 45756 31865 4 618033193602 70879 77323 = true := by
  decide +kernel

private theorem chainP577k17h17_136 : ChainAt false policyP577k17h17 17 17 31865 70879 77323 :=
  ChainAt.close (by decide +kernel : min 77323 (Maple.exteriorCost 31865) < 70879)

private theorem chainP577k17h17_130 : ChainAt false policyP577k17h17 17 17 67399 70879 77323 :=
  ChainAt.cons partP577k17h17_130 (ChainAt.cons partP577k17h17_131 (ChainAt.cons partP577k17h17_132 (ChainAt.cons partP577k17h17_133 (ChainAt.cons partP577k17h17_134 (ChainAt.cons partP577k17h17_135 (chainP577k17h17_136))))))

private theorem chainP577k17h17_111 : ChainAt false policyP577k17h17 17 17 71332 64436 77323 :=
  ChainAt.split (mid:=70879) (ChainAt.cons partP577k17h17_112 (ChainAt.cons partP577k17h17_113 (ChainAt.cons partP577k17h17_114 (ChainAt.cons partP577k17h17_115 (ChainAt.cons partP577k17h17_116 (ChainAt.cons partP577k17h17_117 (chainP577k17h17_118))))))) (ChainAt.cons partP577k17h17_124 (ChainAt.cons partP577k17h17_125 (ChainAt.cons partP577k17h17_126 (ChainAt.cons partP577k17h17_127 (ChainAt.cons partP577k17h17_128 (ChainAt.cons partP577k17h17_129 (chainP577k17h17_130)))))))

private theorem chainP577k17h17_83 : ChainAt false policyP577k17h17 17 17 73364 51549 77323 :=
  ChainAt.split (mid:=64436) (ChainAt.cons partP577k17h17_84 (ChainAt.cons partP577k17h17_85 (ChainAt.cons partP577k17h17_86 (chainP577k17h17_87)))) (ChainAt.cons partP577k17h17_108 (ChainAt.cons partP577k17h17_109 (ChainAt.cons partP577k17h17_110 (chainP577k17h17_111))))

private theorem chainP577k17h17_80 : ChainAt false policyP577k17h17 17 17 75109 51549 77323 :=
  ChainAt.cons partP577k17h17_80 (ChainAt.cons partP577k17h17_81 (ChainAt.cons partP577k17h17_82 (chainP577k17h17_83)))

private theorem partP577k17h17_137 : entry false policyP577k17h17 17 17 76806 75091 4 954541 77323 103098 = true := by
  decide +kernel

private theorem partP577k17h17_138 : entry false policyP577k17h17 17 17 75091 74052 4 937123 77323 103098 = true := by
  decide +kernel

private theorem partP577k17h17_139 : entry false policyP577k17h17 17 17 74052 73466 4 926379 77323 103098 = true := by
  decide +kernel

private theorem partP577k17h17_140 : entry false policyP577k17h17 17 17 73466 73141 4 920253 77323 103098 = true := by
  decide +kernel

private theorem partP577k17h17_142 : entry false policyP577k17h17 17 17 73141 72019 4 916833 77323 90210 = true := by
  decide +kernel

private theorem partP577k17h17_143 : entry false policyP577k17h17 17 17 72019 71386 4 904907 77323 90210 = true := by
  decide +kernel

private theorem partP577k17h17_144 : entry false policyP577k17h17 17 17 71386 71018 4 898095 77323 90210 = true := by
  decide +kernel

private theorem partP577k17h17_145 : entry false policyP577k17h17 17 17 71018 70730 5 894105 77323 90210 = true := by
  decide +kernel

private theorem partP577k17h17_146 : entry false policyP577k17h17 17 17 70730 70487 5 890969 77323 90210 = true := by
  decide +kernel

private theorem partP577k17h17_148 : entry false policyP577k17h17 17 17 70487 69614 5 888311 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_149 : entry false policyP577k17h17 17 17 69614 68922 5 878683 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_150 : entry false policyP577k17h17 17 17 68922 68331 5 870957 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_151 : entry false policyP577k17h17 17 17 68331 67649 4 499373363664 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_152 : entry false policyP577k17h17 17 17 67649 66617 4 502157358680 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_153 : entry false policyP577k17h17 17 17 66617 65021 4 506377350976 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_154 : entry false policyP577k17h17 17 17 65021 62616 4 512921338660 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_155 : entry false policyP577k17h17 17 17 62616 58873 4 522825319094 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_156 : entry false policyP577k17h17 17 17 58873 53137 4 538341285818 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_157 : entry false policyP577k17h17 17 17 53137 44046 4 562365226014 77323 83766 = true := by
  decide +kernel

private theorem partP577k17h17_158 : entry false policyP577k17h17 17 17 44046 28866 4 601077090998 77323 83766 = true := by
  decide +kernel

private theorem chainP577k17h17_159 : ChainAt false policyP577k17h17 17 17 28866 77323 83766 :=
  ChainAt.close (by decide +kernel : min 83766 (Maple.exteriorCost 28866) < 77323)

private theorem chainP577k17h17_152 : ChainAt false policyP577k17h17 17 17 67649 77323 83766 :=
  ChainAt.cons partP577k17h17_152 (ChainAt.cons partP577k17h17_153 (ChainAt.cons partP577k17h17_154 (ChainAt.cons partP577k17h17_155 (ChainAt.cons partP577k17h17_156 (ChainAt.cons partP577k17h17_157 (ChainAt.cons partP577k17h17_158 (chainP577k17h17_159)))))))

private theorem partP577k17h17_160 : entry false policyP577k17h17 17 17 70487 69274 5 867989 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_161 : entry false policyP577k17h17 17 17 69274 68234 5 853923 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_162 : entry false policyP577k17h17 17 17 68234 67316 5 841629 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_163 : entry false policyP577k17h17 17 17 67316 66412 4 479621310204 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_164 : entry false policyP577k17h17 17 17 66412 65045 4 483307302832 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_165 : entry false policyP577k17h17 17 17 65045 62974 4 488895291332 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_166 : entry false policyP577k17h17 17 17 62974 59723 4 497389273016 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_167 : entry false policyP577k17h17 17 17 59723 54684 4 510801241760 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_168 : entry false policyP577k17h17 17 17 54684 46681 4 531775185396 83766 90210 = true := by
  decide +kernel

private theorem partP577k17h17_169 : entry false policyP577k17h17 17 17 46681 33250 4 565569060394 83766 90210 = true := by
  decide +kernel

private theorem chainP577k17h17_170 : ChainAt false policyP577k17h17 17 17 33250 83766 90210 :=
  ChainAt.close (by decide +kernel : min 90210 (Maple.exteriorCost 33250) < 83766)

private theorem chainP577k17h17_164 : ChainAt false policyP577k17h17 17 17 66412 83766 90210 :=
  ChainAt.cons partP577k17h17_164 (ChainAt.cons partP577k17h17_165 (ChainAt.cons partP577k17h17_166 (ChainAt.cons partP577k17h17_167 (ChainAt.cons partP577k17h17_168 (ChainAt.cons partP577k17h17_169 (chainP577k17h17_170))))))

private theorem chainP577k17h17_147 : ChainAt false policyP577k17h17 17 17 70487 77323 90210 :=
  ChainAt.split (mid:=83766) (ChainAt.cons partP577k17h17_148 (ChainAt.cons partP577k17h17_149 (ChainAt.cons partP577k17h17_150 (ChainAt.cons partP577k17h17_151 (chainP577k17h17_152))))) (ChainAt.cons partP577k17h17_160 (ChainAt.cons partP577k17h17_161 (ChainAt.cons partP577k17h17_162 (ChainAt.cons partP577k17h17_163 (chainP577k17h17_164)))))

private theorem partP577k17h17_171 : entry false policyP577k17h17 17 17 73141 71768 4 877565 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_172 : entry false policyP577k17h17 17 17 71768 70628 5 861545 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_173 : entry false policyP577k17h17 17 17 70628 69638 5 847949 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_174 : entry false policyP577k17h17 17 17 69638 68755 5 835913 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_175 : entry false policyP577k17h17 17 17 68755 67959 5 824987 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_176 : entry false policyP577k17h17 17 17 67959 67279 5 814975 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_177 : entry false policyP577k17h17 17 17 67279 66596 5 806295 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_178 : entry false policyP577k17h17 17 17 66596 66015 5 797453 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_179 : entry false policyP577k17h17 17 17 66015 65536 5 789829 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_180 : entry false policyP577k17h17 17 17 65536 65053 5 783471 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_181 : entry false policyP577k17h17 17 17 65053 64552 5 776991 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_182 : entry false policyP577k17h17 17 17 64552 64097 5 770195 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_183 : entry false policyP577k17h17 17 17 64097 63448 4 468901232852 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_184 : entry false policyP577k17h17 17 17 63448 62455 4 471557226486 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_185 : entry false policyP577k17h17 17 17 62455 60923 4 475625216468 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_186 : entry false policyP577k17h17 17 17 60923 58599 4 481919200302 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_187 : entry false policyP577k17h17 17 17 58599 54960 4 491505173888 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_188 : entry false policyP577k17h17 17 17 54960 49037 4 506613126698 90210 103098 = true := by
  decide +kernel

private theorem partP577k17h17_189 : entry false policyP577k17h17 17 17 49037 39000 4 531459024360 90210 103098 = true := by
  decide +kernel

private theorem chainP577k17h17_190 : ChainAt false policyP577k17h17 17 17 39000 90210 103098 :=
  ChainAt.close (by decide +kernel : min 103098 (Maple.exteriorCost 39000) < 90210)

private theorem chainP577k17h17_181 : ChainAt false policyP577k17h17 17 17 65053 90210 103098 :=
  ChainAt.cons partP577k17h17_181 (ChainAt.cons partP577k17h17_182 (ChainAt.cons partP577k17h17_183 (ChainAt.cons partP577k17h17_184 (ChainAt.cons partP577k17h17_185 (ChainAt.cons partP577k17h17_186 (ChainAt.cons partP577k17h17_187 (ChainAt.cons partP577k17h17_188 (ChainAt.cons partP577k17h17_189 (chainP577k17h17_190)))))))))

private theorem chainP577k17h17_141 : ChainAt false policyP577k17h17 17 17 73141 77323 103098 :=
  ChainAt.split (mid:=90210) (ChainAt.cons partP577k17h17_142 (ChainAt.cons partP577k17h17_143 (ChainAt.cons partP577k17h17_144 (ChainAt.cons partP577k17h17_145 (ChainAt.cons partP577k17h17_146 (chainP577k17h17_147)))))) (ChainAt.cons partP577k17h17_171 (ChainAt.cons partP577k17h17_172 (ChainAt.cons partP577k17h17_173 (ChainAt.cons partP577k17h17_174 (ChainAt.cons partP577k17h17_175 (ChainAt.cons partP577k17h17_176 (ChainAt.cons partP577k17h17_177 (ChainAt.cons partP577k17h17_178 (ChainAt.cons partP577k17h17_179 (ChainAt.cons partP577k17h17_180 (chainP577k17h17_181)))))))))))

private theorem chainP577k17h17_138 : ChainAt false policyP577k17h17 17 17 75091 77323 103098 :=
  ChainAt.cons partP577k17h17_138 (ChainAt.cons partP577k17h17_139 (ChainAt.cons partP577k17h17_140 (chainP577k17h17_141)))

private theorem chainP577k17h17_78 : ChainAt false policyP577k17h17 17 17 76806 51549 103098 :=
  ChainAt.split (mid:=77323) (ChainAt.cons partP577k17h17_79 (chainP577k17h17_80)) (ChainAt.cons partP577k17h17_137 (chainP577k17h17_138))

private theorem chainP577k17h17_20 : ChainAt false policyP577k17h17 17 17 81079 0 103098 :=
  ChainAt.split (mid:=51549) (ChainAt.cons partP577k17h17_21 (ChainAt.cons partP577k17h17_22 (ChainAt.cons partP577k17h17_23 (ChainAt.cons partP577k17h17_24 (chainP577k17h17_25))))) (ChainAt.cons partP577k17h17_74 (ChainAt.cons partP577k17h17_75 (ChainAt.cons partP577k17h17_76 (ChainAt.cons partP577k17h17_77 (chainP577k17h17_78)))))

private theorem partP577k17h17_191 : entry false policyP577k17h17 17 17 92469 88269 4 1044715 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_192 : entry false policyP577k17h17 17 17 88269 85353 4 1003457 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_193 : entry false policyP577k17h17 17 17 85353 82966 4 973501 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_194 : entry false policyP577k17h17 17 17 82966 81261 4 948077 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_195 : entry false policyP577k17h17 17 17 81261 79999 4 929367 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_196 : entry false policyP577k17h17 17 17 79999 79067 4 915199 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_197 : entry false policyP577k17h17 17 17 79067 78404 4 904549 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_198 : entry false policyP577k17h17 17 17 78404 77865 4 896873 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_199 : entry false policyP577k17h17 17 17 77865 77484 4 890569 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_200 : entry false policyP577k17h17 17 17 77484 77213 4 886079 103098 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_202 : entry false policyP577k17h17 17 17 77213 75266 4 882865 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_203 : entry false policyP577k17h17 17 17 75266 73982 4 859315 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_204 : entry false policyP577k17h17 17 17 73982 73172 4 843305 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_205 : entry false policyP577k17h17 17 17 73172 72632 5 832993 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_206 : entry false policyP577k17h17 17 17 72632 72172 5 826023 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_207 : entry false policyP577k17h17 17 17 72172 71750 5 820023 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_208 : entry false policyP577k17h17 17 17 71750 71096 5 814467 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_209 : entry false policyP577k17h17 17 17 71096 70492 5 805753 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_210 : entry false policyP577k17h17 17 17 70492 69918 5 797589 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_211 : entry false policyP577k17h17 17 17 69918 69362 5 789725 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_212 : entry false policyP577k17h17 17 17 69362 68878 5 782005 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_213 : entry false policyP577k17h17 17 17 68878 68425 5 775199 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_214 : entry false policyP577k17h17 17 17 68425 67934 5 768755 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_215 : entry false policyP577k17h17 17 17 67934 67531 5 761683 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_216 : entry false policyP577k17h17 17 17 67531 67118 5 755811 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_217 : entry false policyP577k17h17 17 17 67118 66625 5 749727 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_218 : entry false policyP577k17h17 17 17 66625 66178 5 742373 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_219 : entry false policyP577k17h17 17 17 66178 65722 5 735617 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_220 : entry false policyP577k17h17 17 17 65722 65287 5 728635 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_221 : entry false policyP577k17h17 17 17 65287 64859 5 721885 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_222 : entry false policyP577k17h17 17 17 64859 64328 5 715155 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_223 : entry false policyP577k17h17 17 17 64328 63703 5 706679 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_224 : entry false policyP577k17h17 17 17 63703 62999 5 696515 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_225 : entry false policyP577k17h17 17 17 62999 62222 5 684805 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_226 : entry false policyP577k17h17 17 17 62222 61223 5 671535 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_227 : entry false policyP577k17h17 17 17 61223 60017 5 653893 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_228 : entry false policyP577k17h17 17 17 60017 58516 5 631615 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_229 : entry false policyP577k17h17 17 17 58516 56559 5 602123 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_230 : entry false policyP577k17h17 17 17 56559 52515 4 559960 103098 135873 = true := by
  decide +kernel

private theorem partP577k17h17_231 : entry false policyP577k17h17 17 17 52515 42712 4 468958919440 103098 135873 = true := by
  decide +kernel

private theorem chainP577k17h17_232 : ChainAt false policyP577k17h17 17 17 42712 103098 135873 :=
  ChainAt.close (by decide +kernel : min 135873 (Maple.exteriorCost 42712) < 103098)

private theorem chainP577k17h17_231 : ChainAt false policyP577k17h17 17 17 52515 103098 135873 :=
  ChainAt.cons partP577k17h17_231 (chainP577k17h17_232)

private theorem chainP577k17h17_217 : ChainAt false policyP577k17h17 17 17 67118 103098 135873 :=
  ChainAt.cons partP577k17h17_217 (ChainAt.cons partP577k17h17_218 (ChainAt.cons partP577k17h17_219 (ChainAt.cons partP577k17h17_220 (ChainAt.cons partP577k17h17_221 (ChainAt.cons partP577k17h17_222 (ChainAt.cons partP577k17h17_223 (ChainAt.cons partP577k17h17_224 (ChainAt.cons partP577k17h17_225 (ChainAt.cons partP577k17h17_226 (ChainAt.cons partP577k17h17_227 (ChainAt.cons partP577k17h17_228 (ChainAt.cons partP577k17h17_229 (ChainAt.cons partP577k17h17_230 (chainP577k17h17_231))))))))))))))

private theorem chainP577k17h17_203 : ChainAt false policyP577k17h17 17 17 75266 103098 135873 :=
  ChainAt.cons partP577k17h17_203 (ChainAt.cons partP577k17h17_204 (ChainAt.cons partP577k17h17_205 (ChainAt.cons partP577k17h17_206 (ChainAt.cons partP577k17h17_207 (ChainAt.cons partP577k17h17_208 (ChainAt.cons partP577k17h17_209 (ChainAt.cons partP577k17h17_210 (ChainAt.cons partP577k17h17_211 (ChainAt.cons partP577k17h17_212 (ChainAt.cons partP577k17h17_213 (ChainAt.cons partP577k17h17_214 (ChainAt.cons partP577k17h17_215 (ChainAt.cons partP577k17h17_216 (chainP577k17h17_217))))))))))))))

private theorem partP577k17h17_233 : entry false policyP577k17h17 17 17 77213 72325 5 746713 135873 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_234 : entry false policyP577k17h17 17 17 72325 65788 5 654813 135873 1000000 = true := by
  decide +kernel

private theorem partP577k17h17_235 : entry false policyP577k17h17 17 17 65788 54307 5 473929 135873 1000000 = true := by
  decide +kernel

private theorem chainP577k17h17_236 : ChainAt false policyP577k17h17 17 17 54307 135873 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 54307) < 135873)

private theorem chainP577k17h17_234 : ChainAt false policyP577k17h17 17 17 72325 135873 1000000 :=
  ChainAt.cons partP577k17h17_234 (ChainAt.cons partP577k17h17_235 (chainP577k17h17_236))

private theorem chainP577k17h17_201 : ChainAt false policyP577k17h17 17 17 77213 103098 1000000 :=
  ChainAt.split (mid:=135873) (ChainAt.cons partP577k17h17_202 (chainP577k17h17_203)) (ChainAt.cons partP577k17h17_233 (chainP577k17h17_234))

private theorem chainP577k17h17_14 : ChainAt false policyP577k17h17 17 17 92469 0 1000000 :=
  ChainAt.split (mid:=103098) (ChainAt.cons partP577k17h17_15 (ChainAt.cons partP577k17h17_16 (ChainAt.cons partP577k17h17_17 (ChainAt.cons partP577k17h17_18 (ChainAt.cons partP577k17h17_19 (chainP577k17h17_20)))))) (ChainAt.cons partP577k17h17_191 (ChainAt.cons partP577k17h17_192 (ChainAt.cons partP577k17h17_193 (ChainAt.cons partP577k17h17_194 (ChainAt.cons partP577k17h17_195 (ChainAt.cons partP577k17h17_196 (ChainAt.cons partP577k17h17_197 (ChainAt.cons partP577k17h17_198 (ChainAt.cons partP577k17h17_199 (ChainAt.cons partP577k17h17_200 (chainP577k17h17_201)))))))))))

private theorem chainP577k17h17_13 : ChainAt false policyP577k17h17 17 17 92798 0 1000000 :=
  ChainAt.cons partP577k17h17_13 (chainP577k17h17_14)

private theorem coverP577k17h17 : Covers false policyP577k17h17 17 17 :=
  ChainAt.cons partP577k17h17_0 (ChainAt.cons partP577k17h17_1 (ChainAt.cons partP577k17h17_2 (ChainAt.cons partP577k17h17_3 (ChainAt.cons partP577k17h17_4 (ChainAt.cons partP577k17h17_5 (ChainAt.cons partP577k17h17_6 (ChainAt.cons partP577k17h17_7 (ChainAt.cons partP577k17h17_8 (ChainAt.cons partP577k17h17_9 (ChainAt.cons partP577k17h17_10 (ChainAt.cons partP577k17h17_11 (ChainAt.cons partP577k17h17_12 (chainP577k17h17_13)))))))))))))

theorem rangeP577k17h17 : Section false 577 578 17 17 :=
  section_of (p:=10070) (u:=98654) (P:=34458) coverP577k17h17 tollP577k17h17 gainP577k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
