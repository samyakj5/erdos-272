module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 583 to 589, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP583k16h16 : Mid.Policy := ⟨583, 589, 8, 5, 9582, 97905, false⟩

private theorem gainP583k16h16 : WorstPoint.Gram.checkGain false 16 33249 583 7 = true := by
  decide +kernel

private theorem tollP583k16h16 : WorstPoint.crestToll policyP583k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP583k16h16_0 : entry false policyP583k16h16 16 16 254000 159676 3 999 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_1 : entry false policyP583k16h16 16 16 159676 132246 3 1601891 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_2 : entry false policyP583k16h16 16 16 132246 118706 4 1458137 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_3 : entry false policyP583k16h16 16 16 118706 104370 4 1381661 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_4 : entry false policyP583k16h16 16 16 104370 93361 4 1295765 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_5 : entry false policyP583k16h16 16 16 93361 85591 4 1225713 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_6 : entry false policyP583k16h16 16 16 85591 80058 4 1173749 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_7 : entry false policyP583k16h16 16 16 80058 76008 4 1135293 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_8 : entry false policyP583k16h16 16 16 76008 73152 4 1106293 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_9 : entry false policyP583k16h16 16 16 73152 70977 4 1085377 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_10 : entry false policyP583k16h16 16 16 70977 69484 4 1069173 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_11 : entry false policyP583k16h16 16 16 69484 68394 4 1057905 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_12 : entry false policyP583k16h16 16 16 68394 67642 4 1049601 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_13 : entry false policyP583k16h16 16 16 67642 67107 4 1043835 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_14 : entry false policyP583k16h16 16 16 67107 66734 4 1039713 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_15 : entry false policyP583k16h16 16 16 66734 66473 4 1036829 0 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_17 : entry false policyP583k16h16 16 16 66473 62098 4 1034807 0 71600 = true := by
  decide +kernel

private theorem partP583k16h16_18 : entry false policyP583k16h16 16 16 62098 59638 4 1000291 0 71600 = true := by
  decide +kernel

private theorem partP583k16h16_19 : entry false policyP583k16h16 16 16 59638 58192 4 980347 0 71600 = true := by
  decide +kernel

private theorem partP583k16h16_20 : entry false policyP583k16h16 16 16 58192 57419 4 968433 0 71600 = true := by
  decide +kernel

private theorem partP583k16h16_21 : entry false policyP583k16h16 16 16 57419 56987 4 962003 0 71600 = true := by
  decide +kernel

private theorem partP583k16h16_22 : entry false policyP583k16h16 16 16 56987 56673 4 958391 0 71600 = true := by
  decide +kernel

private theorem partP583k16h16_24 : entry false policyP583k16h16 16 16 56673 54345 4 955755 0 35800 = true := by
  decide +kernel

private theorem partP583k16h16_25 : entry false policyP583k16h16 16 16 54345 52965 4 935993 0 35800 = true := by
  decide +kernel

private theorem partP583k16h16_26 : entry false policyP583k16h16 16 16 52965 52167 4 924077 0 35800 = true := by
  decide +kernel

private theorem partP583k16h16_27 : entry false policyP583k16h16 16 16 52167 51673 4 917115 0 35800 = true := by
  decide +kernel

private theorem partP583k16h16_28 : entry false policyP583k16h16 16 16 51673 51429 4 912779 0 35800 = true := by
  decide +kernel

private theorem partP583k16h16_30 : entry false policyP583k16h16 16 16 51429 50037 4 910631 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_31 : entry false policyP583k16h16 16 16 50037 49153 4 898271 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_32 : entry false policyP583k16h16 16 16 49153 48164 4 884121774450 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_33 : entry false policyP583k16h16 16 16 48164 46503 4 888565769926 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_34 : entry false policyP583k16h16 16 16 46503 43653 4 896055762148 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_35 : entry false policyP583k16h16 16 16 43653 38747 4 908979748222 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_36 : entry false policyP583k16h16 16 16 38747 30257 4 931451722332 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_37 : entry false policyP583k16h16 16 16 30257 15182 4 971045670336 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_38 : entry false policyP583k16h16 16 16 15182 0 2 496372 0 17900 = true := by
  decide +kernel

private theorem partP583k16h16_39 : entry false policyP583k16h16 16 16 51429 50148 4 864507 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_40 : entry false policyP583k16h16 16 16 50148 49318 4 851993 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_41 : entry false policyP583k16h16 16 16 49318 48812 4 843781 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_42 : entry false policyP583k16h16 16 16 48812 48211 4 815923654654 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_43 : entry false policyP583k16h16 16 16 48211 47207 4 818591651284 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_44 : entry false policyP583k16h16 16 16 47207 45488 4 823059645564 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_45 : entry false policyP583k16h16 16 16 45488 42567 4 830733635478 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_46 : entry false policyP583k16h16 16 16 42567 37541 4 843849617430 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_47 : entry false policyP583k16h16 16 16 37541 28779 4 866645583256 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_48 : entry false policyP583k16h16 16 16 28779 13040 4 907115510824 17900 35800 = true := by
  decide +kernel

private theorem partP583k16h16_49 : entry false policyP583k16h16 16 16 13040 0 2 297616 17900 35800 = true := by
  decide +kernel

private theorem chainP583k16h16_29 : ChainAt false policyP583k16h16 16 16 51429 0 35800 :=
  ChainAt.split (mid:=17900) (ChainAt.cons partP583k16h16_30 (ChainAt.cons partP583k16h16_31 (ChainAt.cons partP583k16h16_32 (ChainAt.cons partP583k16h16_33 (ChainAt.cons partP583k16h16_34 (ChainAt.cons partP583k16h16_35 (ChainAt.cons partP583k16h16_36 (ChainAt.cons partP583k16h16_37 (ChainAt.endAt partP583k16h16_38))))))))) (ChainAt.cons partP583k16h16_39 (ChainAt.cons partP583k16h16_40 (ChainAt.cons partP583k16h16_41 (ChainAt.cons partP583k16h16_42 (ChainAt.cons partP583k16h16_43 (ChainAt.cons partP583k16h16_44 (ChainAt.cons partP583k16h16_45 (ChainAt.cons partP583k16h16_46 (ChainAt.cons partP583k16h16_47 (ChainAt.cons partP583k16h16_48 (ChainAt.endAt partP583k16h16_49)))))))))))

private theorem chainP583k16h16_27 : ChainAt false policyP583k16h16 16 16 52167 0 35800 :=
  ChainAt.cons partP583k16h16_27 (ChainAt.cons partP583k16h16_28 (chainP583k16h16_29))

private theorem partP583k16h16_50 : entry false policyP583k16h16 16 16 56673 54429 4 865995 35800 71600 = true := by
  decide +kernel

private theorem partP583k16h16_51 : entry false policyP583k16h16 16 16 54429 52989 4 842961 35800 71600 = true := by
  decide +kernel

private theorem partP583k16h16_52 : entry false policyP583k16h16 16 16 52989 52126 4 827807 35800 71600 = true := by
  decide +kernel

private theorem partP583k16h16_53 : entry false policyP583k16h16 16 16 52126 51562 4 818579 35800 71600 = true := by
  decide +kernel

private theorem partP583k16h16_54 : entry false policyP583k16h16 16 16 51562 51217 4 812485 35800 71600 = true := by
  decide +kernel

private theorem partP583k16h16_56 : entry false policyP583k16h16 16 16 51217 49795 4 808733 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_57 : entry false policyP583k16h16 16 16 49795 48842 4 793059 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_58 : entry false policyP583k16h16 16 16 48842 48257 4 782359 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_59 : entry false policyP583k16h16 16 16 48257 47766 4 749281524990 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_60 : entry false policyP583k16h16 16 16 47766 46942 4 751437521516 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_61 : entry false policyP583k16h16 16 16 46942 45504 4 755063515592 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_62 : entry false policyP583k16h16 16 16 45504 43032 4 761409504942 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_63 : entry false policyP583k16h16 16 16 43032 38707 4 772369485632 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_64 : entry false policyP583k16h16 16 16 38707 31085 4 791707448228 35800 53700 = true := by
  decide +kernel

private theorem partP583k16h16_65 : entry false policyP583k16h16 16 16 31085 16556 4 539962 35800 53700 = true := by
  decide +kernel

private theorem chainP583k16h16_66 : ChainAt false policyP583k16h16 16 16 16556 35800 53700 :=
  ChainAt.close (by decide +kernel : min 53700 (Maple.exteriorCost 16556) < 35800)

private theorem partP583k16h16_67 : entry false policyP583k16h16 16 16 51217 49238 4 744479 53700 71600 = true := by
  decide +kernel

private theorem partP583k16h16_68 : entry false policyP583k16h16 16 16 49238 47841 4 718977 53700 71600 = true := by
  decide +kernel

private theorem partP583k16h16_69 : entry false policyP583k16h16 16 16 47841 46921 4 700311 53700 71600 = true := by
  decide +kernel

private theorem partP583k16h16_70 : entry false policyP583k16h16 16 16 46921 45648 4 686619374306 53700 71600 = true := by
  decide +kernel

private theorem partP583k16h16_71 : entry false policyP583k16h16 16 16 45648 43402 4 692171361922 53700 71600 = true := by
  decide +kernel

private theorem partP583k16h16_72 : entry false policyP583k16h16 16 16 43402 39327 4 702009338624 53700 71600 = true := by
  decide +kernel

private theorem partP583k16h16_73 : entry false policyP583k16h16 16 16 39327 31941 4 719995290434 53700 71600 = true := by
  decide +kernel

private theorem partP583k16h16_74 : entry false policyP583k16h16 16 16 31941 15090 4 415854 53700 71600 = true := by
  decide +kernel

private theorem chainP583k16h16_75 : ChainAt false policyP583k16h16 16 16 15090 53700 71600 :=
  ChainAt.close (by decide +kernel : min 71600 (Maple.exteriorCost 15090) < 53700)

private theorem chainP583k16h16_55 : ChainAt false policyP583k16h16 16 16 51217 35800 71600 :=
  ChainAt.split (mid:=53700) (ChainAt.cons partP583k16h16_56 (ChainAt.cons partP583k16h16_57 (ChainAt.cons partP583k16h16_58 (ChainAt.cons partP583k16h16_59 (ChainAt.cons partP583k16h16_60 (ChainAt.cons partP583k16h16_61 (ChainAt.cons partP583k16h16_62 (ChainAt.cons partP583k16h16_63 (ChainAt.cons partP583k16h16_64 (ChainAt.cons partP583k16h16_65 (chainP583k16h16_66))))))))))) (ChainAt.cons partP583k16h16_67 (ChainAt.cons partP583k16h16_68 (ChainAt.cons partP583k16h16_69 (ChainAt.cons partP583k16h16_70 (ChainAt.cons partP583k16h16_71 (ChainAt.cons partP583k16h16_72 (ChainAt.cons partP583k16h16_73 (ChainAt.cons partP583k16h16_74 (chainP583k16h16_75)))))))))

private theorem chainP583k16h16_53 : ChainAt false policyP583k16h16 16 16 52126 35800 71600 :=
  ChainAt.cons partP583k16h16_53 (ChainAt.cons partP583k16h16_54 (chainP583k16h16_55))

private theorem chainP583k16h16_23 : ChainAt false policyP583k16h16 16 16 56673 0 71600 :=
  ChainAt.split (mid:=35800) (ChainAt.cons partP583k16h16_24 (ChainAt.cons partP583k16h16_25 (ChainAt.cons partP583k16h16_26 (chainP583k16h16_27)))) (ChainAt.cons partP583k16h16_50 (ChainAt.cons partP583k16h16_51 (ChainAt.cons partP583k16h16_52 (chainP583k16h16_53))))

private theorem partP583k16h16_76 : entry false policyP583k16h16 16 16 66473 62111 4 861747 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_77 : entry false policyP583k16h16 16 16 62111 58620 4 811153 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_78 : entry false policyP583k16h16 16 16 58620 55742 4 767701 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_79 : entry false policyP583k16h16 16 16 55742 53238 4 729445 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_80 : entry false policyP583k16h16 16 16 53238 51111 4 693991 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_81 : entry false policyP583k16h16 16 16 51111 49238 4 661961 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_82 : entry false policyP583k16h16 16 16 49238 47210 5 632011 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_83 : entry false policyP583k16h16 16 16 47210 44473 5 597341 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_84 : entry false policyP583k16h16 16 16 44473 40452 5 545803 71600 1000000 = true := by
  decide +kernel

private theorem partP583k16h16_85 : entry false policyP583k16h16 16 16 40452 31204 4 646779101610 71600 1000000 = true := by
  decide +kernel

private theorem chainP583k16h16_86 : ChainAt false policyP583k16h16 16 16 31204 71600 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 31204) < 71600)

private theorem chainP583k16h16_16 : ChainAt false policyP583k16h16 16 16 66473 0 1000000 :=
  ChainAt.split (mid:=71600) (ChainAt.cons partP583k16h16_17 (ChainAt.cons partP583k16h16_18 (ChainAt.cons partP583k16h16_19 (ChainAt.cons partP583k16h16_20 (ChainAt.cons partP583k16h16_21 (ChainAt.cons partP583k16h16_22 (chainP583k16h16_23))))))) (ChainAt.cons partP583k16h16_76 (ChainAt.cons partP583k16h16_77 (ChainAt.cons partP583k16h16_78 (ChainAt.cons partP583k16h16_79 (ChainAt.cons partP583k16h16_80 (ChainAt.cons partP583k16h16_81 (ChainAt.cons partP583k16h16_82 (ChainAt.cons partP583k16h16_83 (ChainAt.cons partP583k16h16_84 (ChainAt.cons partP583k16h16_85 (chainP583k16h16_86)))))))))))

private theorem chainP583k16h16_13 : ChainAt false policyP583k16h16 16 16 67642 0 1000000 :=
  ChainAt.cons partP583k16h16_13 (ChainAt.cons partP583k16h16_14 (ChainAt.cons partP583k16h16_15 (chainP583k16h16_16)))

private theorem coverP583k16h16 : Covers false policyP583k16h16 16 16 :=
  ChainAt.cons partP583k16h16_0 (ChainAt.cons partP583k16h16_1 (ChainAt.cons partP583k16h16_2 (ChainAt.cons partP583k16h16_3 (ChainAt.cons partP583k16h16_4 (ChainAt.cons partP583k16h16_5 (ChainAt.cons partP583k16h16_6 (ChainAt.cons partP583k16h16_7 (ChainAt.cons partP583k16h16_8 (ChainAt.cons partP583k16h16_9 (ChainAt.cons partP583k16h16_10 (ChainAt.cons partP583k16h16_11 (ChainAt.cons partP583k16h16_12 (chainP583k16h16_13)))))))))))))

theorem rangeP583k16h16 : Section false 583 589 16 16 :=
  section_of (p:=9582) (u:=97905) (P:=33249) coverP583k16h16 tollP583k16h16 gainP583k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
