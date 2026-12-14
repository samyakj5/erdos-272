module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 604 to 631, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP604k19h19 : Mid.Policy := ⟨604, 631, 8, 5, 10774, 99424, false⟩

private theorem gainP604k19h19 : WorstPoint.Gram.checkGain false 19 39083 604 28 = true := by
  decide +kernel

private theorem tollP604k19h19 : WorstPoint.crestToll policyP604k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP604k19h19_0 : entry false policyP604k19h19 19 19 254000 175732 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_1 : entry false policyP604k19h19 19 19 175732 157066 4 1680329 0 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_2 : entry false policyP604k19h19 19 19 157066 148314 4 1588775 0 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_3 : entry false policyP604k19h19 19 19 148314 144201 4 1543975 0 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_4 : entry false policyP604k19h19 19 19 144201 142287 4 1522465 0 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_5 : entry false policyP604k19h19 19 19 142287 141439 5 1512349 0 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_6 : entry false policyP604k19h19 19 19 141439 140802 5 1507847 0 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_7 : entry false policyP604k19h19 19 19 140802 140451 5 1504455 0 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_9 : entry false policyP604k19h19 19 19 140451 130613 5 1502583 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_10 : entry false policyP604k19h19 19 19 130613 126357 5 1449129 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_11 : entry false policyP604k19h19 19 19 126357 124657 5 1425381 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_12 : entry false policyP604k19h19 19 19 124657 120345 5 1415783 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_13 : entry false policyP604k19h19 19 19 120345 116797 5 1391143 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_14 : entry false policyP604k19h19 19 19 116797 114100 5 1370535 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_15 : entry false policyP604k19h19 19 19 114100 112227 5 1354659 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_16 : entry false policyP604k19h19 19 19 112227 111204 5 1343523 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_17 : entry false policyP604k19h19 19 19 111204 110379 5 1337403 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_18 : entry false policyP604k19h19 19 19 110379 109825 5 1332445 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_19 : entry false policyP604k19h19 19 19 109825 109522 5 1329107 0 169018 = true := by
  decide +kernel

private theorem partP604k19h19_21 : entry false policyP604k19h19 19 19 109522 104762 5 1327277 0 84509 = true := by
  decide +kernel

private theorem partP604k19h19_22 : entry false policyP604k19h19 19 19 104762 102148 5 1298191 0 84509 = true := by
  decide +kernel

private theorem partP604k19h19_23 : entry false policyP604k19h19 19 19 102148 100706 5 1281937 0 84509 = true := by
  decide +kernel

private theorem partP604k19h19_24 : entry false policyP604k19h19 19 19 100706 99762 5 1272881 0 84509 = true := by
  decide +kernel

private theorem partP604k19h19_25 : entry false policyP604k19h19 19 19 99762 99148 5 1266917 0 84509 = true := by
  decide +kernel

private theorem partP604k19h19_26 : entry false policyP604k19h19 19 19 99148 98857 5 1263023 0 84509 = true := by
  decide +kernel

private theorem partP604k19h19_28 : entry false policyP604k19h19 19 19 98857 94635 5 612061873232 0 42254 = true := by
  decide +kernel

private theorem partP604k19h19_29 : entry false policyP604k19h19 19 19 94635 89141 4 671305905328 0 42254 = true := by
  decide +kernel

private theorem partP604k19h19_30 : entry false policyP604k19h19 19 19 89141 82013 4 693455891224 0 42254 = true := by
  decide +kernel

private theorem partP604k19h19_31 : entry false policyP604k19h19 19 19 82013 72974 4 722569871596 0 42254 = true := by
  decide +kernel

private theorem partP604k19h19_32 : entry false policyP604k19h19 19 19 72974 61422 4 760127844186 0 42254 = true := by
  decide +kernel

private theorem partP604k19h19_33 : entry false policyP604k19h19 19 19 61422 46614 4 809233804082 0 42254 = true := by
  decide +kernel

private theorem partP604k19h19_34 : entry false policyP604k19h19 19 19 46614 27573 4 874145741266 0 42254 = true := by
  decide +kernel

private theorem partP604k19h19_35 : entry false policyP604k19h19 19 19 27573 0 4 667716 0 42254 = true := by
  decide +kernel

private theorem partP604k19h19_36 : entry false policyP604k19h19 19 19 98857 96932 5 1206421 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_37 : entry false policyP604k19h19 19 19 96932 95792 5 1192565 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_38 : entry false policyP604k19h19 19 19 95792 94919 5 466841651116 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_39 : entry false policyP604k19h19 19 19 94919 93808 5 470191648078 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_40 : entry false policyP604k19h19 19 19 93808 92463 5 474459644160 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_41 : entry false policyP604k19h19 19 19 92463 90815 5 479641639348 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_42 : entry false policyP604k19h19 19 19 90815 88720 5 486005633338 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_43 : entry false policyP604k19h19 19 19 88720 86125 5 494127625520 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_44 : entry false policyP604k19h19 19 19 86125 83000 5 504229615530 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_45 : entry false policyP604k19h19 19 19 83000 79056 5 516463603034 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_46 : entry false policyP604k19h19 19 19 79056 74210 5 532007586464 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_47 : entry false policyP604k19h19 19 19 74210 68094 5 551273564748 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_48 : entry false policyP604k19h19 19 19 68094 60547 5 575853534856 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_49 : entry false policyP604k19h19 19 19 60547 51125 5 606615493296 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_50 : entry false policyP604k19h19 19 19 51125 37863 5 785952 42254 84509 = true := by
  decide +kernel

private theorem partP604k19h19_51 : entry false policyP604k19h19 19 19 37863 16496 5 612344 42254 84509 = true := by
  decide +kernel

private theorem chainP604k19h19_52 : ChainAt false policyP604k19h19 19 19 16496 42254 84509 :=
  ChainAt.close (by decide +kernel : min 84509 (Maple.exteriorCost 16496) < 42254)

private theorem chainP604k19h19_49 : ChainAt false policyP604k19h19 19 19 60547 42254 84509 :=
  ChainAt.cons partP604k19h19_49 (ChainAt.cons partP604k19h19_50 (ChainAt.cons partP604k19h19_51 (chainP604k19h19_52)))

private theorem chainP604k19h19_27 : ChainAt false policyP604k19h19 19 19 98857 0 84509 :=
  ChainAt.split (mid:=42254) (ChainAt.cons partP604k19h19_28 (ChainAt.cons partP604k19h19_29 (ChainAt.cons partP604k19h19_30 (ChainAt.cons partP604k19h19_31 (ChainAt.cons partP604k19h19_32 (ChainAt.cons partP604k19h19_33 (ChainAt.cons partP604k19h19_34 (ChainAt.endAt partP604k19h19_35)))))))) (ChainAt.cons partP604k19h19_36 (ChainAt.cons partP604k19h19_37 (ChainAt.cons partP604k19h19_38 (ChainAt.cons partP604k19h19_39 (ChainAt.cons partP604k19h19_40 (ChainAt.cons partP604k19h19_41 (ChainAt.cons partP604k19h19_42 (ChainAt.cons partP604k19h19_43 (ChainAt.cons partP604k19h19_44 (ChainAt.cons partP604k19h19_45 (ChainAt.cons partP604k19h19_46 (ChainAt.cons partP604k19h19_47 (ChainAt.cons partP604k19h19_48 (chainP604k19h19_49))))))))))))))

private theorem partP604k19h19_53 : entry false policyP604k19h19 19 19 109522 106484 5 1223647 84509 169018 = true := by
  decide +kernel

private theorem partP604k19h19_54 : entry false policyP604k19h19 19 19 106484 104571 5 1200265 84509 169018 = true := by
  decide +kernel

private theorem partP604k19h19_55 : entry false policyP604k19h19 19 19 104571 103471 5 1185265 84509 169018 = true := by
  decide +kernel

private theorem partP604k19h19_56 : entry false policyP604k19h19 19 19 103471 102826 5 1176537 84509 169018 = true := by
  decide +kernel

private theorem partP604k19h19_57 : entry false policyP604k19h19 19 19 102826 102476 5 1171385 84509 169018 = true := by
  decide +kernel

private theorem partP604k19h19_59 : entry false policyP604k19h19 19 19 102476 99759 5 1168577 84509 126763 = true := by
  decide +kernel

private theorem partP604k19h19_60 : entry false policyP604k19h19 19 19 99759 97981 5 1146511 84509 126763 = true := by
  decide +kernel

private theorem partP604k19h19_61 : entry false policyP604k19h19 19 19 97981 96911 5 1131795 84509 126763 = true := by
  decide +kernel

private theorem partP604k19h19_62 : entry false policyP604k19h19 19 19 96911 96240 5 1122831 84509 126763 = true := by
  decide +kernel

private theorem partP604k19h19_63 : entry false policyP604k19h19 19 19 96240 95888 5 1117165 84509 126763 = true := by
  decide +kernel

private theorem partP604k19h19_64 : entry false policyP604k19h19 19 19 95888 95632 5 1114179 84509 126763 = true := by
  decide +kernel

private theorem partP604k19h19_66 : entry false policyP604k19h19 19 19 95632 93911 5 1112001 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_67 : entry false policyP604k19h19 19 19 93911 92170 5 319521416750 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_68 : entry false policyP604k19h19 19 19 92170 89948 5 326095408136 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_69 : entry false policyP604k19h19 19 19 89948 87149 5 334515396798 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_70 : entry false policyP604k19h19 19 19 87149 83592 5 345171381920 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_71 : entry false policyP604k19h19 19 19 83592 79004 5 358791361962 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_72 : entry false policyP604k19h19 19 19 79004 73174 5 376491334232 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_73 : entry false policyP604k19h19 19 19 73174 65572 5 399203295112 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_74 : entry false policyP604k19h19 19 19 65572 55586 5 429205235490 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_75 : entry false policyP604k19h19 19 19 55586 41913 5 469307133638 84509 105636 = true := by
  decide +kernel

private theorem partP604k19h19_76 : entry false policyP604k19h19 19 19 41913 14634 5 525578850104 84509 105636 = true := by
  decide +kernel

private theorem chainP604k19h19_77 : ChainAt false policyP604k19h19 19 19 14634 84509 105636 :=
  ChainAt.close (by decide +kernel : min 105636 (Maple.exteriorCost 14634) < 84509)

private theorem chainP604k19h19_73 : ChainAt false policyP604k19h19 19 19 73174 84509 105636 :=
  ChainAt.cons partP604k19h19_73 (ChainAt.cons partP604k19h19_74 (ChainAt.cons partP604k19h19_75 (ChainAt.cons partP604k19h19_76 (chainP604k19h19_77))))

private theorem partP604k19h19_78 : entry false policyP604k19h19 19 19 95632 93823 5 1068985 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_79 : entry false policyP604k19h19 19 19 93823 92669 5 1051871 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_80 : entry false policyP604k19h19 19 19 92669 91919 5 1040769 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_81 : entry false policyP604k19h19 19 19 91919 91171 5 250707284178 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_82 : entry false policyP604k19h19 19 19 91171 90268 5 253511279640 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_83 : entry false policyP604k19h19 19 19 90268 89091 5 256903274078 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_84 : entry false policyP604k19h19 19 19 89091 87562 5 261333266686 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_85 : entry false policyP604k19h19 19 19 87562 85608 5 267101256828 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_86 : entry false policyP604k19h19 19 19 85608 83042 5 274495243780 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_87 : entry false policyP604k19h19 19 19 83042 79695 5 284243225812 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_88 : entry false policyP604k19h19 19 19 79695 75352 5 297029200772 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_89 : entry false policyP604k19h19 19 19 75352 69638 5 313737165056 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_90 : entry false policyP604k19h19 19 19 69638 61862 5 335925110846 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_91 : entry false policyP604k19h19 19 19 61862 50876 5 366513016428 105636 126763 = true := by
  decide +kernel

private theorem partP604k19h19_92 : entry false policyP604k19h19 19 19 50876 26688 5 410534741780 105636 126763 = true := by
  decide +kernel

private theorem chainP604k19h19_93 : ChainAt false policyP604k19h19 19 19 26688 105636 126763 :=
  ChainAt.close (by decide +kernel : min 126763 (Maple.exteriorCost 26688) < 105636)

private theorem chainP604k19h19_85 : ChainAt false policyP604k19h19 19 19 87562 105636 126763 :=
  ChainAt.cons partP604k19h19_85 (ChainAt.cons partP604k19h19_86 (ChainAt.cons partP604k19h19_87 (ChainAt.cons partP604k19h19_88 (ChainAt.cons partP604k19h19_89 (ChainAt.cons partP604k19h19_90 (ChainAt.cons partP604k19h19_91 (ChainAt.cons partP604k19h19_92 (chainP604k19h19_93))))))))

private theorem chainP604k19h19_65 : ChainAt false policyP604k19h19 19 19 95632 84509 126763 :=
  ChainAt.split (mid:=105636) (ChainAt.cons partP604k19h19_66 (ChainAt.cons partP604k19h19_67 (ChainAt.cons partP604k19h19_68 (ChainAt.cons partP604k19h19_69 (ChainAt.cons partP604k19h19_70 (ChainAt.cons partP604k19h19_71 (ChainAt.cons partP604k19h19_72 (chainP604k19h19_73)))))))) (ChainAt.cons partP604k19h19_78 (ChainAt.cons partP604k19h19_79 (ChainAt.cons partP604k19h19_80 (ChainAt.cons partP604k19h19_81 (ChainAt.cons partP604k19h19_82 (ChainAt.cons partP604k19h19_83 (ChainAt.cons partP604k19h19_84 (chainP604k19h19_85))))))))

private theorem chainP604k19h19_59 : ChainAt false policyP604k19h19 19 19 102476 84509 126763 :=
  ChainAt.cons partP604k19h19_59 (ChainAt.cons partP604k19h19_60 (ChainAt.cons partP604k19h19_61 (ChainAt.cons partP604k19h19_62 (ChainAt.cons partP604k19h19_63 (ChainAt.cons partP604k19h19_64 (chainP604k19h19_65))))))

private theorem partP604k19h19_94 : entry false policyP604k19h19 19 19 102476 99731 5 1087573 126763 169018 = true := by
  decide +kernel

private theorem partP604k19h19_95 : entry false policyP604k19h19 19 19 99731 97673 5 1060697 126763 169018 = true := by
  decide +kernel

private theorem partP604k19h19_96 : entry false policyP604k19h19 19 19 97673 96324 5 1039943 126763 169018 = true := by
  decide +kernel

private theorem partP604k19h19_97 : entry false policyP604k19h19 19 19 96324 95431 5 1026035 126763 169018 = true := by
  decide +kernel

private theorem partP604k19h19_98 : entry false policyP604k19h19 19 19 95431 94800 5 1016687 126763 169018 = true := by
  decide +kernel

private theorem partP604k19h19_99 : entry false policyP604k19h19 19 19 94800 94384 5 1010013 126763 169018 = true := by
  decide +kernel

private theorem partP604k19h19_100 : entry false policyP604k19h19 19 19 94384 94108 5 1005581 126763 169018 = true := by
  decide +kernel

private theorem partP604k19h19_102 : entry false policyP604k19h19 19 19 94108 92419 5 1002625 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_103 : entry false policyP604k19h19 19 19 92419 91239 5 984277 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_104 : entry false policyP604k19h19 19 19 91239 90369 5 971177 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_105 : entry false policyP604k19h19 19 19 90369 89735 5 961365 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_106 : entry false policyP604k19h19 19 19 89735 89289 5 954125 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_107 : entry false policyP604k19h19 19 19 89289 88979 5 184805133792 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_108 : entry false policyP604k19h19 19 19 88979 88577 5 185963131356 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_109 : entry false policyP604k19h19 19 19 88577 88044 5 187465128170 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_110 : entry false policyP604k19h19 19 19 88044 87333 5 189457123896 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_111 : entry false policyP604k19h19 19 19 87333 86413 5 192117118106 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_112 : entry false policyP604k19h19 19 19 86413 85189 5 195565110460 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_113 : entry false policyP604k19h19 19 19 85189 83533 5 200161100000 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_114 : entry false policyP604k19h19 19 19 83533 81267 5 206393085280 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_115 : entry false policyP604k19h19 19 19 81267 78269 5 214953063972 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_116 : entry false policyP604k19h19 19 19 78269 74140 5 226331033344 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_117 : entry false policyP604k19h19 19 19 74140 68341 5 242102985360 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_118 : entry false policyP604k19h19 19 19 68341 59646 5 264454900474 126763 147890 = true := by
  decide +kernel

private theorem partP604k19h19_119 : entry false policyP604k19h19 19 19 59646 38101 5 298434622608 126763 147890 = true := by
  decide +kernel

private theorem chainP604k19h19_120 : ChainAt false policyP604k19h19 19 19 38101 126763 147890 :=
  ChainAt.close (by decide +kernel : min 147890 (Maple.exteriorCost 38101) < 126763)

private theorem chainP604k19h19_108 : ChainAt false policyP604k19h19 19 19 88979 126763 147890 :=
  ChainAt.cons partP604k19h19_108 (ChainAt.cons partP604k19h19_109 (ChainAt.cons partP604k19h19_110 (ChainAt.cons partP604k19h19_111 (ChainAt.cons partP604k19h19_112 (ChainAt.cons partP604k19h19_113 (ChainAt.cons partP604k19h19_114 (ChainAt.cons partP604k19h19_115 (ChainAt.cons partP604k19h19_116 (ChainAt.cons partP604k19h19_117 (ChainAt.cons partP604k19h19_118 (ChainAt.cons partP604k19h19_119 (chainP604k19h19_120))))))))))))

private theorem partP604k19h19_121 : entry false policyP604k19h19 19 19 94108 91494 5 939677 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_122 : entry false policyP604k19h19 19 19 91494 89383 5 906145 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_123 : entry false policyP604k19h19 19 19 89383 87707 5 877647 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_124 : entry false policyP604k19h19 19 19 87707 86368 5 853979 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_125 : entry false policyP604k19h19 19 19 86368 85284 5 834319 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_126 : entry false policyP604k19h19 19 19 85284 83924 5 124522942378 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_127 : entry false policyP604k19h19 19 19 83924 81888 5 129594926026 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_128 : entry false policyP604k19h19 19 19 81888 79012 5 137210899722 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_129 : entry false policyP604k19h19 19 19 79012 74672 5 148012857860 147890 169018 = true := by
  decide +kernel

private theorem partP604k19h19_130 : entry false policyP604k19h19 19 19 74672 66269 5 164420778540 147890 169018 = true := by
  decide +kernel

private theorem chainP604k19h19_131 : ChainAt false policyP604k19h19 19 19 66269 147890 169018 :=
  ChainAt.close (by decide +kernel : min 169018 (Maple.exteriorCost 66269) < 147890)

private theorem chainP604k19h19_127 : ChainAt false policyP604k19h19 19 19 83924 147890 169018 :=
  ChainAt.cons partP604k19h19_127 (ChainAt.cons partP604k19h19_128 (ChainAt.cons partP604k19h19_129 (ChainAt.cons partP604k19h19_130 (chainP604k19h19_131))))

private theorem chainP604k19h19_101 : ChainAt false policyP604k19h19 19 19 94108 126763 169018 :=
  ChainAt.split (mid:=147890) (ChainAt.cons partP604k19h19_102 (ChainAt.cons partP604k19h19_103 (ChainAt.cons partP604k19h19_104 (ChainAt.cons partP604k19h19_105 (ChainAt.cons partP604k19h19_106 (ChainAt.cons partP604k19h19_107 (chainP604k19h19_108))))))) (ChainAt.cons partP604k19h19_121 (ChainAt.cons partP604k19h19_122 (ChainAt.cons partP604k19h19_123 (ChainAt.cons partP604k19h19_124 (ChainAt.cons partP604k19h19_125 (ChainAt.cons partP604k19h19_126 (chainP604k19h19_127)))))))

private theorem chainP604k19h19_94 : ChainAt false policyP604k19h19 19 19 102476 126763 169018 :=
  ChainAt.cons partP604k19h19_94 (ChainAt.cons partP604k19h19_95 (ChainAt.cons partP604k19h19_96 (ChainAt.cons partP604k19h19_97 (ChainAt.cons partP604k19h19_98 (ChainAt.cons partP604k19h19_99 (ChainAt.cons partP604k19h19_100 (chainP604k19h19_101)))))))

private theorem chainP604k19h19_58 : ChainAt false policyP604k19h19 19 19 102476 84509 169018 :=
  ChainAt.split (mid:=126763) (chainP604k19h19_59) (chainP604k19h19_94)

private theorem chainP604k19h19_20 : ChainAt false policyP604k19h19 19 19 109522 0 169018 :=
  ChainAt.split (mid:=84509) (ChainAt.cons partP604k19h19_21 (ChainAt.cons partP604k19h19_22 (ChainAt.cons partP604k19h19_23 (ChainAt.cons partP604k19h19_24 (ChainAt.cons partP604k19h19_25 (ChainAt.cons partP604k19h19_26 (chainP604k19h19_27))))))) (ChainAt.cons partP604k19h19_53 (ChainAt.cons partP604k19h19_54 (ChainAt.cons partP604k19h19_55 (ChainAt.cons partP604k19h19_56 (ChainAt.cons partP604k19h19_57 (chainP604k19h19_58))))))

private theorem chainP604k19h19_13 : ChainAt false policyP604k19h19 19 19 120345 0 169018 :=
  ChainAt.cons partP604k19h19_13 (ChainAt.cons partP604k19h19_14 (ChainAt.cons partP604k19h19_15 (ChainAt.cons partP604k19h19_16 (ChainAt.cons partP604k19h19_17 (ChainAt.cons partP604k19h19_18 (ChainAt.cons partP604k19h19_19 (chainP604k19h19_20)))))))

private theorem partP604k19h19_132 : entry false policyP604k19h19 19 19 140451 130359 5 1346207 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_133 : entry false policyP604k19h19 19 19 130359 122750 5 1262345 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_134 : entry false policyP604k19h19 19 19 122750 116789 5 1193677 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_135 : entry false policyP604k19h19 19 19 116789 111959 5 1135745 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_136 : entry false policyP604k19h19 19 19 111959 107809 5 1085503 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_137 : entry false policyP604k19h19 19 19 107809 103997 5 1039451 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_138 : entry false policyP604k19h19 19 19 103997 100618 5 994293 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_139 : entry false policyP604k19h19 19 19 100618 97453 5 951477 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_140 : entry false policyP604k19h19 19 19 97453 94243 5 908445 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_141 : entry false policyP604k19h19 19 19 94243 91040 5 861175 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_142 : entry false policyP604k19h19 19 19 91040 87388 5 809271 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_143 : entry false policyP604k19h19 19 19 87388 83251 5 741963 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_144 : entry false policyP604k19h19 19 19 83251 77746 5 57384705754 169018 1000000 = true := by
  decide +kernel

private theorem partP604k19h19_145 : entry false policyP604k19h19 19 19 77746 63093 5 77884497280 169018 1000000 = true := by
  decide +kernel

private theorem chainP604k19h19_146 : ChainAt false policyP604k19h19 19 19 63093 169018 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 63093) < 169018)

private theorem chainP604k19h19_136 : ChainAt false policyP604k19h19 19 19 111959 169018 1000000 :=
  ChainAt.cons partP604k19h19_136 (ChainAt.cons partP604k19h19_137 (ChainAt.cons partP604k19h19_138 (ChainAt.cons partP604k19h19_139 (ChainAt.cons partP604k19h19_140 (ChainAt.cons partP604k19h19_141 (ChainAt.cons partP604k19h19_142 (ChainAt.cons partP604k19h19_143 (ChainAt.cons partP604k19h19_144 (ChainAt.cons partP604k19h19_145 (chainP604k19h19_146))))))))))

private theorem chainP604k19h19_8 : ChainAt false policyP604k19h19 19 19 140451 0 1000000 :=
  ChainAt.split (mid:=169018) (ChainAt.cons partP604k19h19_9 (ChainAt.cons partP604k19h19_10 (ChainAt.cons partP604k19h19_11 (ChainAt.cons partP604k19h19_12 (chainP604k19h19_13))))) (ChainAt.cons partP604k19h19_132 (ChainAt.cons partP604k19h19_133 (ChainAt.cons partP604k19h19_134 (ChainAt.cons partP604k19h19_135 (chainP604k19h19_136)))))

private theorem coverP604k19h19 : Covers false policyP604k19h19 19 19 :=
  ChainAt.cons partP604k19h19_0 (ChainAt.cons partP604k19h19_1 (ChainAt.cons partP604k19h19_2 (ChainAt.cons partP604k19h19_3 (ChainAt.cons partP604k19h19_4 (ChainAt.cons partP604k19h19_5 (ChainAt.cons partP604k19h19_6 (ChainAt.cons partP604k19h19_7 (chainP604k19h19_8))))))))

theorem rangeP604k19h19 : Section false 604 631 19 19 :=
  section_of (p:=10774) (u:=99424) (P:=39083) coverP604k19h19 tollP604k19h19 gainP604k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
