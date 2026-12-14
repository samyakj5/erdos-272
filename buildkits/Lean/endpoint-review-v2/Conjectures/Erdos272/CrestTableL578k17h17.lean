module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 578 to 578, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL578k17h17 : Mid.Policy := ⟨578, 578, 8, 5, 10035, 102851, false⟩

private theorem gainL578k17h17 : WorstPoint.Gram.checkGain true 16 40411 578 1 = true := by
  decide +kernel

private theorem tollL578k17h17 : WorstPoint.crestToll policyL578k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL578k17h17_0 : entry false policyL578k17h17 17 17 254000 159639 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_1 : entry false policyL578k17h17 17 17 159639 141179 4 1601705 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_2 : entry false policyL578k17h17 17 17 141179 131531 4 1506463 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_3 : entry false policyL578k17h17 17 17 131531 126293 4 1454201 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_4 : entry false policyL578k17h17 17 17 126293 123564 4 1425021 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_5 : entry false policyL578k17h17 17 17 123564 116825 4 1409579 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_6 : entry false policyL578k17h17 17 17 116825 111190 4 1370699 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_7 : entry false policyL578k17h17 17 17 111190 107019 4 1337319 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_8 : entry false policyL578k17h17 17 17 107019 104392 4 1312063 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_9 : entry false policyL578k17h17 17 17 104392 102573 4 1295903 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_10 : entry false policyL578k17h17 17 17 102573 101361 4 1284593 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_11 : entry false policyL578k17h17 17 17 101361 100548 4 1277001 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_12 : entry false policyL578k17h17 17 17 100548 100023 4 1271885 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_13 : entry false policyL578k17h17 17 17 100023 99670 4 1268569 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_14 : entry false policyL578k17h17 17 17 99670 99443 4 1266335 0 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_16 : entry false policyL578k17h17 17 17 99443 93361 4 1264895 0 111983 = true := by
  decide +kernel

private theorem partL578k17h17_17 : entry false policyL578k17h17 17 17 93361 90225 4 1225713 0 111983 = true := by
  decide +kernel

private theorem partL578k17h17_18 : entry false policyL578k17h17 17 17 90225 88635 4 1205011 0 111983 = true := by
  decide +kernel

private theorem partL578k17h17_19 : entry false policyL578k17h17 17 17 88635 87817 4 1194377 0 111983 = true := by
  decide +kernel

private theorem partL578k17h17_20 : entry false policyL578k17h17 17 17 87817 87460 4 1188869 0 111983 = true := by
  decide +kernel

private theorem partL578k17h17_21 : entry false policyL578k17h17 17 17 87460 86999 4 1186457 0 111983 = true := by
  decide +kernel

private theorem partL578k17h17_22 : entry false policyL578k17h17 17 17 86999 86763 4 1183335 0 111983 = true := by
  decide +kernel

private theorem partL578k17h17_24 : entry false policyL578k17h17 17 17 86763 83613 4 1181735 0 55991 = true := by
  decide +kernel

private theorem partL578k17h17_25 : entry false policyL578k17h17 17 17 83613 82032 4 1160149 0 55991 = true := by
  decide +kernel

private theorem partL578k17h17_26 : entry false policyL578k17h17 17 17 82032 81249 4 1149161 0 55991 = true := by
  decide +kernel

private theorem partL578k17h17_27 : entry false policyL578k17h17 17 17 81249 80870 4 1143681 0 55991 = true := by
  decide +kernel

private theorem partL578k17h17_29 : entry false policyL578k17h17 17 17 80870 78929 4 1141019 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_30 : entry false policyL578k17h17 17 17 78929 77914 4 1127285 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_31 : entry false policyL578k17h17 17 17 77914 76997 4 751821871854 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_32 : entry false policyL578k17h17 17 17 76997 75614 4 755655869098 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_33 : entry false policyL578k17h17 17 17 75614 73558 4 761455864884 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_34 : entry false policyL578k17h17 17 17 73558 70503 4 770107858480 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_35 : entry false policyL578k17h17 17 17 70503 66042 4 783037848644 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_36 : entry false policyL578k17h17 17 17 66042 59489 4 802081833536 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_37 : entry false policyL578k17h17 17 17 59489 49766 4 830411809536 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_38 : entry false policyL578k17h17 17 17 49766 35229 4 873271769112 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_39 : entry false policyL578k17h17 17 17 35229 13049 4 939335693620 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_40 : entry false policyL578k17h17 17 17 13049 0 2 460440 0 27995 = true := by
  decide +kernel

private theorem partL578k17h17_41 : entry false policyL578k17h17 17 17 80870 79571 4 1095405 27995 55991 = true := by
  decide +kernel

private theorem partL578k17h17_42 : entry false policyL578k17h17 17 17 79571 78882 4 1085325 27995 55991 = true := by
  decide +kernel

private theorem partL578k17h17_43 : entry false policyL578k17h17 17 17 78882 78510 4 1079937 27995 55991 = true := by
  decide +kernel

private theorem partL578k17h17_45 : entry false policyL578k17h17 17 17 78510 76699 4 642949719964 27995 41993 = true := by
  decide +kernel

private theorem partL578k17h17_46 : entry false policyL578k17h17 17 17 76699 74061 4 650397713072 27995 41993 = true := by
  decide +kernel

private theorem partL578k17h17_47 : entry false policyL578k17h17 17 17 74061 70120 4 661297702708 27995 41993 = true := by
  decide +kernel

private theorem partL578k17h17_48 : entry false policyL578k17h17 17 17 70120 64289 4 677697686458 27995 41993 = true := by
  decide +kernel

private theorem partL578k17h17_49 : entry false policyL578k17h17 17 17 64289 55596 4 702221660498 27995 41993 = true := by
  decide +kernel

private theorem partL578k17h17_50 : entry false policyL578k17h17 17 17 55596 42517 4 739387616634 27995 41993 = true := by
  decide +kernel

private theorem partL578k17h17_51 : entry false policyL578k17h17 17 17 42517 22349 4 796753534078 27995 41993 = true := by
  decide +kernel

private theorem partL578k17h17_52 : entry false policyL578k17h17 17 17 22349 0 3 429310 27995 41993 = true := by
  decide +kernel

private theorem partL578k17h17_53 : entry false policyL578k17h17 17 17 78510 77554 4 1050447 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_54 : entry false policyL578k17h17 17 17 77554 76398 4 594179636648 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_55 : entry false policyL578k17h17 17 17 76398 74730 4 598901631636 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_56 : entry false policyL578k17h17 17 17 74730 72252 4 605735624246 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_57 : entry false policyL578k17h17 17 17 72252 68580 4 615935612904 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_58 : entry false policyL578k17h17 17 17 68580 63107 4 631145595220 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_59 : entry false policyL578k17h17 17 17 63107 54945 4 654045566660 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_60 : entry false policyL578k17h17 17 17 54945 42666 4 688715517986 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_61 : entry false policyL578k17h17 17 17 42666 23690 4 742123424402 41993 55991 = true := by
  decide +kernel

private theorem partL578k17h17_62 : entry false policyL578k17h17 17 17 23690 0 3 311438 41993 55991 = true := by
  decide +kernel

private theorem chainL578k17h17_61 : ChainAt false policyL578k17h17 17 17 42666 41993 55991 :=
  ChainAt.cons partL578k17h17_61 (ChainAt.endAt partL578k17h17_62)

private theorem chainL578k17h17_44 : ChainAt false policyL578k17h17 17 17 78510 27995 55991 :=
  ChainAt.split (mid:=41993) (ChainAt.cons partL578k17h17_45 (ChainAt.cons partL578k17h17_46 (ChainAt.cons partL578k17h17_47 (ChainAt.cons partL578k17h17_48 (ChainAt.cons partL578k17h17_49 (ChainAt.cons partL578k17h17_50 (ChainAt.cons partL578k17h17_51 (ChainAt.endAt partL578k17h17_52)))))))) (ChainAt.cons partL578k17h17_53 (ChainAt.cons partL578k17h17_54 (ChainAt.cons partL578k17h17_55 (ChainAt.cons partL578k17h17_56 (ChainAt.cons partL578k17h17_57 (ChainAt.cons partL578k17h17_58 (ChainAt.cons partL578k17h17_59 (ChainAt.cons partL578k17h17_60 (chainL578k17h17_61)))))))))

private theorem chainL578k17h17_28 : ChainAt false policyL578k17h17 17 17 80870 0 55991 :=
  ChainAt.split (mid:=27995) (ChainAt.cons partL578k17h17_29 (ChainAt.cons partL578k17h17_30 (ChainAt.cons partL578k17h17_31 (ChainAt.cons partL578k17h17_32 (ChainAt.cons partL578k17h17_33 (ChainAt.cons partL578k17h17_34 (ChainAt.cons partL578k17h17_35 (ChainAt.cons partL578k17h17_36 (ChainAt.cons partL578k17h17_37 (ChainAt.cons partL578k17h17_38 (ChainAt.cons partL578k17h17_39 (ChainAt.endAt partL578k17h17_40)))))))))))) (ChainAt.cons partL578k17h17_41 (ChainAt.cons partL578k17h17_42 (ChainAt.cons partL578k17h17_43 (chainL578k17h17_44))))

private theorem chainL578k17h17_27 : ChainAt false policyL578k17h17 17 17 81249 0 55991 :=
  ChainAt.cons partL578k17h17_27 (chainL578k17h17_28)

private theorem partL578k17h17_63 : entry false policyL578k17h17 17 17 86763 84665 4 1091619 55991 111983 = true := by
  decide +kernel

private theorem partL578k17h17_64 : entry false policyL578k17h17 17 17 84665 83545 4 1074271 55991 111983 = true := by
  decide +kernel

private theorem partL578k17h17_65 : entry false policyL578k17h17 17 17 83545 82968 4 1064879 55991 111983 = true := by
  decide +kernel

private theorem partL578k17h17_66 : entry false policyL578k17h17 17 17 82968 82661 4 1060005 55991 111983 = true := by
  decide +kernel

private theorem partL578k17h17_68 : entry false policyL578k17h17 17 17 82661 80893 4 1057401 55991 83987 = true := by
  decide +kernel

private theorem partL578k17h17_69 : entry false policyL578k17h17 17 17 80893 79987 4 1042263 55991 83987 = true := by
  decide +kernel

private theorem partL578k17h17_70 : entry false policyL578k17h17 17 17 79987 79471 4 1034409 55991 83987 = true := by
  decide +kernel

private theorem partL578k17h17_71 : entry false policyL578k17h17 17 17 79471 79201 4 1029905 55991 83987 = true := by
  decide +kernel

private theorem partL578k17h17_73 : entry false policyL578k17h17 17 17 79201 78053 4 1027541 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_74 : entry false policyL578k17h17 17 17 78053 77445 4 1017415 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_75 : entry false policyL578k17h17 17 17 77445 77077 4 1012005 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_76 : entry false policyL578k17h17 17 17 77077 76749 4 543751552464 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_77 : entry false policyL578k17h17 17 17 76749 76271 4 545081550852 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_78 : entry false policyL578k17h17 17 17 76271 75584 4 547021548486 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_79 : entry false policyL578k17h17 17 17 75584 74538 4 549813545052 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_80 : entry false policyL578k17h17 17 17 74538 73007 4 554071539746 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_81 : entry false policyL578k17h17 17 17 73007 70745 4 560319531804 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_82 : entry false policyL578k17h17 17 17 70745 67380 4 569587519664 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_83 : entry false policyL578k17h17 17 17 67380 62366 4 583457500630 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_84 : entry false policyL578k17h17 17 17 62366 54861 4 604311469782 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_85 : entry false policyL578k17h17 17 17 54861 43512 4 635957416572 55991 69989 = true := by
  decide +kernel

private theorem partL578k17h17_86 : entry false policyL578k17h17 17 17 43512 25896 4 684851311032 55991 69989 = true := by
  decide +kernel

private theorem chainL578k17h17_87 : ChainAt false policyL578k17h17 17 17 25896 55991 69989 :=
  ChainAt.close (by decide +kernel : min 69989 (Maple.exteriorCost 25896) < 55991)

private theorem chainL578k17h17_80 : ChainAt false policyL578k17h17 17 17 74538 55991 69989 :=
  ChainAt.cons partL578k17h17_80 (ChainAt.cons partL578k17h17_81 (ChainAt.cons partL578k17h17_82 (ChainAt.cons partL578k17h17_83 (ChainAt.cons partL578k17h17_84 (ChainAt.cons partL578k17h17_85 (ChainAt.cons partL578k17h17_86 (chainL578k17h17_87)))))))

private theorem partL578k17h17_88 : entry false policyL578k17h17 17 17 79201 78100 4 996073 69989 83987 = true := by
  decide +kernel

private theorem partL578k17h17_89 : entry false policyL578k17h17 17 17 78100 77478 4 985679 69989 83987 = true := by
  decide +kernel

private theorem partL578k17h17_90 : entry false policyL578k17h17 17 17 77478 77093 4 979749 69989 83987 = true := by
  decide +kernel

private theorem partL578k17h17_92 : entry false policyL578k17h17 17 17 77093 76056 4 491645467702 69989 76988 = true := by
  decide +kernel

private theorem partL578k17h17_93 : entry false policyL578k17h17 17 17 76056 74480 4 495823461854 69989 76988 = true := by
  decide +kernel

private theorem partL578k17h17_94 : entry false policyL578k17h17 17 17 74480 72156 4 502187452744 69989 76988 = true := by
  decide +kernel

private theorem partL578k17h17_95 : entry false policyL578k17h17 17 17 72156 68667 4 511609438792 69989 76988 = true := by
  decide +kernel

private theorem partL578k17h17_96 : entry false policyL578k17h17 17 17 68667 63371 4 525841416560 69989 76988 = true := by
  decide +kernel

private theorem partL578k17h17_97 : entry false policyL578k17h17 17 17 63371 55339 4 547643379330 69989 76988 = true := by
  decide +kernel

private theorem partL578k17h17_98 : entry false policyL578k17h17 17 17 55339 42960 4 581187312132 69989 76988 = true := by
  decide +kernel

private theorem partL578k17h17_99 : entry false policyL578k17h17 17 17 42960 22931 4 634077161026 69989 76988 = true := by
  decide +kernel

private theorem chainL578k17h17_100 : ChainAt false policyL578k17h17 17 17 22931 69989 76988 :=
  ChainAt.close (by decide +kernel : min 76988 (Maple.exteriorCost 22931) < 69989)

private theorem chainL578k17h17_95 : ChainAt false policyL578k17h17 17 17 72156 69989 76988 :=
  ChainAt.cons partL578k17h17_95 (ChainAt.cons partL578k17h17_96 (ChainAt.cons partL578k17h17_97 (ChainAt.cons partL578k17h17_98 (ChainAt.cons partL578k17h17_99 (chainL578k17h17_100)))))

private theorem partL578k17h17_101 : entry false policyL578k17h17 17 17 77093 76313 4 958295 76988 83987 = true := by
  decide +kernel

private theorem partL578k17h17_102 : entry false policyL578k17h17 17 17 76313 75317 4 468877419340 76988 83987 = true := by
  decide +kernel

private theorem partL578k17h17_103 : entry false policyL578k17h17 17 17 75317 73826 4 472879413230 76988 83987 = true := by
  decide +kernel

private theorem partL578k17h17_104 : entry false policyL578k17h17 17 17 73826 71572 4 478887403850 76988 83987 = true := by
  decide +kernel

private theorem partL578k17h17_105 : entry false policyL578k17h17 17 17 71572 68199 4 488003389100 76988 83987 = true := by
  decide +kernel

private theorem partL578k17h17_106 : entry false policyL578k17h17 17 17 68199 63106 4 501725365602 76988 83987 = true := by
  decide +kernel

private theorem partL578k17h17_107 : entry false policyL578k17h17 17 17 63106 55306 4 522629326258 76988 83987 = true := by
  decide +kernel

private theorem partL578k17h17_108 : entry false policyL578k17h17 17 17 55306 43177 4 555087253592 76988 83987 = true := by
  decide +kernel

private theorem partL578k17h17_109 : entry false policyL578k17h17 17 17 43177 23077 4 606685078236 76988 83987 = true := by
  decide +kernel

private theorem chainL578k17h17_110 : ChainAt false policyL578k17h17 17 17 23077 76988 83987 :=
  ChainAt.close (by decide +kernel : min 83987 (Maple.exteriorCost 23077) < 76988)

private theorem chainL578k17h17_104 : ChainAt false policyL578k17h17 17 17 73826 76988 83987 :=
  ChainAt.cons partL578k17h17_104 (ChainAt.cons partL578k17h17_105 (ChainAt.cons partL578k17h17_106 (ChainAt.cons partL578k17h17_107 (ChainAt.cons partL578k17h17_108 (ChainAt.cons partL578k17h17_109 (chainL578k17h17_110))))))

private theorem chainL578k17h17_91 : ChainAt false policyL578k17h17 17 17 77093 69989 83987 :=
  ChainAt.split (mid:=76988) (ChainAt.cons partL578k17h17_92 (ChainAt.cons partL578k17h17_93 (ChainAt.cons partL578k17h17_94 (chainL578k17h17_95)))) (ChainAt.cons partL578k17h17_101 (ChainAt.cons partL578k17h17_102 (ChainAt.cons partL578k17h17_103 (chainL578k17h17_104))))

private theorem chainL578k17h17_72 : ChainAt false policyL578k17h17 17 17 79201 55991 83987 :=
  ChainAt.split (mid:=69989) (ChainAt.cons partL578k17h17_73 (ChainAt.cons partL578k17h17_74 (ChainAt.cons partL578k17h17_75 (ChainAt.cons partL578k17h17_76 (ChainAt.cons partL578k17h17_77 (ChainAt.cons partL578k17h17_78 (ChainAt.cons partL578k17h17_79 (chainL578k17h17_80)))))))) (ChainAt.cons partL578k17h17_88 (ChainAt.cons partL578k17h17_89 (ChainAt.cons partL578k17h17_90 (chainL578k17h17_91))))

private theorem partL578k17h17_111 : entry false policyL578k17h17 17 17 82661 80934 4 995437 83987 111983 = true := by
  decide +kernel

private theorem partL578k17h17_112 : entry false policyL578k17h17 17 17 80934 80002 4 978495 83987 111983 = true := by
  decide +kernel

private theorem partL578k17h17_113 : entry false policyL578k17h17 17 17 80002 79434 4 969203 83987 111983 = true := by
  decide +kernel

private theorem partL578k17h17_114 : entry false policyL578k17h17 17 17 79434 79125 4 963485 83987 111983 = true := by
  decide +kernel

private theorem partL578k17h17_116 : entry false policyL578k17h17 17 17 79125 77973 4 960359 83987 97985 = true := by
  decide +kernel

private theorem partL578k17h17_117 : entry false policyL578k17h17 17 17 77973 77307 4 948587 83987 97985 = true := by
  decide +kernel

private theorem partL578k17h17_118 : entry false policyL578k17h17 17 17 77307 76915 4 941701 83987 97985 = true := by
  decide +kernel

private theorem partL578k17h17_120 : entry false policyL578k17h17 17 17 76915 75927 5 937619 83987 90986 = true := by
  decide +kernel

private theorem partL578k17h17_121 : entry false policyL578k17h17 17 17 75927 75102 5 927231 83987 90986 = true := by
  decide +kernel

private theorem partL578k17h17_122 : entry false policyL578k17h17 17 17 75102 73874 4 447897366342 83987 90986 = true := by
  decide +kernel

private theorem partL578k17h17_123 : entry false policyL578k17h17 17 17 73874 72009 4 452829358004 83987 90986 = true := by
  decide +kernel

private theorem partL578k17h17_124 : entry false policyL578k17h17 17 17 72009 69217 4 460341344892 83987 90986 = true := by
  decide +kernel

private theorem partL578k17h17_125 : entry false policyL578k17h17 17 17 69217 64988 4 471641324148 83987 90986 = true := by
  decide +kernel

private theorem partL578k17h17_126 : entry false policyL578k17h17 17 17 64988 58559 4 488881289752 83987 90986 = true := by
  decide +kernel

private theorem partL578k17h17_127 : entry false policyL578k17h17 17 17 58559 48547 4 515383228404 83987 90986 = true := by
  decide +kernel

private theorem partL578k17h17_128 : entry false policyL578k17h17 17 17 48547 32171 4 557399093672 83987 90986 = true := by
  decide +kernel

private theorem chainL578k17h17_129 : ChainAt false policyL578k17h17 17 17 32171 83987 90986 :=
  ChainAt.close (by decide +kernel : min 90986 (Maple.exteriorCost 32171) < 83987)

private theorem chainL578k17h17_123 : ChainAt false policyL578k17h17 17 17 73874 83987 90986 :=
  ChainAt.cons partL578k17h17_123 (ChainAt.cons partL578k17h17_124 (ChainAt.cons partL578k17h17_125 (ChainAt.cons partL578k17h17_126 (ChainAt.cons partL578k17h17_127 (ChainAt.cons partL578k17h17_128 (chainL578k17h17_129))))))

private theorem partL578k17h17_130 : entry false policyL578k17h17 17 17 76915 75629 5 917513 90986 97985 = true := by
  decide +kernel

private theorem partL578k17h17_131 : entry false policyL578k17h17 17 17 75629 74550 5 903321 90986 97985 = true := by
  decide +kernel

private theorem partL578k17h17_132 : entry false policyL578k17h17 17 17 74550 73392 4 424341315532 90986 97985 = true := by
  decide +kernel

private theorem partL578k17h17_133 : entry false policyL578k17h17 17 17 73392 71622 4 428979306918 90986 97985 = true := by
  decide +kernel

private theorem partL578k17h17_134 : entry false policyL578k17h17 17 17 71622 68966 4 436089293268 90986 97985 = true := by
  decide +kernel

private theorem partL578k17h17_135 : entry false policyL578k17h17 17 17 68966 64919 4 446805271570 90986 97985 = true := by
  decide +kernel

private theorem partL578k17h17_136 : entry false policyL578k17h17 17 17 64919 58730 4 463249235186 90986 97985 = true := by
  decide +kernel

private theorem partL578k17h17_137 : entry false policyL578k17h17 17 17 58730 48950 4 488665169026 90986 97985 = true := by
  decide +kernel

private theorem partL578k17h17_138 : entry false policyL578k17h17 17 17 48950 32494 4 529521012368 90986 97985 = true := by
  decide +kernel

private theorem chainL578k17h17_139 : ChainAt false policyL578k17h17 17 17 32494 90986 97985 :=
  ChainAt.close (by decide +kernel : min 97985 (Maple.exteriorCost 32494) < 90986)

private theorem chainL578k17h17_133 : ChainAt false policyL578k17h17 17 17 73392 90986 97985 :=
  ChainAt.cons partL578k17h17_133 (ChainAt.cons partL578k17h17_134 (ChainAt.cons partL578k17h17_135 (ChainAt.cons partL578k17h17_136 (ChainAt.cons partL578k17h17_137 (ChainAt.cons partL578k17h17_138 (chainL578k17h17_139))))))

private theorem chainL578k17h17_119 : ChainAt false policyL578k17h17 17 17 76915 83987 97985 :=
  ChainAt.split (mid:=90986) (ChainAt.cons partL578k17h17_120 (ChainAt.cons partL578k17h17_121 (ChainAt.cons partL578k17h17_122 (chainL578k17h17_123)))) (ChainAt.cons partL578k17h17_130 (ChainAt.cons partL578k17h17_131 (ChainAt.cons partL578k17h17_132 (chainL578k17h17_133))))

private theorem partL578k17h17_140 : entry false policyL578k17h17 17 17 79125 77722 4 920955 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_141 : entry false policyL578k17h17 17 17 77722 76659 5 905227 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_142 : entry false policyL578k17h17 17 17 76659 75749 5 893073 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_143 : entry false policyL578k17h17 17 17 75749 74927 5 882497 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_144 : entry false policyL578k17h17 17 17 74927 74247 5 872799 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_145 : entry false policyL578k17h17 17 17 74247 73651 5 864671 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_146 : entry false policyL578k17h17 17 17 73651 73138 5 857463 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_147 : entry false policyL578k17h17 17 17 73138 72735 5 851197 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_148 : entry false policyL578k17h17 17 17 72735 72358 5 846231 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_149 : entry false policyL578k17h17 17 17 72358 72022 5 841551 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_150 : entry false policyL578k17h17 17 17 72022 71629 4 408749246098 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_151 : entry false policyL578k17h17 17 17 71629 71014 4 410323242724 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_152 : entry false policyL578k17h17 17 17 71014 70087 4 412791237370 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_153 : entry false policyL578k17h17 17 17 70087 68679 4 416517229118 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_154 : entry false policyL578k17h17 17 17 68679 66515 4 422189216134 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_155 : entry false policyL578k17h17 17 17 66515 63205 4 430937195010 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_156 : entry false policyL578k17h17 17 17 63205 58023 4 444395159438 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_157 : entry false policyL578k17h17 17 17 58023 49752 4 465649092788 97985 111983 = true := by
  decide +kernel

private theorem partL578k17h17_158 : entry false policyL578k17h17 17 17 49752 33247 4 500066924394 97985 111983 = true := by
  decide +kernel

private theorem chainL578k17h17_159 : ChainAt false policyL578k17h17 17 17 33247 97985 111983 :=
  ChainAt.close (by decide +kernel : min 111983 (Maple.exteriorCost 33247) < 97985)

private theorem chainL578k17h17_147 : ChainAt false policyL578k17h17 17 17 73138 97985 111983 :=
  ChainAt.cons partL578k17h17_147 (ChainAt.cons partL578k17h17_148 (ChainAt.cons partL578k17h17_149 (ChainAt.cons partL578k17h17_150 (ChainAt.cons partL578k17h17_151 (ChainAt.cons partL578k17h17_152 (ChainAt.cons partL578k17h17_153 (ChainAt.cons partL578k17h17_154 (ChainAt.cons partL578k17h17_155 (ChainAt.cons partL578k17h17_156 (ChainAt.cons partL578k17h17_157 (ChainAt.cons partL578k17h17_158 (chainL578k17h17_159))))))))))))

private theorem chainL578k17h17_115 : ChainAt false policyL578k17h17 17 17 79125 83987 111983 :=
  ChainAt.split (mid:=97985) (ChainAt.cons partL578k17h17_116 (ChainAt.cons partL578k17h17_117 (ChainAt.cons partL578k17h17_118 (chainL578k17h17_119)))) (ChainAt.cons partL578k17h17_140 (ChainAt.cons partL578k17h17_141 (ChainAt.cons partL578k17h17_142 (ChainAt.cons partL578k17h17_143 (ChainAt.cons partL578k17h17_144 (ChainAt.cons partL578k17h17_145 (ChainAt.cons partL578k17h17_146 (chainL578k17h17_147))))))))

private theorem chainL578k17h17_67 : ChainAt false policyL578k17h17 17 17 82661 55991 111983 :=
  ChainAt.split (mid:=83987) (ChainAt.cons partL578k17h17_68 (ChainAt.cons partL578k17h17_69 (ChainAt.cons partL578k17h17_70 (ChainAt.cons partL578k17h17_71 (chainL578k17h17_72))))) (ChainAt.cons partL578k17h17_111 (ChainAt.cons partL578k17h17_112 (ChainAt.cons partL578k17h17_113 (ChainAt.cons partL578k17h17_114 (chainL578k17h17_115)))))

private theorem chainL578k17h17_66 : ChainAt false policyL578k17h17 17 17 82968 55991 111983 :=
  ChainAt.cons partL578k17h17_66 (chainL578k17h17_67)

private theorem chainL578k17h17_23 : ChainAt false policyL578k17h17 17 17 86763 0 111983 :=
  ChainAt.split (mid:=55991) (ChainAt.cons partL578k17h17_24 (ChainAt.cons partL578k17h17_25 (ChainAt.cons partL578k17h17_26 (chainL578k17h17_27)))) (ChainAt.cons partL578k17h17_63 (ChainAt.cons partL578k17h17_64 (ChainAt.cons partL578k17h17_65 (chainL578k17h17_66))))

private theorem partL578k17h17_160 : entry false policyL578k17h17 17 17 99443 95358 4 1090835 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_161 : entry false policyL578k17h17 17 17 95358 92297 4 1052115 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_162 : entry false policyL578k17h17 17 17 92297 90060 4 1021863 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_163 : entry false policyL578k17h17 17 17 90060 88470 4 999007 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_164 : entry false policyL578k17h17 17 17 88470 87344 4 982341 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_165 : entry false policyL578k17h17 17 17 87344 86266 4 970311 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_166 : entry false policyL578k17h17 17 17 86266 85463 4 958609 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_167 : entry false policyL578k17h17 17 17 85463 84857 4 949769 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_168 : entry false policyL578k17h17 17 17 84857 84422 4 943025 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_169 : entry false policyL578k17h17 17 17 84422 84100 4 938145 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_170 : entry false policyL578k17h17 17 17 84100 83862 4 934511 111983 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_172 : entry false policyL578k17h17 17 17 83862 81727 4 931813 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_173 : entry false policyL578k17h17 17 17 81727 80395 4 907131 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_174 : entry false policyL578k17h17 17 17 80395 79635 4 891267 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_175 : entry false policyL578k17h17 17 17 79635 79108 4 882045 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_176 : entry false policyL578k17h17 17 17 79108 78797 4 875571 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_177 : entry false policyL578k17h17 17 17 78797 78526 5 871721 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_178 : entry false policyL578k17h17 17 17 78526 78290 5 868347 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_179 : entry false policyL578k17h17 17 17 78290 77903 5 865393 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_180 : entry false policyL578k17h17 17 17 77903 77560 5 860523 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_181 : entry false policyL578k17h17 17 17 77560 77255 5 856173 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_182 : entry false policyL578k17h17 17 17 77255 77001 5 852279 111983 148391 = true := by
  decide +kernel

private theorem partL578k17h17_184 : entry false policyL578k17h17 17 17 77001 75395 5 849019 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_185 : entry false policyL578k17h17 17 17 75395 73902 5 827991 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_186 : entry false policyL578k17h17 17 17 73902 72505 5 807761 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_187 : entry false policyL578k17h17 17 17 72505 71178 5 788171 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_188 : entry false policyL578k17h17 17 17 71178 69682 5 768907 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_189 : entry false policyL578k17h17 17 17 69682 68189 5 746331 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_190 : entry false policyL578k17h17 17 17 68189 66711 5 722777 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_191 : entry false policyL578k17h17 17 17 66711 64681 4 378771077068 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_192 : entry false policyL578k17h17 17 17 64681 61475 4 386951049390 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_193 : entry false policyL578k17h17 17 17 61475 56147 4 399940998762 111983 130187 = true := by
  decide +kernel

private theorem partL578k17h17_194 : entry false policyL578k17h17 17 17 56147 43607 4 421718878648 111983 130187 = true := by
  decide +kernel

private theorem chainL578k17h17_195 : ChainAt false policyL578k17h17 17 17 43607 111983 130187 :=
  ChainAt.close (by decide +kernel : min 130187 (Maple.exteriorCost 43607) < 111983)

private theorem chainL578k17h17_185 : ChainAt false policyL578k17h17 17 17 75395 111983 130187 :=
  ChainAt.cons partL578k17h17_185 (ChainAt.cons partL578k17h17_186 (ChainAt.cons partL578k17h17_187 (ChainAt.cons partL578k17h17_188 (ChainAt.cons partL578k17h17_189 (ChainAt.cons partL578k17h17_190 (ChainAt.cons partL578k17h17_191 (ChainAt.cons partL578k17h17_192 (ChainAt.cons partL578k17h17_193 (ChainAt.cons partL578k17h17_194 (chainL578k17h17_195))))))))))

private theorem partL578k17h17_196 : entry false policyL578k17h17 17 17 77001 73247 5 772133 130187 148391 = true := by
  decide +kernel

private theorem partL578k17h17_197 : entry false policyL578k17h17 17 17 73247 69195 5 709139 130187 148391 = true := by
  decide +kernel

private theorem partL578k17h17_198 : entry false policyL578k17h17 17 17 69195 64054 5 629151 130187 148391 = true := by
  decide +kernel

private theorem partL578k17h17_199 : entry false policyL578k17h17 17 17 64054 55498 5 490077 130187 148391 = true := by
  decide +kernel

private theorem chainL578k17h17_200 : ChainAt false policyL578k17h17 17 17 55498 130187 148391 :=
  ChainAt.close (by decide +kernel : min 148391 (Maple.exteriorCost 55498) < 130187)

private theorem chainL578k17h17_197 : ChainAt false policyL578k17h17 17 17 73247 130187 148391 :=
  ChainAt.cons partL578k17h17_197 (ChainAt.cons partL578k17h17_198 (ChainAt.cons partL578k17h17_199 (chainL578k17h17_200)))

private theorem chainL578k17h17_183 : ChainAt false policyL578k17h17 17 17 77001 111983 148391 :=
  ChainAt.split (mid:=130187) (ChainAt.cons partL578k17h17_184 (chainL578k17h17_185)) (ChainAt.cons partL578k17h17_196 (chainL578k17h17_197))

private theorem partL578k17h17_201 : entry false policyL578k17h17 17 17 83862 79075 5 792985 148391 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_202 : entry false policyL578k17h17 17 17 79075 72933 5 707911 148391 1000000 = true := by
  decide +kernel

private theorem partL578k17h17_203 : entry false policyL578k17h17 17 17 72933 62999 5 560831 148391 1000000 = true := by
  decide +kernel

private theorem chainL578k17h17_204 : ChainAt false policyL578k17h17 17 17 62999 148391 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62999) < 148391)

private theorem chainL578k17h17_171 : ChainAt false policyL578k17h17 17 17 83862 111983 1000000 :=
  ChainAt.split (mid:=148391) (ChainAt.cons partL578k17h17_172 (ChainAt.cons partL578k17h17_173 (ChainAt.cons partL578k17h17_174 (ChainAt.cons partL578k17h17_175 (ChainAt.cons partL578k17h17_176 (ChainAt.cons partL578k17h17_177 (ChainAt.cons partL578k17h17_178 (ChainAt.cons partL578k17h17_179 (ChainAt.cons partL578k17h17_180 (ChainAt.cons partL578k17h17_181 (ChainAt.cons partL578k17h17_182 (chainL578k17h17_183)))))))))))) (ChainAt.cons partL578k17h17_201 (ChainAt.cons partL578k17h17_202 (ChainAt.cons partL578k17h17_203 (chainL578k17h17_204))))

private theorem chainL578k17h17_15 : ChainAt false policyL578k17h17 17 17 99443 0 1000000 :=
  ChainAt.split (mid:=111983) (ChainAt.cons partL578k17h17_16 (ChainAt.cons partL578k17h17_17 (ChainAt.cons partL578k17h17_18 (ChainAt.cons partL578k17h17_19 (ChainAt.cons partL578k17h17_20 (ChainAt.cons partL578k17h17_21 (ChainAt.cons partL578k17h17_22 (chainL578k17h17_23)))))))) (ChainAt.cons partL578k17h17_160 (ChainAt.cons partL578k17h17_161 (ChainAt.cons partL578k17h17_162 (ChainAt.cons partL578k17h17_163 (ChainAt.cons partL578k17h17_164 (ChainAt.cons partL578k17h17_165 (ChainAt.cons partL578k17h17_166 (ChainAt.cons partL578k17h17_167 (ChainAt.cons partL578k17h17_168 (ChainAt.cons partL578k17h17_169 (ChainAt.cons partL578k17h17_170 (chainL578k17h17_171))))))))))))

private theorem chainL578k17h17_13 : ChainAt false policyL578k17h17 17 17 100023 0 1000000 :=
  ChainAt.cons partL578k17h17_13 (ChainAt.cons partL578k17h17_14 (chainL578k17h17_15))

private theorem coverL578k17h17 : Covers false policyL578k17h17 17 17 :=
  ChainAt.cons partL578k17h17_0 (ChainAt.cons partL578k17h17_1 (ChainAt.cons partL578k17h17_2 (ChainAt.cons partL578k17h17_3 (ChainAt.cons partL578k17h17_4 (ChainAt.cons partL578k17h17_5 (ChainAt.cons partL578k17h17_6 (ChainAt.cons partL578k17h17_7 (ChainAt.cons partL578k17h17_8 (ChainAt.cons partL578k17h17_9 (ChainAt.cons partL578k17h17_10 (ChainAt.cons partL578k17h17_11 (ChainAt.cons partL578k17h17_12 (chainL578k17h17_13)))))))))))))

theorem rangeL578k17h17 : Section 578 578 17 17 :=
  section_of (p:=10035) (u:=102851) (P:=40411) coverL578k17h17 tollL578k17h17 gainL578k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
