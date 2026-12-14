module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 579 to 580, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL579k17h17 : Mid.Policy := ⟨579, 580, 8, 5, 10006, 102835, false⟩

private theorem gainL579k17h17 : WorstPoint.Gram.checkGain true 16 40509 579 2 = true := by
  decide +kernel

private theorem tollL579k17h17 : WorstPoint.crestToll policyL579k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL579k17h17_0 : entry false policyL579k17h17 17 17 254000 159676 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_1 : entry false policyL579k17h17 17 17 159676 141238 4 1601891 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_2 : entry false policyL579k17h17 17 17 141238 131569 4 1506777 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_3 : entry false policyL579k17h17 17 17 131569 126300 4 1454409 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_4 : entry false policyL579k17h17 17 17 126300 123563 4 1425061 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_5 : entry false policyL579k17h17 17 17 123563 116706 4 1409573 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_6 : entry false policyL579k17h17 17 17 116706 111041 4 1370003 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_7 : entry false policyL579k17h17 17 17 111041 106797 4 1336425 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_8 : entry false policyL579k17h17 17 17 106797 104125 4 1310705 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_9 : entry false policyL579k17h17 17 17 104125 102294 4 1294249 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_10 : entry false policyL579k17h17 17 17 102294 101061 4 1282849 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_11 : entry false policyL579k17h17 17 17 101061 100235 4 1275115 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_12 : entry false policyL579k17h17 17 17 100235 99702 4 1269909 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_13 : entry false policyL579k17h17 17 17 99702 99342 4 1266537 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_14 : entry false policyL579k17h17 17 17 99342 99110 4 1264255 0 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_16 : entry false policyL579k17h17 17 17 99110 93065 4 1262781 0 111555 = true := by
  decide +kernel

private theorem partL579k17h17_17 : entry false policyL579k17h17 17 17 93065 89933 4 1223775 0 111555 = true := by
  decide +kernel

private theorem partL579k17h17_18 : entry false policyL579k17h17 17 17 89933 88352 4 1203065 0 111555 = true := by
  decide +kernel

private theorem partL579k17h17_19 : entry false policyL579k17h17 17 17 88352 87514 4 1192475 0 111555 = true := by
  decide +kernel

private theorem partL579k17h17_20 : entry false policyL579k17h17 17 17 87514 87155 4 1186823 0 111555 = true := by
  decide +kernel

private theorem partL579k17h17_21 : entry false policyL579k17h17 17 17 87155 86682 4 1184393 0 111555 = true := by
  decide +kernel

private theorem partL579k17h17_22 : entry false policyL579k17h17 17 17 86682 86449 4 1181185 0 111555 = true := by
  decide +kernel

private theorem partL579k17h17_24 : entry false policyL579k17h17 17 17 86449 83321 4 1179601 0 55777 = true := by
  decide +kernel

private theorem partL579k17h17_25 : entry false policyL579k17h17 17 17 83321 81746 4 1158127 0 55777 = true := by
  decide +kernel

private theorem partL579k17h17_26 : entry false policyL579k17h17 17 17 81746 80986 4 1147163 0 55777 = true := by
  decide +kernel

private theorem partL579k17h17_27 : entry false policyL579k17h17 17 17 80986 80591 4 1141833 0 55777 = true := by
  decide +kernel

private theorem partL579k17h17_29 : entry false policyL579k17h17 17 17 80591 78653 4 1139055 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_30 : entry false policyL579k17h17 17 17 78653 77633 4 1125317 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_31 : entry false policyL579k17h17 17 17 77633 76858 4 753481871498 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_32 : entry false policyL579k17h17 17 17 76858 75660 4 756723869164 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_33 : entry false policyL579k17h17 17 17 75660 73893 4 761749865514 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_34 : entry false policyL579k17h17 17 17 73893 71264 4 769183860024 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_35 : entry false policyL579k17h17 17 17 71264 67386 4 780301851624 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_36 : entry false policyL579k17h17 17 17 67386 61635 4 796819838682 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_37 : entry false policyL579k17h17 17 17 61635 53129 4 821589818154 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_38 : entry false policyL579k17h17 17 17 53129 40507 4 858845784344 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_39 : entry false policyL579k17h17 17 17 40507 21265 4 915591724156 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_40 : entry false policyL579k17h17 17 17 21265 0 3 586812 0 27888 = true := by
  decide +kernel

private theorem partL579k17h17_41 : entry false policyL579k17h17 17 17 80591 79308 4 1093437 27888 55777 = true := by
  decide +kernel

private theorem partL579k17h17_42 : entry false policyL579k17h17 17 17 79308 78592 4 1083463 27888 55777 = true := by
  decide +kernel

private theorem partL579k17h17_43 : entry false policyL579k17h17 17 17 78592 78224 4 1077855 27888 55777 = true := by
  decide +kernel

private theorem partL579k17h17_45 : entry false policyL579k17h17 17 17 78224 76540 4 645005719964 27888 41832 = true := by
  decide +kernel

private theorem partL579k17h17_46 : entry false policyL579k17h17 17 17 76540 74075 4 651935713542 27888 41832 = true := by
  decide +kernel

private theorem partL579k17h17_47 : entry false policyL579k17h17 17 17 74075 70426 4 662125703860 27888 41832 = true := by
  decide +kernel

private theorem partL579k17h17_48 : entry false policyL579k17h17 17 17 70426 64986 4 677309688868 27888 41832 = true := by
  decide +kernel

private theorem partL579k17h17_49 : entry false policyL579k17h17 17 17 64986 56901 4 700171664876 27888 41832 = true := by
  decide +kernel

private theorem partL579k17h17_50 : entry false policyL579k17h17 17 17 56901 44705 4 734669624872 27888 41832 = true := by
  decide +kernel

private theorem partL579k17h17_51 : entry false policyL579k17h17 17 17 44705 25917 4 787957551010 27888 41832 = true := by
  decide +kernel

private theorem partL579k17h17_52 : entry false policyL579k17h17 17 17 25917 0 3 500512 27888 41832 = true := by
  decide +kernel

private theorem partL579k17h17_53 : entry false policyL579k17h17 17 17 78224 77252 4 1048387 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_54 : entry false policyL579k17h17 17 17 77252 76220 4 596489636750 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_55 : entry false policyL579k17h17 17 17 76220 74732 4 600709632268 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_56 : entry false policyL579k17h17 17 17 74732 72491 4 606809625678 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_57 : entry false policyL579k17h17 17 17 72491 69185 4 616033615456 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_58 : entry false policyL579k17h17 17 17 69185 64278 4 629719599674 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_59 : entry false policyL579k17h17 17 17 64278 56988 4 650217574524 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_60 : entry false policyL579k17h17 17 17 56988 45965 4 681083532556 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_61 : entry false policyL579k17h17 17 17 45965 29055 4 728745454498 41832 55777 = true := by
  decide +kernel

private theorem partL579k17h17_62 : entry false policyL579k17h17 17 17 29055 118 4 457612 41832 55777 = true := by
  decide +kernel

private theorem chainL579k17h17_63 : ChainAt false policyL579k17h17 17 17 118 41832 55777 :=
  ChainAt.close (by decide +kernel : min 55777 (Maple.exteriorCost 118) < 41832)

private theorem chainL579k17h17_61 : ChainAt false policyL579k17h17 17 17 45965 41832 55777 :=
  ChainAt.cons partL579k17h17_61 (ChainAt.cons partL579k17h17_62 (chainL579k17h17_63))

private theorem chainL579k17h17_44 : ChainAt false policyL579k17h17 17 17 78224 27888 55777 :=
  ChainAt.split (mid:=41832) (ChainAt.cons partL579k17h17_45 (ChainAt.cons partL579k17h17_46 (ChainAt.cons partL579k17h17_47 (ChainAt.cons partL579k17h17_48 (ChainAt.cons partL579k17h17_49 (ChainAt.cons partL579k17h17_50 (ChainAt.cons partL579k17h17_51 (ChainAt.endAt partL579k17h17_52)))))))) (ChainAt.cons partL579k17h17_53 (ChainAt.cons partL579k17h17_54 (ChainAt.cons partL579k17h17_55 (ChainAt.cons partL579k17h17_56 (ChainAt.cons partL579k17h17_57 (ChainAt.cons partL579k17h17_58 (ChainAt.cons partL579k17h17_59 (ChainAt.cons partL579k17h17_60 (chainL579k17h17_61)))))))))

private theorem chainL579k17h17_28 : ChainAt false policyL579k17h17 17 17 80591 0 55777 :=
  ChainAt.split (mid:=27888) (ChainAt.cons partL579k17h17_29 (ChainAt.cons partL579k17h17_30 (ChainAt.cons partL579k17h17_31 (ChainAt.cons partL579k17h17_32 (ChainAt.cons partL579k17h17_33 (ChainAt.cons partL579k17h17_34 (ChainAt.cons partL579k17h17_35 (ChainAt.cons partL579k17h17_36 (ChainAt.cons partL579k17h17_37 (ChainAt.cons partL579k17h17_38 (ChainAt.cons partL579k17h17_39 (ChainAt.endAt partL579k17h17_40)))))))))))) (ChainAt.cons partL579k17h17_41 (ChainAt.cons partL579k17h17_42 (ChainAt.cons partL579k17h17_43 (chainL579k17h17_44))))

private theorem chainL579k17h17_27 : ChainAt false policyL579k17h17 17 17 80986 0 55777 :=
  ChainAt.cons partL579k17h17_27 (chainL579k17h17_28)

private theorem partL579k17h17_64 : entry false policyL579k17h17 17 17 86449 84359 4 1089443 55777 111555 = true := by
  decide +kernel

private theorem partL579k17h17_65 : entry false policyL579k17h17 17 17 84359 83232 4 1072131 55777 111555 = true := by
  decide +kernel

private theorem partL579k17h17_66 : entry false policyL579k17h17 17 17 83232 82655 4 1062663 55777 111555 = true := by
  decide +kernel

private theorem partL579k17h17_67 : entry false policyL579k17h17 17 17 82655 82347 4 1057779 55777 111555 = true := by
  decide +kernel

private theorem partL579k17h17_69 : entry false policyL579k17h17 17 17 82347 80571 4 1055161 55777 83666 = true := by
  decide +kernel

private theorem partL579k17h17_70 : entry false policyL579k17h17 17 17 80571 79667 4 1039925 55777 83666 = true := by
  decide +kernel

private theorem partL579k17h17_71 : entry false policyL579k17h17 17 17 79667 79150 4 1032073 55777 83666 = true := by
  decide +kernel

private theorem partL579k17h17_72 : entry false policyL579k17h17 17 17 79150 78872 4 1027551 55777 83666 = true := by
  decide +kernel

private theorem partL579k17h17_74 : entry false policyL579k17h17 17 17 78872 77746 4 1025111 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_75 : entry false policyL579k17h17 17 17 77746 77123 4 1015157 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_76 : entry false policyL579k17h17 17 17 77123 76762 4 1009603 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_77 : entry false policyL579k17h17 17 17 76762 76536 4 546297552664 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_78 : entry false policyL579k17h17 17 17 76536 76215 4 547215551550 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_79 : entry false policyL579k17h17 17 17 76215 75746 4 548519549962 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_80 : entry false policyL579k17h17 17 17 75746 75025 4 550425547626 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_81 : entry false policyL579k17h17 17 17 75025 73968 4 553359543996 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_82 : entry false policyL579k17h17 17 17 73968 72418 4 557667538592 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_83 : entry false policyL579k17h17 17 17 72418 70128 4 564003530488 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_84 : entry false policyL579k17h17 17 17 70128 66703 4 573401518090 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_85 : entry false policyL579k17h17 17 17 66703 61588 4 587543498520 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_86 : entry false policyL579k17h17 17 17 61588 53918 4 608859466646 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_87 : entry false policyL579k17h17 17 17 53918 42265 4 641275411256 55777 69721 = true := by
  decide +kernel

private theorem partL579k17h17_88 : entry false policyL579k17h17 17 17 42265 24046 4 691627299102 55777 69721 = true := by
  decide +kernel

private theorem chainL579k17h17_89 : ChainAt false policyL579k17h17 17 17 24046 55777 69721 :=
  ChainAt.close (by decide +kernel : min 69721 (Maple.exteriorCost 24046) < 55777)

private theorem chainL579k17h17_81 : ChainAt false policyL579k17h17 17 17 75025 55777 69721 :=
  ChainAt.cons partL579k17h17_81 (ChainAt.cons partL579k17h17_82 (ChainAt.cons partL579k17h17_83 (ChainAt.cons partL579k17h17_84 (ChainAt.cons partL579k17h17_85 (ChainAt.cons partL579k17h17_86 (ChainAt.cons partL579k17h17_87 (ChainAt.cons partL579k17h17_88 (chainL579k17h17_89))))))))

private theorem partL579k17h17_90 : entry false policyL579k17h17 17 17 78872 77770 4 993617 69721 83666 = true := by
  decide +kernel

private theorem partL579k17h17_91 : entry false policyL579k17h17 17 17 77770 77149 4 983189 69721 83666 = true := by
  decide +kernel

private theorem partL579k17h17_92 : entry false policyL579k17h17 17 17 77149 76775 4 977257 69721 83666 = true := by
  decide +kernel

private theorem partL579k17h17_94 : entry false policyL579k17h17 17 17 76775 75832 4 494385468046 69721 76693 = true := by
  decide +kernel

private theorem partL579k17h17_95 : entry false policyL579k17h17 17 17 75832 74404 4 498187462716 69721 76693 = true := by
  decide +kernel

private theorem partL579k17h17_96 : entry false policyL579k17h17 17 17 74404 72285 4 503959454462 69721 76693 = true := by
  decide +kernel

private theorem partL579k17h17_97 : entry false policyL579k17h17 17 17 72285 69093 4 512553441784 69721 76693 = true := by
  decide +kernel

private theorem partL579k17h17_98 : entry false policyL579k17h17 17 17 69093 64265 4 525569421624 69721 76693 = true := by
  decide +kernel

private theorem partL579k17h17_99 : entry false policyL579k17h17 17 17 64265 56963 4 545425388318 69721 76693 = true := by
  decide +kernel

private theorem partL579k17h17_100 : entry false policyL579k17h17 17 17 56963 45691 4 575849329608 69721 76693 = true := by
  decide +kernel

private theorem partL579k17h17_101 : entry false policyL579k17h17 17 17 45691 27640 4 623791205756 69721 76693 = true := by
  decide +kernel

private theorem chainL579k17h17_102 : ChainAt false policyL579k17h17 17 17 27640 69721 76693 :=
  ChainAt.close (by decide +kernel : min 76693 (Maple.exteriorCost 27640) < 69721)

private theorem chainL579k17h17_97 : ChainAt false policyL579k17h17 17 17 72285 69721 76693 :=
  ChainAt.cons partL579k17h17_97 (ChainAt.cons partL579k17h17_98 (ChainAt.cons partL579k17h17_99 (ChainAt.cons partL579k17h17_100 (ChainAt.cons partL579k17h17_101 (chainL579k17h17_102)))))

private theorem partL579k17h17_103 : entry false policyL579k17h17 17 17 76775 75979 4 955887 76693 83666 = true := by
  decide +kernel

private theorem partL579k17h17_104 : entry false policyL579k17h17 17 17 75979 75076 4 471775419650 76693 83666 = true := by
  decide +kernel

private theorem partL579k17h17_105 : entry false policyL579k17h17 17 17 75076 73725 4 475407414096 76693 83666 = true := by
  decide +kernel

private theorem partL579k17h17_106 : entry false policyL579k17h17 17 17 73725 71672 4 480855405594 76693 83666 = true := by
  decide +kernel

private theorem partL579k17h17_107 : entry false policyL579k17h17 17 17 71672 68574 4 489161392204 76693 83666 = true := by
  decide +kernel

private theorem partL579k17h17_108 : entry false policyL579k17h17 17 17 68574 63907 4 501763370816 76693 83666 = true := by
  decide +kernel

private theorem partL579k17h17_109 : entry false policyL579k17h17 17 17 63907 56742 4 520901335440 76693 83666 = true := by
  decide +kernel

private theorem partL579k17h17_110 : entry false policyL579k17h17 17 17 56742 45646 4 550657271340 76693 83666 = true := by
  decide +kernel

private theorem partL579k17h17_111 : entry false policyL579k17h17 17 17 45646 27528 4 597675129164 76693 83666 = true := by
  decide +kernel

private theorem chainL579k17h17_112 : ChainAt false policyL579k17h17 17 17 27528 76693 83666 :=
  ChainAt.close (by decide +kernel : min 83666 (Maple.exteriorCost 27528) < 76693)

private theorem chainL579k17h17_106 : ChainAt false policyL579k17h17 17 17 73725 76693 83666 :=
  ChainAt.cons partL579k17h17_106 (ChainAt.cons partL579k17h17_107 (ChainAt.cons partL579k17h17_108 (ChainAt.cons partL579k17h17_109 (ChainAt.cons partL579k17h17_110 (ChainAt.cons partL579k17h17_111 (chainL579k17h17_112))))))

private theorem chainL579k17h17_93 : ChainAt false policyL579k17h17 17 17 76775 69721 83666 :=
  ChainAt.split (mid:=76693) (ChainAt.cons partL579k17h17_94 (ChainAt.cons partL579k17h17_95 (ChainAt.cons partL579k17h17_96 (chainL579k17h17_97)))) (ChainAt.cons partL579k17h17_103 (ChainAt.cons partL579k17h17_104 (ChainAt.cons partL579k17h17_105 (chainL579k17h17_106))))

private theorem chainL579k17h17_73 : ChainAt false policyL579k17h17 17 17 78872 55777 83666 :=
  ChainAt.split (mid:=69721) (ChainAt.cons partL579k17h17_74 (ChainAt.cons partL579k17h17_75 (ChainAt.cons partL579k17h17_76 (ChainAt.cons partL579k17h17_77 (ChainAt.cons partL579k17h17_78 (ChainAt.cons partL579k17h17_79 (ChainAt.cons partL579k17h17_80 (chainL579k17h17_81)))))))) (ChainAt.cons partL579k17h17_90 (ChainAt.cons partL579k17h17_91 (ChainAt.cons partL579k17h17_92 (chainL579k17h17_93))))

private theorem partL579k17h17_113 : entry false policyL579k17h17 17 17 82347 80602 4 993173 83666 111555 = true := by
  decide +kernel

private theorem partL579k17h17_114 : entry false policyL579k17h17 17 17 80602 79658 4 976017 83666 111555 = true := by
  decide +kernel

private theorem partL579k17h17_115 : entry false policyL579k17h17 17 17 79658 79084 4 966583 83666 111555 = true := by
  decide +kernel

private theorem partL579k17h17_116 : entry false policyL579k17h17 17 17 79084 78781 4 960791 83666 111555 = true := by
  decide +kernel

private theorem partL579k17h17_118 : entry false policyL579k17h17 17 17 78781 77633 4 957717 83666 97610 = true := by
  decide +kernel

private theorem partL579k17h17_119 : entry false policyL579k17h17 17 17 77633 76958 4 945957 83666 97610 = true := by
  decide +kernel

private theorem partL579k17h17_120 : entry false policyL579k17h17 17 17 76958 76560 4 938959 83666 97610 = true := by
  decide +kernel

private theorem partL579k17h17_122 : entry false policyL579k17h17 17 17 76560 75660 5 934803 83666 90638 = true := by
  decide +kernel

private theorem partL579k17h17_123 : entry false policyL579k17h17 17 17 75660 74889 5 925319 83666 90638 = true := by
  decide +kernel

private theorem partL579k17h17_124 : entry false policyL579k17h17 17 17 74889 73788 4 450401367498 83666 90638 = true := by
  decide +kernel

private theorem partL579k17h17_125 : entry false policyL579k17h17 17 17 73788 72135 4 454825360024 83666 90638 = true := by
  decide +kernel

private theorem partL579k17h17_126 : entry false policyL579k17h17 17 17 72135 69659 4 461485348450 83666 90638 = true := by
  decide +kernel

private theorem partL579k17h17_127 : entry false policyL579k17h17 17 17 69659 65928 4 471505330254 83666 90638 = true := by
  decide +kernel

private theorem partL579k17h17_128 : entry false policyL579k17h17 17 17 65928 60215 4 486699300596 83666 90638 = true := by
  decide +kernel

private theorem partL579k17h17_129 : entry false policyL579k17h17 17 17 60215 51330 4 510195248586 83666 90638 = true := by
  decide +kernel

private theorem partL579k17h17_130 : entry false policyL579k17h17 17 17 51330 37064 4 547317142366 83666 90638 = true := by
  decide +kernel

private theorem chainL579k17h17_131 : ChainAt false policyL579k17h17 17 17 37064 83666 90638 :=
  ChainAt.close (by decide +kernel : min 90638 (Maple.exteriorCost 37064) < 83666)

private theorem chainL579k17h17_125 : ChainAt false policyL579k17h17 17 17 73788 83666 90638 :=
  ChainAt.cons partL579k17h17_125 (ChainAt.cons partL579k17h17_126 (ChainAt.cons partL579k17h17_127 (ChainAt.cons partL579k17h17_128 (ChainAt.cons partL579k17h17_129 (ChainAt.cons partL579k17h17_130 (chainL579k17h17_131))))))

private theorem partL579k17h17_132 : entry false policyL579k17h17 17 17 76560 75349 5 914663 90638 97610 = true := by
  decide +kernel

private theorem partL579k17h17_133 : entry false policyL579k17h17 17 17 75349 74322 5 901267 90638 97610 = true := by
  decide +kernel

private theorem partL579k17h17_134 : entry false policyL579k17h17 17 17 74322 73308 4 426995316698 90638 97610 = true := by
  decide +kernel

private theorem partL579k17h17_135 : entry false policyL579k17h17 17 17 73308 71749 4 431061309162 90638 97610 = true := by
  decide +kernel

private theorem partL579k17h17_136 : entry false policyL579k17h17 17 17 71749 69385 4 437325297196 90638 97610 = true := by
  decide +kernel

private theorem partL579k17h17_137 : entry false policyL579k17h17 17 17 69385 65800 4 446863278114 90638 97610 = true := by
  decide +kernel

private theorem partL579k17h17_138 : entry false policyL579k17h17 17 17 65800 60304 4 461415246664 90638 97610 = true := by
  decide +kernel

private theorem partL579k17h17_139 : entry false policyL579k17h17 17 17 60304 51651 4 483937190854 90638 97610 = true := by
  decide +kernel

private theorem partL579k17h17_140 : entry false policyL579k17h17 17 17 51651 37453 4 519933071016 90638 97610 = true := by
  decide +kernel

private theorem chainL579k17h17_141 : ChainAt false policyL579k17h17 17 17 37453 90638 97610 :=
  ChainAt.close (by decide +kernel : min 97610 (Maple.exteriorCost 37453) < 90638)

private theorem chainL579k17h17_135 : ChainAt false policyL579k17h17 17 17 73308 90638 97610 :=
  ChainAt.cons partL579k17h17_135 (ChainAt.cons partL579k17h17_136 (ChainAt.cons partL579k17h17_137 (ChainAt.cons partL579k17h17_138 (ChainAt.cons partL579k17h17_139 (ChainAt.cons partL579k17h17_140 (chainL579k17h17_141))))))

private theorem chainL579k17h17_121 : ChainAt false policyL579k17h17 17 17 76560 83666 97610 :=
  ChainAt.split (mid:=90638) (ChainAt.cons partL579k17h17_122 (ChainAt.cons partL579k17h17_123 (ChainAt.cons partL579k17h17_124 (chainL579k17h17_125)))) (ChainAt.cons partL579k17h17_132 (ChainAt.cons partL579k17h17_133 (ChainAt.cons partL579k17h17_134 (chainL579k17h17_135))))

private theorem partL579k17h17_142 : entry false policyL579k17h17 17 17 78781 77384 4 918265 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_143 : entry false policyL579k17h17 17 17 77384 76388 5 902561 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_144 : entry false policyL579k17h17 17 17 76388 75538 5 891147 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_145 : entry false policyL579k17h17 17 17 75538 74755 5 881255 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_146 : entry false policyL579k17h17 17 17 74755 74103 5 872015 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_147 : entry false policyL579k17h17 17 17 74103 73517 5 864223 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_148 : entry false policyL579k17h17 17 17 73517 73031 5 857141 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_149 : entry false policyL579k17h17 17 17 73031 72637 5 851209 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_150 : entry false policyL579k17h17 17 17 72637 72304 5 846361 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_151 : entry false policyL579k17h17 17 17 72304 71984 5 842235 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_152 : entry false policyL579k17h17 17 17 71984 71722 5 838243 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_153 : entry false policyL579k17h17 17 17 71722 71395 4 411793246748 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_154 : entry false policyL579k17h17 17 17 71395 70902 4 413105243936 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_155 : entry false policyL579k17h17 17 17 70902 70174 4 415083239642 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_156 : entry false policyL579k17h17 17 17 70174 69076 4 418011233194 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_157 : entry false policyL579k17h17 17 17 69076 67404 4 422433223198 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_158 : entry false policyL579k17h17 17 17 67404 64796 4 429187207308 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_159 : entry false policyL579k17h17 17 17 64796 60810 4 439767180684 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_160 : entry false policyL579k17h17 17 17 60810 54501 4 456049134562 97610 111555 = true := by
  decide +kernel

private theorem partL579k17h17_161 : entry false policyL579k17h17 17 17 54501 44106 4 482103040342 97610 111555 = true := by
  decide +kernel

private theorem chainL579k17h17_162 : ChainAt false policyL579k17h17 17 17 44106 97610 111555 :=
  ChainAt.close (by decide +kernel : min 111555 (Maple.exteriorCost 44106) < 97610)

private theorem chainL579k17h17_149 : ChainAt false policyL579k17h17 17 17 73031 97610 111555 :=
  ChainAt.cons partL579k17h17_149 (ChainAt.cons partL579k17h17_150 (ChainAt.cons partL579k17h17_151 (ChainAt.cons partL579k17h17_152 (ChainAt.cons partL579k17h17_153 (ChainAt.cons partL579k17h17_154 (ChainAt.cons partL579k17h17_155 (ChainAt.cons partL579k17h17_156 (ChainAt.cons partL579k17h17_157 (ChainAt.cons partL579k17h17_158 (ChainAt.cons partL579k17h17_159 (ChainAt.cons partL579k17h17_160 (ChainAt.cons partL579k17h17_161 (chainL579k17h17_162)))))))))))))

private theorem chainL579k17h17_117 : ChainAt false policyL579k17h17 17 17 78781 83666 111555 :=
  ChainAt.split (mid:=97610) (ChainAt.cons partL579k17h17_118 (ChainAt.cons partL579k17h17_119 (ChainAt.cons partL579k17h17_120 (chainL579k17h17_121)))) (ChainAt.cons partL579k17h17_142 (ChainAt.cons partL579k17h17_143 (ChainAt.cons partL579k17h17_144 (ChainAt.cons partL579k17h17_145 (ChainAt.cons partL579k17h17_146 (ChainAt.cons partL579k17h17_147 (ChainAt.cons partL579k17h17_148 (chainL579k17h17_149))))))))

private theorem chainL579k17h17_68 : ChainAt false policyL579k17h17 17 17 82347 55777 111555 :=
  ChainAt.split (mid:=83666) (ChainAt.cons partL579k17h17_69 (ChainAt.cons partL579k17h17_70 (ChainAt.cons partL579k17h17_71 (ChainAt.cons partL579k17h17_72 (chainL579k17h17_73))))) (ChainAt.cons partL579k17h17_113 (ChainAt.cons partL579k17h17_114 (ChainAt.cons partL579k17h17_115 (ChainAt.cons partL579k17h17_116 (chainL579k17h17_117)))))

private theorem chainL579k17h17_67 : ChainAt false policyL579k17h17 17 17 82655 55777 111555 :=
  ChainAt.cons partL579k17h17_67 (chainL579k17h17_68)

private theorem chainL579k17h17_23 : ChainAt false policyL579k17h17 17 17 86449 0 111555 :=
  ChainAt.split (mid:=55777) (ChainAt.cons partL579k17h17_24 (ChainAt.cons partL579k17h17_25 (ChainAt.cons partL579k17h17_26 (chainL579k17h17_27)))) (ChainAt.cons partL579k17h17_64 (ChainAt.cons partL579k17h17_65 (ChainAt.cons partL579k17h17_66 (chainL579k17h17_67))))

private theorem partL579k17h17_163 : entry false policyL579k17h17 17 17 99110 95004 4 1088653 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_164 : entry false policyL579k17h17 17 17 95004 91929 4 1049667 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_165 : entry false policyL579k17h17 17 17 91929 89672 4 1019213 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_166 : entry false policyL579k17h17 17 17 89672 88077 4 996095 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_167 : entry false policyL579k17h17 17 17 88077 86946 4 979331 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_168 : entry false policyL579k17h17 17 17 86946 85838 4 967213 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_169 : entry false policyL579k17h17 17 17 85838 85046 4 955145 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_170 : entry false policyL579k17h17 17 17 85046 84438 4 946395 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_171 : entry false policyL579k17h17 17 17 84438 84004 4 939605 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_172 : entry false policyL579k17h17 17 17 84004 83684 4 934719 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_173 : entry false policyL579k17h17 17 17 83684 83420 4 931095 111555 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_175 : entry false policyL579k17h17 17 17 83420 81303 4 928091 111555 147636 = true := by
  decide +kernel

private theorem partL579k17h17_176 : entry false policyL579k17h17 17 17 81303 79989 4 903517 111555 147636 = true := by
  decide +kernel

private theorem partL579k17h17_177 : entry false policyL579k17h17 17 17 79989 79234 4 887805 111555 147636 = true := by
  decide +kernel

private theorem partL579k17h17_178 : entry false policyL579k17h17 17 17 79234 78710 4 878605 111555 147636 = true := by
  decide +kernel

private theorem partL579k17h17_179 : entry false policyL579k17h17 17 17 78710 78349 4 872143 111555 147636 = true := by
  decide +kernel

private theorem partL579k17h17_180 : entry false policyL579k17h17 17 17 78349 78099 4 867655 111555 147636 = true := by
  decide +kernel

private theorem partL579k17h17_182 : entry false policyL579k17h17 17 17 78099 76443 5 864527 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_183 : entry false policyL579k17h17 17 17 76443 74904 5 843409 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_184 : entry false policyL579k17h17 17 17 74904 73460 5 823113 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_185 : entry false policyL579k17h17 17 17 73460 72119 5 803421 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_186 : entry false policyL579k17h17 17 17 72119 70836 5 784513 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_187 : entry false policyL579k17h17 17 17 70836 69382 5 765801 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_188 : entry false policyL579k17h17 17 17 69382 67903 5 743777 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_189 : entry false policyL579k17h17 17 17 67903 66433 5 720369 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_190 : entry false policyL579k17h17 17 17 66433 64457 4 381921077866 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_191 : entry false policyL579k17h17 17 17 64457 61335 4 389893050852 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_192 : entry false policyL579k17h17 17 17 61335 56112 4 402551001592 111555 129595 = true := by
  decide +kernel

private theorem partL579k17h17_193 : entry false policyL579k17h17 17 17 56112 43919 4 423914885332 111555 129595 = true := by
  decide +kernel

private theorem chainL579k17h17_194 : ChainAt false policyL579k17h17 17 17 43919 111555 129595 :=
  ChainAt.close (by decide +kernel : min 129595 (Maple.exteriorCost 43919) < 111555)

private theorem chainL579k17h17_188 : ChainAt false policyL579k17h17 17 17 69382 111555 129595 :=
  ChainAt.cons partL579k17h17_188 (ChainAt.cons partL579k17h17_189 (ChainAt.cons partL579k17h17_190 (ChainAt.cons partL579k17h17_191 (ChainAt.cons partL579k17h17_192 (ChainAt.cons partL579k17h17_193 (chainL579k17h17_194))))))

private theorem partL579k17h17_195 : entry false policyL579k17h17 17 17 78099 74548 5 791855 129595 147636 = true := by
  decide +kernel

private theorem partL579k17h17_196 : entry false policyL579k17h17 17 17 74548 70638 5 735129 129595 147636 = true := by
  decide +kernel

private theorem partL579k17h17_197 : entry false policyL579k17h17 17 17 70638 65952 5 663485 129595 147636 = true := by
  decide +kernel

private theorem partL579k17h17_198 : entry false policyL579k17h17 17 17 65952 59248 5 555365 129595 147636 = true := by
  decide +kernel

private theorem chainL579k17h17_199 : ChainAt false policyL579k17h17 17 17 59248 129595 147636 :=
  ChainAt.close (by decide +kernel : min 147636 (Maple.exteriorCost 59248) < 129595)

private theorem chainL579k17h17_181 : ChainAt false policyL579k17h17 17 17 78099 111555 147636 :=
  ChainAt.split (mid:=129595) (ChainAt.cons partL579k17h17_182 (ChainAt.cons partL579k17h17_183 (ChainAt.cons partL579k17h17_184 (ChainAt.cons partL579k17h17_185 (ChainAt.cons partL579k17h17_186 (ChainAt.cons partL579k17h17_187 (chainL579k17h17_188))))))) (ChainAt.cons partL579k17h17_195 (ChainAt.cons partL579k17h17_196 (ChainAt.cons partL579k17h17_197 (ChainAt.cons partL579k17h17_198 (chainL579k17h17_199)))))

private theorem partL579k17h17_200 : entry false policyL579k17h17 17 17 83420 78703 5 789515 147636 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_201 : entry false policyL579k17h17 17 17 78703 72587 5 705411 147636 1000000 = true := by
  decide +kernel

private theorem partL579k17h17_202 : entry false policyL579k17h17 17 17 72587 62682 5 558571 147636 1000000 = true := by
  decide +kernel

private theorem chainL579k17h17_203 : ChainAt false policyL579k17h17 17 17 62682 147636 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62682) < 147636)

private theorem chainL579k17h17_174 : ChainAt false policyL579k17h17 17 17 83420 111555 1000000 :=
  ChainAt.split (mid:=147636) (ChainAt.cons partL579k17h17_175 (ChainAt.cons partL579k17h17_176 (ChainAt.cons partL579k17h17_177 (ChainAt.cons partL579k17h17_178 (ChainAt.cons partL579k17h17_179 (ChainAt.cons partL579k17h17_180 (chainL579k17h17_181))))))) (ChainAt.cons partL579k17h17_200 (ChainAt.cons partL579k17h17_201 (ChainAt.cons partL579k17h17_202 (chainL579k17h17_203))))

private theorem chainL579k17h17_15 : ChainAt false policyL579k17h17 17 17 99110 0 1000000 :=
  ChainAt.split (mid:=111555) (ChainAt.cons partL579k17h17_16 (ChainAt.cons partL579k17h17_17 (ChainAt.cons partL579k17h17_18 (ChainAt.cons partL579k17h17_19 (ChainAt.cons partL579k17h17_20 (ChainAt.cons partL579k17h17_21 (ChainAt.cons partL579k17h17_22 (chainL579k17h17_23)))))))) (ChainAt.cons partL579k17h17_163 (ChainAt.cons partL579k17h17_164 (ChainAt.cons partL579k17h17_165 (ChainAt.cons partL579k17h17_166 (ChainAt.cons partL579k17h17_167 (ChainAt.cons partL579k17h17_168 (ChainAt.cons partL579k17h17_169 (ChainAt.cons partL579k17h17_170 (ChainAt.cons partL579k17h17_171 (ChainAt.cons partL579k17h17_172 (ChainAt.cons partL579k17h17_173 (chainL579k17h17_174))))))))))))

private theorem chainL579k17h17_13 : ChainAt false policyL579k17h17 17 17 99702 0 1000000 :=
  ChainAt.cons partL579k17h17_13 (ChainAt.cons partL579k17h17_14 (chainL579k17h17_15))

private theorem coverL579k17h17 : Covers false policyL579k17h17 17 17 :=
  ChainAt.cons partL579k17h17_0 (ChainAt.cons partL579k17h17_1 (ChainAt.cons partL579k17h17_2 (ChainAt.cons partL579k17h17_3 (ChainAt.cons partL579k17h17_4 (ChainAt.cons partL579k17h17_5 (ChainAt.cons partL579k17h17_6 (ChainAt.cons partL579k17h17_7 (ChainAt.cons partL579k17h17_8 (ChainAt.cons partL579k17h17_9 (ChainAt.cons partL579k17h17_10 (ChainAt.cons partL579k17h17_11 (ChainAt.cons partL579k17h17_12 (chainL579k17h17_13)))))))))))))

theorem rangeL579k17h17 : Section 579 580 17 17 :=
  section_of (p:=10006) (u:=102835) (P:=40509) coverL579k17h17 tollL579k17h17 gainL579k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
