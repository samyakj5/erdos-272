module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 590 to 596, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL590k17h17 : Mid.Policy := ⟨590, 596, 8, 5, 9908, 102289, false⟩

private theorem gainL590k17h17 : WorstPoint.Gram.checkGain true 16 40283 590 7 = true := by
  decide +kernel

private theorem tollL590k17h17 : WorstPoint.crestToll policyL590k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL590k17h17_0 : entry false policyL590k17h17 17 17 254000 157483 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_1 : entry false policyL590k17h17 17 17 157483 137748 4 1590877 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_2 : entry false policyL590k17h17 17 17 137748 127342 4 1488089 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_3 : entry false policyL590k17h17 17 17 127342 121593 4 1430913 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_4 : entry false policyL590k17h17 17 17 121593 113220 4 1398319 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_5 : entry false policyL590k17h17 17 17 113220 106544 4 1349439 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_6 : entry false policyL590k17h17 17 17 106544 101948 4 1309155 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_7 : entry false policyL590k17h17 17 17 101948 98850 4 1280683 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_8 : entry false policyL590k17h17 17 17 98850 96888 4 1261129 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_9 : entry false policyL590k17h17 17 17 96888 95612 4 1248585 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_10 : entry false policyL590k17h17 17 17 95612 94805 4 1240359 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_11 : entry false policyL590k17h17 17 17 94805 94297 4 1235129 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_12 : entry false policyL590k17h17 17 17 94297 93787 4 1231825 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_13 : entry false policyL590k17h17 17 17 93787 93487 4 1228499 0 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_15 : entry false policyL590k17h17 17 17 93487 87741 4 1226537 0 104383 = true := by
  decide +kernel

private theorem partL590k17h17_16 : entry false policyL590k17h17 17 17 87741 84882 4 1188357 0 104383 = true := by
  decide +kernel

private theorem partL590k17h17_17 : entry false policyL590k17h17 17 17 84882 83167 4 1168893 0 104383 = true := by
  decide +kernel

private theorem partL590k17h17_18 : entry false policyL590k17h17 17 17 83167 82321 4 1157059 0 104383 = true := by
  decide +kernel

private theorem partL590k17h17_19 : entry false policyL590k17h17 17 17 82321 81929 4 1151177 0 104383 = true := by
  decide +kernel

private theorem partL590k17h17_21 : entry false policyL590k17h17 17 17 81929 78875 4 1148441 0 52191 = true := by
  decide +kernel

private theorem partL590k17h17_22 : entry false policyL590k17h17 17 17 78875 77360 4 1126899 0 52191 = true := by
  decide +kernel

private theorem partL590k17h17_23 : entry false policyL590k17h17 17 17 77360 76588 4 1116059 0 52191 = true := by
  decide +kernel

private theorem partL590k17h17_24 : entry false policyL590k17h17 17 17 76588 76168 4 1110493 0 52191 = true := by
  decide +kernel

private theorem partL590k17h17_26 : entry false policyL590k17h17 17 17 76168 74409 4 1107455 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_27 : entry false policyL590k17h17 17 17 74409 73442 4 1094633 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_28 : entry false policyL590k17h17 17 17 73442 72296 4 772741860258 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_29 : entry false policyL590k17h17 17 17 72296 70569 4 777587856614 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_30 : entry false policyL590k17h17 17 17 70569 68002 4 784915851018 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_31 : entry false policyL590k17h17 17 17 68002 64128 4 795861842458 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_32 : entry false policyL590k17h17 17 17 64128 58321 4 812501828952 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_33 : entry false policyL590k17h17 17 17 58321 49552 4 837727807226 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_34 : entry false policyL590k17h17 17 17 49552 36235 4 876495770416 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_35 : entry false policyL590k17h17 17 17 36235 15570 4 937031701960 0 26095 = true := by
  decide +kernel

private theorem partL590k17h17_36 : entry false policyL590k17h17 17 17 15570 0 2 502630 0 26095 = true := by
  decide +kernel

private theorem chainL590k17h17_27 : ChainAt false policyL590k17h17 17 17 74409 0 26095 :=
  ChainAt.cons partL590k17h17_27 (ChainAt.cons partL590k17h17_28 (ChainAt.cons partL590k17h17_29 (ChainAt.cons partL590k17h17_30 (ChainAt.cons partL590k17h17_31 (ChainAt.cons partL590k17h17_32 (ChainAt.cons partL590k17h17_33 (ChainAt.cons partL590k17h17_34 (ChainAt.cons partL590k17h17_35 (ChainAt.endAt partL590k17h17_36)))))))))

private theorem partL590k17h17_37 : entry false policyL590k17h17 17 17 76168 74905 4 1062009 26095 52191 = true := by
  decide +kernel

private theorem partL590k17h17_38 : entry false policyL590k17h17 17 17 74905 74301 4 1051917 26095 52191 = true := by
  decide +kernel

private theorem partL590k17h17_39 : entry false policyL590k17h17 17 17 74301 73918 4 1047055 26095 52191 = true := by
  decide +kernel

private theorem partL590k17h17_41 : entry false policyL590k17h17 17 17 73918 71804 4 671195715152 26095 39143 = true := by
  decide +kernel

private theorem partL590k17h17_42 : entry false policyL590k17h17 17 17 71804 68645 4 679997706690 26095 39143 = true := by
  decide +kernel

private theorem partL590k17h17_43 : entry false policyL590k17h17 17 17 68645 63887 4 693225693532 26095 39143 = true := by
  decide +kernel

private theorem partL590k17h17_44 : entry false policyL590k17h17 17 17 63887 56690 4 713325672438 26095 39143 = true := by
  decide +kernel

private theorem partL590k17h17_45 : entry false policyL590k17h17 17 17 56690 45634 4 744141637100 26095 39143 = true := by
  decide +kernel

private theorem partL590k17h17_46 : entry false policyL590k17h17 17 17 45634 28488 4 792507572160 26095 39143 = true := by
  decide +kernel

private theorem partL590k17h17_47 : entry false policyL590k17h17 17 17 28488 658 4 870189425660 26095 39143 = true := by
  decide +kernel

private theorem chainL590k17h17_48 : ChainAt false policyL590k17h17 17 17 658 26095 39143 :=
  ChainAt.close (by decide +kernel : min 39143 (Maple.exteriorCost 658) < 26095)

private theorem partL590k17h17_49 : entry false policyL590k17h17 17 17 73918 72800 4 621891639460 39143 52191 = true := by
  decide +kernel

private theorem partL590k17h17_50 : entry false policyL590k17h17 17 17 72800 71129 4 626507634470 39143 52191 = true := by
  decide +kernel

private theorem partL590k17h17_51 : entry false policyL590k17h17 17 17 71129 68627 4 633425626840 39143 52191 = true := by
  decide +kernel

private theorem partL590k17h17_52 : entry false policyL590k17h17 17 17 68627 64872 4 643831615018 39143 52191 = true := by
  decide +kernel

private theorem partL590k17h17_53 : entry false policyL590k17h17 17 17 64872 59172 4 659553596298 39143 52191 = true := by
  decide +kernel

private theorem partL590k17h17_54 : entry false policyL590k17h17 17 17 59172 50496 4 683671565302 39143 52191 = true := by
  decide +kernel

private theorem partL590k17h17_55 : entry false policyL590k17h17 17 17 50496 37068 4 720989510542 39143 52191 = true := by
  decide +kernel

private theorem partL590k17h17_56 : entry false policyL590k17h17 17 17 37068 15680 4 780285396938 39143 52191 = true := by
  decide +kernel

private theorem chainL590k17h17_57 : ChainAt false policyL590k17h17 17 17 15680 39143 52191 :=
  ChainAt.close (by decide +kernel : min 52191 (Maple.exteriorCost 15680) < 39143)

private theorem chainL590k17h17_40 : ChainAt false policyL590k17h17 17 17 73918 26095 52191 :=
  ChainAt.split (mid:=39143) (ChainAt.cons partL590k17h17_41 (ChainAt.cons partL590k17h17_42 (ChainAt.cons partL590k17h17_43 (ChainAt.cons partL590k17h17_44 (ChainAt.cons partL590k17h17_45 (ChainAt.cons partL590k17h17_46 (ChainAt.cons partL590k17h17_47 (chainL590k17h17_48)))))))) (ChainAt.cons partL590k17h17_49 (ChainAt.cons partL590k17h17_50 (ChainAt.cons partL590k17h17_51 (ChainAt.cons partL590k17h17_52 (ChainAt.cons partL590k17h17_53 (ChainAt.cons partL590k17h17_54 (ChainAt.cons partL590k17h17_55 (ChainAt.cons partL590k17h17_56 (chainL590k17h17_57)))))))))

private theorem chainL590k17h17_38 : ChainAt false policyL590k17h17 17 17 74905 26095 52191 :=
  ChainAt.cons partL590k17h17_38 (ChainAt.cons partL590k17h17_39 (chainL590k17h17_40))

private theorem chainL590k17h17_25 : ChainAt false policyL590k17h17 17 17 76168 0 52191 :=
  ChainAt.split (mid:=26095) (ChainAt.cons partL590k17h17_26 (chainL590k17h17_27)) (ChainAt.cons partL590k17h17_37 (chainL590k17h17_38))

private theorem partL590k17h17_58 : entry false policyL590k17h17 17 17 81929 79759 4 1058805 52191 104383 = true := by
  decide +kernel

private theorem partL590k17h17_59 : entry false policyL590k17h17 17 17 79759 78647 4 1040371 52191 104383 = true := by
  decide +kernel

private theorem partL590k17h17_60 : entry false policyL590k17h17 17 17 78647 78044 4 1030781 52191 104383 = true := by
  decide +kernel

private theorem partL590k17h17_61 : entry false policyL590k17h17 17 17 78044 77693 4 1025539 52191 104383 = true := by
  decide +kernel

private theorem partL590k17h17_63 : entry false policyL590k17h17 17 17 77693 75955 4 1022473 52191 78287 = true := by
  decide +kernel

private theorem partL590k17h17_64 : entry false policyL590k17h17 17 17 75955 75064 4 1007143 52191 78287 = true := by
  decide +kernel

private theorem partL590k17h17_65 : entry false policyL590k17h17 17 17 75064 74592 4 999181 52191 78287 = true := by
  decide +kernel

private theorem partL590k17h17_66 : entry false policyL590k17h17 17 17 74592 74354 4 994933 52191 78287 = true := by
  decide +kernel

private theorem partL590k17h17_68 : entry false policyL590k17h17 17 17 74354 73296 4 992785 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_69 : entry false policyL590k17h17 17 17 73296 72698 4 983167 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_70 : entry false policyL590k17h17 17 17 72698 71917 4 577887555570 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_71 : entry false policyL590k17h17 17 17 71917 70747 4 581093551562 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_72 : entry false policyL590k17h17 17 17 70747 68988 4 585909545458 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_73 : entry false policyL590k17h17 17 17 68988 66326 4 593169536032 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_74 : entry false policyL590k17h17 17 17 66326 62312 4 604211521166 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_75 : entry false policyL590k17h17 17 17 62312 56195 4 620981497222 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_76 : entry false policyL590k17h17 17 17 56195 46811 4 646823456490 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_77 : entry false policyL590k17h17 17 17 46811 32139 4 687175380168 52191 65239 = true := by
  decide +kernel

private theorem partL590k17h17_78 : entry false policyL590k17h17 17 17 32139 6448 4 435904 52191 65239 = true := by
  decide +kernel

private theorem chainL590k17h17_79 : ChainAt false policyL590k17h17 17 17 6448 52191 65239 :=
  ChainAt.close (by decide +kernel : min 65239 (Maple.exteriorCost 6448) < 52191)

private theorem chainL590k17h17_78 : ChainAt false policyL590k17h17 17 17 32139 52191 65239 :=
  ChainAt.cons partL590k17h17_78 (chainL590k17h17_79)

private theorem partL590k17h17_80 : entry false policyL590k17h17 17 17 74354 73238 4 961503 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_81 : entry false policyL590k17h17 17 17 73238 72534 5 950643 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_82 : entry false policyL590k17h17 17 17 72534 72012 5 943717 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_83 : entry false policyL590k17h17 17 17 72012 71588 5 938543 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_84 : entry false policyL590k17h17 17 17 71588 71111 4 533671467984 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_85 : entry false policyL590k17h17 17 17 71111 70390 4 535621465152 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_86 : entry false policyL590k17h17 17 17 70390 69309 4 538571460818 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_87 : entry false policyL590k17h17 17 17 69309 67662 4 543001454200 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_88 : entry false policyL590k17h17 17 17 67662 65186 4 549771443828 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_89 : entry false policyL590k17h17 17 17 65186 61394 4 559993427526 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_90 : entry false policyL590k17h17 17 17 61394 55564 4 575753400694 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_91 : entry false policyL590k17h17 17 17 55564 46593 4 600239354014 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_92 : entry false policyL590k17h17 17 17 46593 32332 4 638551263050 65239 78287 = true := by
  decide +kernel

private theorem partL590k17h17_93 : entry false policyL590k17h17 17 17 32332 2787 4 701136946590 65239 78287 = true := by
  decide +kernel

private theorem chainL590k17h17_94 : ChainAt false policyL590k17h17 17 17 2787 65239 78287 :=
  ChainAt.close (by decide +kernel : min 78287 (Maple.exteriorCost 2787) < 65239)

private theorem chainL590k17h17_90 : ChainAt false policyL590k17h17 17 17 61394 65239 78287 :=
  ChainAt.cons partL590k17h17_90 (ChainAt.cons partL590k17h17_91 (ChainAt.cons partL590k17h17_92 (ChainAt.cons partL590k17h17_93 (chainL590k17h17_94))))

private theorem chainL590k17h17_67 : ChainAt false policyL590k17h17 17 17 74354 52191 78287 :=
  ChainAt.split (mid:=65239) (ChainAt.cons partL590k17h17_68 (ChainAt.cons partL590k17h17_69 (ChainAt.cons partL590k17h17_70 (ChainAt.cons partL590k17h17_71 (ChainAt.cons partL590k17h17_72 (ChainAt.cons partL590k17h17_73 (ChainAt.cons partL590k17h17_74 (ChainAt.cons partL590k17h17_75 (ChainAt.cons partL590k17h17_76 (ChainAt.cons partL590k17h17_77 (chainL590k17h17_78))))))))))) (ChainAt.cons partL590k17h17_80 (ChainAt.cons partL590k17h17_81 (ChainAt.cons partL590k17h17_82 (ChainAt.cons partL590k17h17_83 (ChainAt.cons partL590k17h17_84 (ChainAt.cons partL590k17h17_85 (ChainAt.cons partL590k17h17_86 (ChainAt.cons partL590k17h17_87 (ChainAt.cons partL590k17h17_88 (ChainAt.cons partL590k17h17_89 (chainL590k17h17_90)))))))))))

private theorem chainL590k17h17_64 : ChainAt false policyL590k17h17 17 17 75955 52191 78287 :=
  ChainAt.cons partL590k17h17_64 (ChainAt.cons partL590k17h17_65 (ChainAt.cons partL590k17h17_66 (chainL590k17h17_67)))

private theorem partL590k17h17_95 : entry false policyL590k17h17 17 17 77693 75937 4 960903 78287 104383 = true := by
  decide +kernel

private theorem partL590k17h17_96 : entry false policyL590k17h17 17 17 75937 74949 4 943165 78287 104383 = true := by
  decide +kernel

private theorem partL590k17h17_97 : entry false policyL590k17h17 17 17 74949 74423 4 933005 78287 104383 = true := by
  decide +kernel

private theorem partL590k17h17_98 : entry false policyL590k17h17 17 17 74423 74071 4 927541 78287 104383 = true := by
  decide +kernel

private theorem partL590k17h17_100 : entry false policyL590k17h17 17 17 74071 72781 5 923863 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_101 : entry false policyL590k17h17 17 17 72781 71708 5 910229 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_102 : entry false policyL590k17h17 17 17 71708 70806 5 898697 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_103 : entry false policyL590k17h17 17 17 70806 70061 5 888863 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_104 : entry false policyL590k17h17 17 17 70061 69435 5 880639 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_105 : entry false policyL590k17h17 17 17 69435 68576 4 493935367588 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_106 : entry false policyL590k17h17 17 17 68576 67281 4 497439361394 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_107 : entry false policyL590k17h17 17 17 67281 65305 4 502729351808 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_108 : entry false policyL590k17h17 17 17 65305 62267 4 510831336572 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_109 : entry false policyL590k17h17 17 17 62267 57572 4 523355311524 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_110 : entry false policyL590k17h17 17 17 57572 50287 4 542869268082 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_111 : entry false policyL590k17h17 17 17 50287 38529 4 573547183976 78287 91335 = true := by
  decide +kernel

private theorem partL590k17h17_112 : entry false policyL590k17h17 17 17 38529 13523 4 624144905404 78287 91335 = true := by
  decide +kernel

private theorem chainL590k17h17_113 : ChainAt false policyL590k17h17 17 17 13523 78287 91335 :=
  ChainAt.close (by decide +kernel : min 91335 (Maple.exteriorCost 13523) < 78287)

private theorem chainL590k17h17_110 : ChainAt false policyL590k17h17 17 17 57572 78287 91335 :=
  ChainAt.cons partL590k17h17_110 (ChainAt.cons partL590k17h17_111 (ChainAt.cons partL590k17h17_112 (chainL590k17h17_113)))

private theorem partL590k17h17_114 : entry false policyL590k17h17 17 17 74071 72062 5 884627 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_115 : entry false policyL590k17h17 17 17 72062 70299 5 861223 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_116 : entry false policyL590k17h17 17 17 70299 68810 5 839995 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_117 : entry false policyL590k17h17 17 17 68810 67446 5 821515 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_118 : entry false policyL590k17h17 17 17 67446 66076 4 453739257838 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_119 : entry false policyL590k17h17 17 17 66076 63964 4 459313245414 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_120 : entry false policyL590k17h17 17 17 63964 60666 4 467935225178 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_121 : entry false policyL590k17h17 17 17 60666 55446 4 481477190480 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_122 : entry false policyL590k17h17 17 17 55446 47004 4 503105124974 91335 104383 = true := by
  decide +kernel

private theorem partL590k17h17_123 : entry false policyL590k17h17 17 17 47004 30407 4 538608958782 91335 104383 = true := by
  decide +kernel

private theorem chainL590k17h17_124 : ChainAt false policyL590k17h17 17 17 30407 91335 104383 :=
  ChainAt.close (by decide +kernel : min 104383 (Maple.exteriorCost 30407) < 91335)

private theorem chainL590k17h17_99 : ChainAt false policyL590k17h17 17 17 74071 78287 104383 :=
  ChainAt.split (mid:=91335) (ChainAt.cons partL590k17h17_100 (ChainAt.cons partL590k17h17_101 (ChainAt.cons partL590k17h17_102 (ChainAt.cons partL590k17h17_103 (ChainAt.cons partL590k17h17_104 (ChainAt.cons partL590k17h17_105 (ChainAt.cons partL590k17h17_106 (ChainAt.cons partL590k17h17_107 (ChainAt.cons partL590k17h17_108 (ChainAt.cons partL590k17h17_109 (chainL590k17h17_110))))))))))) (ChainAt.cons partL590k17h17_114 (ChainAt.cons partL590k17h17_115 (ChainAt.cons partL590k17h17_116 (ChainAt.cons partL590k17h17_117 (ChainAt.cons partL590k17h17_118 (ChainAt.cons partL590k17h17_119 (ChainAt.cons partL590k17h17_120 (ChainAt.cons partL590k17h17_121 (ChainAt.cons partL590k17h17_122 (ChainAt.cons partL590k17h17_123 (chainL590k17h17_124)))))))))))

private theorem chainL590k17h17_96 : ChainAt false policyL590k17h17 17 17 75937 78287 104383 :=
  ChainAt.cons partL590k17h17_96 (ChainAt.cons partL590k17h17_97 (ChainAt.cons partL590k17h17_98 (chainL590k17h17_99)))

private theorem chainL590k17h17_62 : ChainAt false policyL590k17h17 17 17 77693 52191 104383 :=
  ChainAt.split (mid:=78287) (ChainAt.cons partL590k17h17_63 (chainL590k17h17_64)) (ChainAt.cons partL590k17h17_95 (chainL590k17h17_96))

private theorem chainL590k17h17_20 : ChainAt false policyL590k17h17 17 17 81929 0 104383 :=
  ChainAt.split (mid:=52191) (ChainAt.cons partL590k17h17_21 (ChainAt.cons partL590k17h17_22 (ChainAt.cons partL590k17h17_23 (ChainAt.cons partL590k17h17_24 (chainL590k17h17_25))))) (ChainAt.cons partL590k17h17_58 (ChainAt.cons partL590k17h17_59 (ChainAt.cons partL590k17h17_60 (ChainAt.cons partL590k17h17_61 (chainL590k17h17_62)))))

private theorem partL590k17h17_125 : entry false policyL590k17h17 17 17 93487 89221 4 1051511 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_126 : entry false policyL590k17h17 17 17 89221 86188 4 1009809 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_127 : entry false policyL590k17h17 17 17 86188 84054 4 978781 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_128 : entry false policyL590k17h17 17 17 84054 82333 4 956175 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_129 : entry false policyL590k17h17 17 17 82333 81039 4 937431 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_130 : entry false policyL590k17h17 17 17 81039 80088 4 923013 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_131 : entry false policyL590k17h17 17 17 80088 79437 4 912227 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_132 : entry false policyL590k17h17 17 17 79437 78887 4 904745 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_133 : entry false policyL590k17h17 17 17 78887 78503 4 898361 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_134 : entry false policyL590k17h17 17 17 78503 78231 4 893869 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_135 : entry false policyL590k17h17 17 17 78231 77997 4 890669 104383 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_137 : entry false policyL590k17h17 17 17 77997 76045 4 887905 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_138 : entry false policyL590k17h17 17 17 76045 74476 5 864381 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_139 : entry false policyL590k17h17 17 17 74476 73157 5 844841 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_140 : entry false policyL590k17h17 17 17 73157 71859 5 827933 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_141 : entry false policyL590k17h17 17 17 71859 70710 5 810829 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_142 : entry false policyL590k17h17 17 17 70710 69672 5 795269 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_143 : entry false policyL590k17h17 17 17 69672 68419 5 780847 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_144 : entry false policyL590k17h17 17 17 68419 67238 5 762935 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_145 : entry false policyL590k17h17 17 17 67238 66063 5 745501 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_146 : entry false policyL590k17h17 17 17 66063 64892 5 727571 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_147 : entry false policyL590k17h17 17 17 64892 63620 5 709059 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_148 : entry false policyL590k17h17 17 17 63620 62275 5 688135 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_149 : entry false policyL590k17h17 17 17 62275 60429 5 664959 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_150 : entry false policyL590k17h17 17 17 60429 57607 4 631064 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_151 : entry false policyL590k17h17 17 17 57607 51727 4 445813018964 104383 137459 = true := by
  decide +kernel

private theorem partL590k17h17_152 : entry false policyL590k17h17 17 17 51727 36923 4 470180872592 104383 137459 = true := by
  decide +kernel

private theorem chainL590k17h17_153 : ChainAt false policyL590k17h17 17 17 36923 104383 137459 :=
  ChainAt.close (by decide +kernel : min 137459 (Maple.exteriorCost 36923) < 104383)

private theorem chainL590k17h17_151 : ChainAt false policyL590k17h17 17 17 57607 104383 137459 :=
  ChainAt.cons partL590k17h17_151 (ChainAt.cons partL590k17h17_152 (chainL590k17h17_153))

private theorem chainL590k17h17_137 : ChainAt false policyL590k17h17 17 17 77997 104383 137459 :=
  ChainAt.cons partL590k17h17_137 (ChainAt.cons partL590k17h17_138 (ChainAt.cons partL590k17h17_139 (ChainAt.cons partL590k17h17_140 (ChainAt.cons partL590k17h17_141 (ChainAt.cons partL590k17h17_142 (ChainAt.cons partL590k17h17_143 (ChainAt.cons partL590k17h17_144 (ChainAt.cons partL590k17h17_145 (ChainAt.cons partL590k17h17_146 (ChainAt.cons partL590k17h17_147 (ChainAt.cons partL590k17h17_148 (ChainAt.cons partL590k17h17_149 (ChainAt.cons partL590k17h17_150 (chainL590k17h17_151))))))))))))))

private theorem partL590k17h17_154 : entry false policyL590k17h17 17 17 77997 72508 5 751569 137459 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_155 : entry false policyL590k17h17 17 17 72508 64907 5 647261 137459 1000000 = true := by
  decide +kernel

private theorem partL590k17h17_156 : entry false policyL590k17h17 17 17 64907 50279 5 398513 137459 1000000 = true := by
  decide +kernel

private theorem chainL590k17h17_157 : ChainAt false policyL590k17h17 17 17 50279 137459 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 50279) < 137459)

private theorem chainL590k17h17_154 : ChainAt false policyL590k17h17 17 17 77997 137459 1000000 :=
  ChainAt.cons partL590k17h17_154 (ChainAt.cons partL590k17h17_155 (ChainAt.cons partL590k17h17_156 (chainL590k17h17_157)))

private theorem chainL590k17h17_136 : ChainAt false policyL590k17h17 17 17 77997 104383 1000000 :=
  ChainAt.split (mid:=137459) (chainL590k17h17_137) (chainL590k17h17_154)

private theorem chainL590k17h17_14 : ChainAt false policyL590k17h17 17 17 93487 0 1000000 :=
  ChainAt.split (mid:=104383) (ChainAt.cons partL590k17h17_15 (ChainAt.cons partL590k17h17_16 (ChainAt.cons partL590k17h17_17 (ChainAt.cons partL590k17h17_18 (ChainAt.cons partL590k17h17_19 (chainL590k17h17_20)))))) (ChainAt.cons partL590k17h17_125 (ChainAt.cons partL590k17h17_126 (ChainAt.cons partL590k17h17_127 (ChainAt.cons partL590k17h17_128 (ChainAt.cons partL590k17h17_129 (ChainAt.cons partL590k17h17_130 (ChainAt.cons partL590k17h17_131 (ChainAt.cons partL590k17h17_132 (ChainAt.cons partL590k17h17_133 (ChainAt.cons partL590k17h17_134 (ChainAt.cons partL590k17h17_135 (chainL590k17h17_136))))))))))))

private theorem chainL590k17h17_13 : ChainAt false policyL590k17h17 17 17 93787 0 1000000 :=
  ChainAt.cons partL590k17h17_13 (chainL590k17h17_14)

private theorem coverL590k17h17 : Covers false policyL590k17h17 17 17 :=
  ChainAt.cons partL590k17h17_0 (ChainAt.cons partL590k17h17_1 (ChainAt.cons partL590k17h17_2 (ChainAt.cons partL590k17h17_3 (ChainAt.cons partL590k17h17_4 (ChainAt.cons partL590k17h17_5 (ChainAt.cons partL590k17h17_6 (ChainAt.cons partL590k17h17_7 (ChainAt.cons partL590k17h17_8 (ChainAt.cons partL590k17h17_9 (ChainAt.cons partL590k17h17_10 (ChainAt.cons partL590k17h17_11 (ChainAt.cons partL590k17h17_12 (chainL590k17h17_13)))))))))))))

theorem rangeL590k17h17 : Section 590 596 17 17 :=
  section_of (p:=9908) (u:=102289) (P:=40283) coverL590k17h17 tollL590k17h17 gainL590k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
