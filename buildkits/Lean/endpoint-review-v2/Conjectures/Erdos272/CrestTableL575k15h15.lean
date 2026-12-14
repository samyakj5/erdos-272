module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 575 to 582, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL575k15h15 : Mid.Policy := ⟨575, 582, 8, 5, 9472, 99766, false⟩

private theorem gainL575k15h15 : WorstPoint.Gram.checkGain true 14 33499 575 8 = true := by
  decide +kernel

private theorem tollL575k15h15 : WorstPoint.crestToll policyL575k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL575k15h15_0 : entry false policyL575k15h15 15 15 254000 151804 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_1 : entry false policyL575k15h15 15 15 151804 128584 3 1561993 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_2 : entry false policyL575k15h15 15 15 128584 117045 3 1437857 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_3 : entry false policyL575k15h15 15 15 117045 104500 3 1371985 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_4 : entry false policyL575k15h15 15 15 104500 95748 4 1296571 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_5 : entry false policyL575k15h15 15 15 95748 88922 4 1241239 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_6 : entry false policyL575k15h15 15 15 88922 83529 4 1196303 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_7 : entry false policyL575k15h15 15 15 83529 79302 4 1159567 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_8 : entry false policyL575k15h15 15 15 79302 76062 4 1129937 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_9 : entry false policyL575k15h15 15 15 76062 73439 4 1106685 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_10 : entry false policyL575k15h15 15 15 73439 71423 4 1087497 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_11 : entry false policyL575k15h15 15 15 71423 69952 4 1072515 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_12 : entry false policyL575k15h15 15 15 69952 68518 4 1061449 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_13 : entry false policyL575k15h15 15 15 68518 67386 4 1050549 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_14 : entry false policyL575k15h15 15 15 67386 66553 4 1041865 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_15 : entry false policyL575k15h15 15 15 66553 65857 4 1035427 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_16 : entry false policyL575k15h15 15 15 65857 65364 4 1030017 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_17 : entry false policyL575k15h15 15 15 65364 65026 4 1026167 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_18 : entry false policyL575k15h15 15 15 65026 64787 4 1023519 0 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_20 : entry false policyL575k15h15 15 15 64787 60218 4 1021643 0 69636 = true := by
  decide +kernel

private theorem partL575k15h15_21 : entry false policyL575k15h15 15 15 60218 57151 4 985087 0 69636 = true := by
  decide +kernel

private theorem partL575k15h15_22 : entry false policyL575k15h15 15 15 57151 55114 4 959763 0 69636 = true := by
  decide +kernel

private theorem partL575k15h15_23 : entry false policyL575k15h15 15 15 55114 53798 4 942567 0 69636 = true := by
  decide +kernel

private theorem partL575k15h15_24 : entry false policyL575k15h15 15 15 53798 52986 4 931287 0 69636 = true := by
  decide +kernel

private theorem partL575k15h15_25 : entry false policyL575k15h15 15 15 52986 52406 4 924259 0 69636 = true := by
  decide +kernel

private theorem partL575k15h15_26 : entry false policyL575k15h15 15 15 52406 52030 4 919207 0 69636 = true := by
  decide +kernel

private theorem partL575k15h15_27 : entry false policyL575k15h15 15 15 52030 51803 4 915915 0 69636 = true := by
  decide +kernel

private theorem partL575k15h15_29 : entry false policyL575k15h15 15 15 51803 49363 4 913923 0 34818 = true := by
  decide +kernel

private theorem partL575k15h15_30 : entry false policyL575k15h15 15 15 49363 47824 4 892223 0 34818 = true := by
  decide +kernel

private theorem partL575k15h15_31 : entry false policyL575k15h15 15 15 47824 46768 4 878259 0 34818 = true := by
  decide +kernel

private theorem partL575k15h15_32 : entry false policyL575k15h15 15 15 46768 46027 4 868549 0 34818 = true := by
  decide +kernel

private theorem partL575k15h15_33 : entry false policyL575k15h15 15 15 46027 45545 4 861669 0 34818 = true := by
  decide +kernel

private theorem partL575k15h15_34 : entry false policyL575k15h15 15 15 45545 45212 4 857163 0 34818 = true := by
  decide +kernel

private theorem partL575k15h15_36 : entry false policyL575k15h15 15 15 45212 43774 4 854037 0 17409 = true := by
  decide +kernel

private theorem partL575k15h15_37 : entry false policyL575k15h15 15 15 43774 42797 4 840401 0 17409 = true := by
  decide +kernel

private theorem partL575k15h15_38 : entry false policyL575k15h15 15 15 42797 42172 4 831009 0 17409 = true := by
  decide +kernel

private theorem partL575k15h15_39 : entry false policyL575k15h15 15 15 42172 41712 4 824945 0 17409 = true := by
  decide +kernel

private theorem partL575k15h15_40 : entry false policyL575k15h15 15 15 41712 41418 4 820453 0 17409 = true := by
  decide +kernel

private theorem partL575k15h15_42 : entry false policyL575k15h15 15 15 41418 40636 4 817569 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_43 : entry false policyL575k15h15 15 15 40636 40115 4 809847 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_44 : entry false policyL575k15h15 15 15 40115 39787 4 804661 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_45 : entry false policyL575k15h15 15 15 39787 39463 4 928687730064 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_46 : entry false policyL575k15h15 15 15 39463 38812 4 930179728300 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_47 : entry false policyL575k15h15 15 15 38812 37567 4 933181724722 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_48 : entry false policyL575k15h15 15 15 37567 35100 4 938937717736 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_49 : entry false policyL575k15h15 15 15 35100 30262 4 950397703306 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_50 : entry false policyL575k15h15 15 15 30262 20488 4 973099672448 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_51 : entry false policyL575k15h15 15 15 20488 0 4 1019917595972 0 8704 = true := by
  decide +kernel

private theorem partL575k15h15_52 : entry false policyL575k15h15 15 15 41418 40560 4 791219 8704 17409 = true := by
  decide +kernel

private theorem partL575k15h15_53 : entry false policyL575k15h15 15 15 40560 39964 4 782255 8704 17409 = true := by
  decide +kernel

private theorem partL575k15h15_54 : entry false policyL575k15h15 15 15 39964 39512 4 893623669588 8704 17409 = true := by
  decide +kernel

private theorem partL575k15h15_55 : entry false policyL575k15h15 15 15 39512 38604 4 895691666850 8704 17409 = true := by
  decide +kernel

private theorem partL575k15h15_56 : entry false policyL575k15h15 15 15 38604 36854 4 899851661266 8704 17409 = true := by
  decide +kernel

private theorem partL575k15h15_57 : entry false policyL575k15h15 15 15 36854 33344 4 907899650160 8704 17409 = true := by
  decide +kernel

private theorem partL575k15h15_58 : entry false policyL575k15h15 15 15 33344 26358 4 924155626376 8704 17409 = true := by
  decide +kernel

private theorem partL575k15h15_59 : entry false policyL575k15h15 15 15 26358 11950 4 956973571524 8704 17409 = true := by
  decide +kernel

private theorem partL575k15h15_60 : entry false policyL575k15h15 15 15 11950 0 2 370020 8704 17409 = true := by
  decide +kernel

private theorem chainL575k15h15_41 : ChainAt false policyL575k15h15 15 15 41418 0 17409 :=
  ChainAt.split (mid:=8704) (ChainAt.cons partL575k15h15_42 (ChainAt.cons partL575k15h15_43 (ChainAt.cons partL575k15h15_44 (ChainAt.cons partL575k15h15_45 (ChainAt.cons partL575k15h15_46 (ChainAt.cons partL575k15h15_47 (ChainAt.cons partL575k15h15_48 (ChainAt.cons partL575k15h15_49 (ChainAt.cons partL575k15h15_50 (ChainAt.endAt partL575k15h15_51)))))))))) (ChainAt.cons partL575k15h15_52 (ChainAt.cons partL575k15h15_53 (ChainAt.cons partL575k15h15_54 (ChainAt.cons partL575k15h15_55 (ChainAt.cons partL575k15h15_56 (ChainAt.cons partL575k15h15_57 (ChainAt.cons partL575k15h15_58 (ChainAt.cons partL575k15h15_59 (ChainAt.endAt partL575k15h15_60)))))))))

private theorem partL575k15h15_61 : entry false policyL575k15h15 15 15 45212 43668 4 803401 17409 34818 = true := by
  decide +kernel

private theorem partL575k15h15_62 : entry false policyL575k15h15 15 15 43668 42580 4 787081 17409 34818 = true := by
  decide +kernel

private theorem partL575k15h15_63 : entry false policyL575k15h15 15 15 42580 41846 4 775365 17409 34818 = true := by
  decide +kernel

private theorem partL575k15h15_64 : entry false policyL575k15h15 15 15 41846 41323 4 767355 17409 34818 = true := by
  decide +kernel

private theorem partL575k15h15_65 : entry false policyL575k15h15 15 15 41323 40945 4 761593 17409 34818 = true := by
  decide +kernel

private theorem partL575k15h15_66 : entry false policyL575k15h15 15 15 40945 40662 4 757399 17409 34818 = true := by
  decide +kernel

private theorem partL575k15h15_68 : entry false policyL575k15h15 15 15 40662 39819 4 754243 17409 26113 = true := by
  decide +kernel

private theorem partL575k15h15_69 : entry false policyL575k15h15 15 15 39819 38865 4 860191604950 17409 26113 = true := by
  decide +kernel

private theorem partL575k15h15_70 : entry false policyL575k15h15 15 15 38865 36964 4 864533598404 17409 26113 = true := by
  decide +kernel

private theorem partL575k15h15_71 : entry false policyL575k15h15 15 15 36964 33167 4 873217584868 17409 26113 = true := by
  decide +kernel

private theorem partL575k15h15_72 : entry false policyL575k15h15 15 15 33167 25491 4 890691555606 17409 26113 = true := by
  decide +kernel

private theorem partL575k15h15_73 : entry false policyL575k15h15 15 15 25491 9474 4 926569484316 17409 26113 = true := by
  decide +kernel

private theorem partL575k15h15_74 : entry false policyL575k15h15 15 15 9474 0 2 154622 17409 26113 = true := by
  decide +kernel

private theorem partL575k15h15_75 : entry false policyL575k15h15 15 15 40662 39512 4 722383 26113 34818 = true := by
  decide +kernel

private theorem partL575k15h15_76 : entry false policyL575k15h15 15 15 39512 37794 4 827649536084 26113 34818 = true := by
  decide +kernel

private theorem partL575k15h15_77 : entry false policyL575k15h15 15 15 37794 34393 4 835435522462 26113 34818 = true := by
  decide +kernel

private theorem partL575k15h15_78 : entry false policyL575k15h15 15 15 34393 27468 4 850949493296 26113 34818 = true := by
  decide +kernel

private theorem partL575k15h15_79 : entry false policyL575k15h15 15 15 27468 12945 4 882969421728 26113 34818 = true := by
  decide +kernel

private theorem partL575k15h15_80 : entry false policyL575k15h15 15 15 12945 0 2 1047019133472 26113 34818 = true := by
  decide +kernel

private theorem chainL575k15h15_67 : ChainAt false policyL575k15h15 15 15 40662 17409 34818 :=
  ChainAt.split (mid:=26113) (ChainAt.cons partL575k15h15_68 (ChainAt.cons partL575k15h15_69 (ChainAt.cons partL575k15h15_70 (ChainAt.cons partL575k15h15_71 (ChainAt.cons partL575k15h15_72 (ChainAt.cons partL575k15h15_73 (ChainAt.endAt partL575k15h15_74))))))) (ChainAt.cons partL575k15h15_75 (ChainAt.cons partL575k15h15_76 (ChainAt.cons partL575k15h15_77 (ChainAt.cons partL575k15h15_78 (ChainAt.cons partL575k15h15_79 (ChainAt.endAt partL575k15h15_80))))))

private theorem chainL575k15h15_66 : ChainAt false policyL575k15h15 15 15 40945 17409 34818 :=
  ChainAt.cons partL575k15h15_66 (chainL575k15h15_67)

private theorem chainL575k15h15_35 : ChainAt false policyL575k15h15 15 15 45212 0 34818 :=
  ChainAt.split (mid:=17409) (ChainAt.cons partL575k15h15_36 (ChainAt.cons partL575k15h15_37 (ChainAt.cons partL575k15h15_38 (ChainAt.cons partL575k15h15_39 (ChainAt.cons partL575k15h15_40 (chainL575k15h15_41)))))) (ChainAt.cons partL575k15h15_61 (ChainAt.cons partL575k15h15_62 (ChainAt.cons partL575k15h15_63 (ChainAt.cons partL575k15h15_64 (ChainAt.cons partL575k15h15_65 (chainL575k15h15_66))))))

private theorem partL575k15h15_81 : entry false policyL575k15h15 15 15 51803 49216 4 818235 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_82 : entry false policyL575k15h15 15 15 49216 47437 4 789919 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_83 : entry false policyL575k15h15 15 15 47437 46101 4 769781 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_84 : entry false policyL575k15h15 15 15 46101 45148 4 754265 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_85 : entry false policyL575k15h15 15 15 45148 44409 4 742979 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_86 : entry false policyL575k15h15 15 15 44409 43909 4 734093 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_87 : entry false policyL575k15h15 15 15 43909 43447 4 728013 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_88 : entry false policyL575k15h15 15 15 43447 43113 4 722345 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_89 : entry false policyL575k15h15 15 15 43113 42855 4 718217 34818 69636 = true := by
  decide +kernel

private theorem partL575k15h15_91 : entry false policyL575k15h15 15 15 42855 41487 4 715009 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_92 : entry false policyL575k15h15 15 15 41487 40439 4 697725 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_93 : entry false policyL575k15h15 15 15 40439 39644 4 684155 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_94 : entry false policyL575k15h15 15 15 39644 39041 4 673655 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_95 : entry false policyL575k15h15 15 15 39041 38483 4 665567 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_96 : entry false policyL575k15h15 15 15 38483 37788 4 798501456484 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_97 : entry false policyL575k15h15 15 15 37788 36395 4 801635450032 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_98 : entry false policyL575k15h15 15 15 36395 33609 4 807935436622 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_99 : entry false policyL575k15h15 15 15 33609 27922 4 820603407606 34818 52227 = true := by
  decide +kernel

private theorem partL575k15h15_100 : entry false policyL575k15h15 15 15 27922 15490 4 489148 34818 52227 = true := by
  decide +kernel

private theorem chainL575k15h15_101 : ChainAt false policyL575k15h15 15 15 15490 34818 52227 :=
  ChainAt.close (by decide +kernel : min 52227 (Maple.exteriorCost 15490) < 34818)

private theorem chainL575k15h15_93 : ChainAt false policyL575k15h15 15 15 40439 34818 52227 :=
  ChainAt.cons partL575k15h15_93 (ChainAt.cons partL575k15h15_94 (ChainAt.cons partL575k15h15_95 (ChainAt.cons partL575k15h15_96 (ChainAt.cons partL575k15h15_97 (ChainAt.cons partL575k15h15_98 (ChainAt.cons partL575k15h15_99 (ChainAt.cons partL575k15h15_100 (chainL575k15h15_101))))))))

private theorem partL575k15h15_102 : entry false policyL575k15h15 15 15 42855 40330 4 635957 52227 69636 = true := by
  decide +kernel

private theorem partL575k15h15_103 : entry false policyL575k15h15 15 15 40330 38241 4 596203 52227 69636 = true := by
  decide +kernel

private theorem partL575k15h15_104 : entry false policyL575k15h15 15 15 38241 35797 4 732431293110 52227 69636 = true := by
  decide +kernel

private theorem partL575k15h15_105 : entry false policyL575k15h15 15 15 35797 30667 4 743357258564 52227 69636 = true := by
  decide +kernel

private theorem partL575k15h15_106 : entry false policyL575k15h15 15 15 30667 17202 4 766511163900 52227 69636 = true := by
  decide +kernel

private theorem chainL575k15h15_107 : ChainAt false policyL575k15h15 15 15 17202 52227 69636 :=
  ChainAt.close (by decide +kernel : min 69636 (Maple.exteriorCost 17202) < 52227)

private theorem chainL575k15h15_104 : ChainAt false policyL575k15h15 15 15 38241 52227 69636 :=
  ChainAt.cons partL575k15h15_104 (ChainAt.cons partL575k15h15_105 (ChainAt.cons partL575k15h15_106 (chainL575k15h15_107)))

private theorem chainL575k15h15_90 : ChainAt false policyL575k15h15 15 15 42855 34818 69636 :=
  ChainAt.split (mid:=52227) (ChainAt.cons partL575k15h15_91 (ChainAt.cons partL575k15h15_92 (chainL575k15h15_93))) (ChainAt.cons partL575k15h15_102 (ChainAt.cons partL575k15h15_103 (chainL575k15h15_104)))

private theorem chainL575k15h15_28 : ChainAt false policyL575k15h15 15 15 51803 0 69636 :=
  ChainAt.split (mid:=34818) (ChainAt.cons partL575k15h15_29 (ChainAt.cons partL575k15h15_30 (ChainAt.cons partL575k15h15_31 (ChainAt.cons partL575k15h15_32 (ChainAt.cons partL575k15h15_33 (ChainAt.cons partL575k15h15_34 (chainL575k15h15_35))))))) (ChainAt.cons partL575k15h15_81 (ChainAt.cons partL575k15h15_82 (ChainAt.cons partL575k15h15_83 (ChainAt.cons partL575k15h15_84 (ChainAt.cons partL575k15h15_85 (ChainAt.cons partL575k15h15_86 (ChainAt.cons partL575k15h15_87 (ChainAt.cons partL575k15h15_88 (ChainAt.cons partL575k15h15_89 (chainL575k15h15_90))))))))))

private theorem chainL575k15h15_27 : ChainAt false policyL575k15h15 15 15 52030 0 69636 :=
  ChainAt.cons partL575k15h15_27 (chainL575k15h15_28)

private theorem partL575k15h15_108 : entry false policyL575k15h15 15 15 64787 59807 4 849113 69636 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_109 : entry false policyL575k15h15 15 15 59807 55329 4 790257 69636 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_110 : entry false policyL575k15h15 15 15 55329 51191 4 732337 69636 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_111 : entry false policyL575k15h15 15 15 51191 47193 4 673223 69636 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_112 : entry false policyL575k15h15 15 15 47193 43154 4 609043 69636 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_113 : entry false policyL575k15h15 15 15 43154 38653 4 533645 69636 1000000 = true := by
  decide +kernel

private theorem partL575k15h15_114 : entry false policyL575k15h15 15 15 38653 31700 5 426961 69636 1000000 = true := by
  decide +kernel

private theorem chainL575k15h15_115 : ChainAt false policyL575k15h15 15 15 31700 69636 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 31700) < 69636)

private theorem chainL575k15h15_19 : ChainAt false policyL575k15h15 15 15 64787 0 1000000 :=
  ChainAt.split (mid:=69636) (ChainAt.cons partL575k15h15_20 (ChainAt.cons partL575k15h15_21 (ChainAt.cons partL575k15h15_22 (ChainAt.cons partL575k15h15_23 (ChainAt.cons partL575k15h15_24 (ChainAt.cons partL575k15h15_25 (ChainAt.cons partL575k15h15_26 (chainL575k15h15_27)))))))) (ChainAt.cons partL575k15h15_108 (ChainAt.cons partL575k15h15_109 (ChainAt.cons partL575k15h15_110 (ChainAt.cons partL575k15h15_111 (ChainAt.cons partL575k15h15_112 (ChainAt.cons partL575k15h15_113 (ChainAt.cons partL575k15h15_114 (chainL575k15h15_115))))))))

private theorem chainL575k15h15_13 : ChainAt false policyL575k15h15 15 15 68518 0 1000000 :=
  ChainAt.cons partL575k15h15_13 (ChainAt.cons partL575k15h15_14 (ChainAt.cons partL575k15h15_15 (ChainAt.cons partL575k15h15_16 (ChainAt.cons partL575k15h15_17 (ChainAt.cons partL575k15h15_18 (chainL575k15h15_19))))))

private theorem coverL575k15h15 : Covers false policyL575k15h15 15 15 :=
  ChainAt.cons partL575k15h15_0 (ChainAt.cons partL575k15h15_1 (ChainAt.cons partL575k15h15_2 (ChainAt.cons partL575k15h15_3 (ChainAt.cons partL575k15h15_4 (ChainAt.cons partL575k15h15_5 (ChainAt.cons partL575k15h15_6 (ChainAt.cons partL575k15h15_7 (ChainAt.cons partL575k15h15_8 (ChainAt.cons partL575k15h15_9 (ChainAt.cons partL575k15h15_10 (ChainAt.cons partL575k15h15_11 (ChainAt.cons partL575k15h15_12 (chainL575k15h15_13)))))))))))))

theorem rangeL575k15h15 : Section 575 582 15 15 :=
  section_of (p:=9472) (u:=99766) (P:=33499) coverL575k15h15 tollL575k15h15 gainL575k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
