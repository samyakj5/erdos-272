module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 575 to 576, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL575k16h16 : Mid.Policy := ⟨575, 576, 8, 5, 9601, 101837, false⟩

private theorem gainL575k16h16 : WorstPoint.Gram.checkGain true 15 37939 575 2 = true := by
  decide +kernel

private theorem tollL575k16h16 : WorstPoint.crestToll policyL575k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL575k16h16_0 : entry false policyL575k16h16 16 16 254000 157567 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_1 : entry false policyL575k16h16 16 16 157567 137774 4 1591301 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_2 : entry false policyL575k16h16 16 16 137774 126138 4 1488229 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_3 : entry false policyL575k16h16 16 16 126138 119444 4 1424149 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_4 : entry false policyL575k16h16 16 16 119444 109225 4 1385939 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_5 : entry false policyL575k16h16 16 16 109225 100830 4 1325481 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_6 : entry false policyL575k16h16 16 16 100830 94756 4 1273661 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_7 : entry false policyL575k16h16 16 16 94756 90666 4 1234811 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_8 : entry false policyL575k16h16 16 16 90666 87599 4 1207943 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_9 : entry false policyL575k16h16 16 16 87599 85582 4 1187397 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_10 : entry false policyL575k16h16 16 16 85582 84185 4 1173689 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_11 : entry false policyL575k16h16 16 16 84185 82937 4 1164099 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_12 : entry false policyL575k16h16 16 16 82937 82110 4 1155463 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_13 : entry false policyL575k16h16 16 16 82110 81542 4 1149705 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_14 : entry false policyL575k16h16 16 16 81542 81186 4 1145735 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_15 : entry false policyL575k16h16 16 16 81186 80957 4 1143239 0 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_17 : entry false policyL575k16h16 16 16 80957 75676 4 1141629 0 88852 = true := by
  decide +kernel

private theorem partL575k16h16_18 : entry false policyL575k16h16 16 16 75676 72452 4 1103883 0 88852 = true := by
  decide +kernel

private theorem partL575k16h16_19 : entry false policyL575k16h16 16 16 72452 70659 4 1080189 0 88852 = true := by
  decide +kernel

private theorem partL575k16h16_20 : entry false policyL575k16h16 16 16 70659 69665 4 1066783 0 88852 = true := by
  decide +kernel

private theorem partL575k16h16_21 : entry false policyL575k16h16 16 16 69665 69076 4 1059277 0 88852 = true := by
  decide +kernel

private theorem partL575k16h16_22 : entry false policyL575k16h16 16 16 69076 68743 4 1054805 0 88852 = true := by
  decide +kernel

private theorem partL575k16h16_24 : entry false policyL575k16h16 16 16 68743 65912 4 1052267 0 44426 = true := by
  decide +kernel

private theorem partL575k16h16_25 : entry false policyL575k16h16 16 16 65912 64352 4 1030445 0 44426 = true := by
  decide +kernel

private theorem partL575k16h16_26 : entry false policyL575k16h16 16 16 64352 63440 4 1018219 0 44426 = true := by
  decide +kernel

private theorem partL575k16h16_27 : entry false policyL575k16h16 16 16 63440 62958 4 1011003 0 44426 = true := by
  decide +kernel

private theorem partL575k16h16_28 : entry false policyL575k16h16 16 16 62958 62704 4 1007169 0 44426 = true := by
  decide +kernel

private theorem partL575k16h16_30 : entry false policyL575k16h16 16 16 62704 61073 4 1005143 0 22213 = true := by
  decide +kernel

private theorem partL575k16h16_31 : entry false policyL575k16h16 16 16 61073 60111 4 992031 0 22213 = true := by
  decide +kernel

private theorem partL575k16h16_32 : entry false policyL575k16h16 16 16 60111 59534 4 984213 0 22213 = true := by
  decide +kernel

private theorem partL575k16h16_33 : entry false policyL575k16h16 16 16 59534 59239 4 979495 0 22213 = true := by
  decide +kernel

private theorem partL575k16h16_35 : entry false policyL575k16h16 16 16 59239 58306 4 977075 0 11106 = true := by
  decide +kernel

private theorem partL575k16h16_36 : entry false policyL575k16h16 16 16 58306 56677 4 843173812548 0 11106 = true := by
  decide +kernel

private theorem partL575k16h16_37 : entry false policyL575k16h16 16 16 56677 53960 4 850333806120 0 11106 = true := by
  decide +kernel

private theorem partL575k16h16_38 : entry false policyL575k16h16 16 16 53960 49417 4 862341795022 0 11106 = true := by
  decide +kernel

private theorem partL575k16h16_39 : entry false policyL575k16h16 16 16 49417 41670 4 882597775304 0 11106 = true := by
  decide +kernel

private theorem partL575k16h16_40 : entry false policyL575k16h16 16 16 41670 28325 4 917679737718 0 11106 = true := by
  decide +kernel

private theorem partL575k16h16_41 : entry false policyL575k16h16 16 16 28325 4451 4 979825656536 0 11106 = true := by
  decide +kernel

private theorem partL575k16h16_42 : entry false policyL575k16h16 16 16 4451 0 2 270374 0 11106 = true := by
  decide +kernel

private theorem chainL575k16h16_41 : ChainAt false policyL575k16h16 16 16 28325 0 11106 :=
  ChainAt.cons partL575k16h16_41 (ChainAt.endAt partL575k16h16_42)

private theorem partL575k16h16_43 : entry false policyL575k16h16 16 16 59239 58470 4 952799 11106 22213 = true := by
  decide +kernel

private theorem partL575k16h16_44 : entry false policyL575k16h16 16 16 58470 57296 4 799433745570 11106 22213 = true := by
  decide +kernel

private theorem partL575k16h16_45 : entry false policyL575k16h16 16 16 57296 55324 4 804551740428 11106 22213 = true := by
  decide +kernel

private theorem partL575k16h16_46 : entry false policyL575k16h16 16 16 55324 51988 4 813181731556 11106 22213 = true := by
  decide +kernel

private theorem partL575k16h16_47 : entry false policyL575k16h16 16 16 51988 46363 4 827873715832 11106 22213 = true := by
  decide +kernel

private theorem partL575k16h16_48 : entry false policyL575k16h16 16 16 46363 36860 4 852919687006 11106 22213 = true := by
  decide +kernel

private theorem partL575k16h16_49 : entry false policyL575k16h16 16 16 36860 20234 4 896051629872 11106 22213 = true := by
  decide +kernel

private theorem partL575k16h16_50 : entry false policyL575k16h16 16 16 20234 0 3 510892 11106 22213 = true := by
  decide +kernel

private theorem chainL575k16h16_49 : ChainAt false policyL575k16h16 16 16 36860 11106 22213 :=
  ChainAt.cons partL575k16h16_49 (ChainAt.endAt partL575k16h16_50)

private theorem chainL575k16h16_34 : ChainAt false policyL575k16h16 16 16 59239 0 22213 :=
  ChainAt.split (mid:=11106) (ChainAt.cons partL575k16h16_35 (ChainAt.cons partL575k16h16_36 (ChainAt.cons partL575k16h16_37 (ChainAt.cons partL575k16h16_38 (ChainAt.cons partL575k16h16_39 (ChainAt.cons partL575k16h16_40 (chainL575k16h16_41))))))) (ChainAt.cons partL575k16h16_43 (ChainAt.cons partL575k16h16_44 (ChainAt.cons partL575k16h16_45 (ChainAt.cons partL575k16h16_46 (ChainAt.cons partL575k16h16_47 (ChainAt.cons partL575k16h16_48 (chainL575k16h16_49)))))))

private theorem partL575k16h16_51 : entry false policyL575k16h16 16 16 62704 61387 4 957627 22213 44426 = true := by
  decide +kernel

private theorem partL575k16h16_52 : entry false policyL575k16h16 16 16 61387 60599 4 945971 22213 44426 = true := by
  decide +kernel

private theorem partL575k16h16_53 : entry false policyL575k16h16 16 16 60599 60112 4 938923 22213 44426 = true := by
  decide +kernel

private theorem partL575k16h16_54 : entry false policyL575k16h16 16 16 60112 59840 4 934539 22213 44426 = true := by
  decide +kernel

private theorem partL575k16h16_56 : entry false policyL575k16h16 16 16 59840 58877 4 932081 22213 33319 = true := by
  decide +kernel

private theorem partL575k16h16_57 : entry false policyL575k16h16 16 16 58877 58298 4 923325 22213 33319 = true := by
  decide +kernel

private theorem partL575k16h16_58 : entry false policyL575k16h16 16 16 58298 57386 4 757397675412 22213 33319 = true := by
  decide +kernel

private theorem partL575k16h16_59 : entry false policyL575k16h16 16 16 57386 55888 4 761345670934 22213 33319 = true := by
  decide +kernel

private theorem partL575k16h16_60 : entry false policyL575k16h16 16 16 55888 53317 4 767849663416 22213 33319 = true := by
  decide +kernel

private theorem partL575k16h16_61 : entry false policyL575k16h16 16 16 53317 49012 4 779063650006 22213 33319 = true := by
  decide +kernel

private theorem partL575k16h16_62 : entry false policyL575k16h16 16 16 49012 41719 4 797997625972 22213 33319 = true := by
  decide +kernel

private theorem partL575k16h16_63 : entry false policyL575k16h16 16 16 41719 29146 4 830535579736 22213 33319 = true := by
  decide +kernel

private theorem partL575k16h16_64 : entry false policyL575k16h16 16 16 29146 6521 4 888073475088 22213 33319 = true := by
  decide +kernel

private theorem chainL575k16h16_65 : ChainAt false policyL575k16h16 16 16 6521 22213 33319 :=
  ChainAt.close (by decide +kernel : min 33319 (Maple.exteriorCost 6521) < 22213)

private theorem chainL575k16h16_62 : ChainAt false policyL575k16h16 16 16 49012 22213 33319 :=
  ChainAt.cons partL575k16h16_62 (ChainAt.cons partL575k16h16_63 (ChainAt.cons partL575k16h16_64 (chainL575k16h16_65)))

private theorem partL575k16h16_66 : entry false policyL575k16h16 16 16 59840 58860 4 904013 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_67 : entry false policyL575k16h16 16 16 58860 58270 4 894559 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_68 : entry false policyL575k16h16 16 16 58270 57711 4 714979603790 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_69 : entry false policyL575k16h16 16 16 57711 56772 4 717381600710 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_70 : entry false policyL575k16h16 16 16 56772 55195 4 721423595462 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_71 : entry false policyL575k16h16 16 16 55195 52515 4 728231586420 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_72 : entry false policyL575k16h16 16 16 52515 47998 4 739859570354 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_73 : entry false policyL575k16h16 16 16 47998 40259 4 759627541010 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_74 : entry false policyL575k16h16 16 16 40259 26769 4 794003482238 33319 44426 = true := by
  decide +kernel

private theorem partL575k16h16_75 : entry false policyL575k16h16 16 16 26769 1973 4 855565333380 33319 44426 = true := by
  decide +kernel

private theorem chainL575k16h16_76 : ChainAt false policyL575k16h16 16 16 1973 33319 44426 :=
  ChainAt.close (by decide +kernel : min 44426 (Maple.exteriorCost 1973) < 33319)

private theorem chainL575k16h16_72 : ChainAt false policyL575k16h16 16 16 52515 33319 44426 :=
  ChainAt.cons partL575k16h16_72 (ChainAt.cons partL575k16h16_73 (ChainAt.cons partL575k16h16_74 (ChainAt.cons partL575k16h16_75 (chainL575k16h16_76))))

private theorem chainL575k16h16_55 : ChainAt false policyL575k16h16 16 16 59840 22213 44426 :=
  ChainAt.split (mid:=33319) (ChainAt.cons partL575k16h16_56 (ChainAt.cons partL575k16h16_57 (ChainAt.cons partL575k16h16_58 (ChainAt.cons partL575k16h16_59 (ChainAt.cons partL575k16h16_60 (ChainAt.cons partL575k16h16_61 (chainL575k16h16_62))))))) (ChainAt.cons partL575k16h16_66 (ChainAt.cons partL575k16h16_67 (ChainAt.cons partL575k16h16_68 (ChainAt.cons partL575k16h16_69 (ChainAt.cons partL575k16h16_70 (ChainAt.cons partL575k16h16_71 (chainL575k16h16_72)))))))

private theorem chainL575k16h16_29 : ChainAt false policyL575k16h16 16 16 62704 0 44426 :=
  ChainAt.split (mid:=22213) (ChainAt.cons partL575k16h16_30 (ChainAt.cons partL575k16h16_31 (ChainAt.cons partL575k16h16_32 (ChainAt.cons partL575k16h16_33 (chainL575k16h16_34))))) (ChainAt.cons partL575k16h16_51 (ChainAt.cons partL575k16h16_52 (ChainAt.cons partL575k16h16_53 (ChainAt.cons partL575k16h16_54 (chainL575k16h16_55)))))

private theorem chainL575k16h16_27 : ChainAt false policyL575k16h16 16 16 63440 0 44426 :=
  ChainAt.cons partL575k16h16_27 (ChainAt.cons partL575k16h16_28 (chainL575k16h16_29))

private theorem partL575k16h16_77 : entry false policyL575k16h16 16 16 68743 66445 4 959759 44426 88852 = true := by
  decide +kernel

private theorem partL575k16h16_78 : entry false policyL575k16h16 16 16 66445 65036 4 938299 44426 88852 = true := by
  decide +kernel

private theorem partL575k16h16_79 : entry false policyL575k16h16 16 16 65036 64184 4 924867 44426 88852 = true := by
  decide +kernel

private theorem partL575k16h16_80 : entry false policyL575k16h16 16 16 64184 63661 4 916639 44426 88852 = true := by
  decide +kernel

private theorem partL575k16h16_81 : entry false policyL575k16h16 16 16 63661 63354 4 911549 44426 88852 = true := by
  decide +kernel

private theorem partL575k16h16_83 : entry false policyL575k16h16 16 16 63354 61746 4 908545 44426 66639 = true := by
  decide +kernel

private theorem partL575k16h16_84 : entry false policyL575k16h16 16 16 61746 60774 4 892629 44426 66639 = true := by
  decide +kernel

private theorem partL575k16h16_85 : entry false policyL575k16h16 16 16 60774 60136 4 882851 44426 66639 = true := by
  decide +kernel

private theorem partL575k16h16_86 : entry false policyL575k16h16 16 16 60136 59774 4 876369 44426 66639 = true := by
  decide +kernel

private theorem partL575k16h16_88 : entry false policyL575k16h16 16 16 59774 58691 4 872665 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_89 : entry false policyL575k16h16 16 16 58691 58056 4 861483 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_90 : entry false policyL575k16h16 16 16 58056 57613 4 854849 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_91 : entry false policyL575k16h16 16 16 57613 56924 4 675471525656 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_92 : entry false policyL575k16h16 16 16 56924 55724 4 678417521292 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_93 : entry false policyL575k16h16 16 16 55724 53694 4 683557513530 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_94 : entry false policyL575k16h16 16 16 53694 50286 4 692287499904 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_95 : entry false policyL575k16h16 16 16 50286 44423 4 707037475464 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_96 : entry false policyL575k16h16 16 16 44423 34210 4 732691427760 44426 55532 = true := by
  decide +kernel

private theorem partL575k16h16_97 : entry false policyL575k16h16 16 16 34210 15703 4 778267317672 44426 55532 = true := by
  decide +kernel

private theorem chainL575k16h16_98 : ChainAt false policyL575k16h16 16 16 15703 44426 55532 :=
  ChainAt.close (by decide +kernel : min 55532 (Maple.exteriorCost 15703) < 44426)

private theorem chainL575k16h16_94 : ChainAt false policyL575k16h16 16 16 53694 44426 55532 :=
  ChainAt.cons partL575k16h16_94 (ChainAt.cons partL575k16h16_95 (ChainAt.cons partL575k16h16_96 (ChainAt.cons partL575k16h16_97 (chainL575k16h16_98))))

private theorem partL575k16h16_99 : entry false policyL575k16h16 16 16 59774 58460 4 838775 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_100 : entry false policyL575k16h16 16 16 58460 57652 4 824111 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_101 : entry false policyL575k16h16 16 16 57652 57101 4 814941 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_102 : entry false policyL575k16h16 16 16 57101 56239 4 635551444168 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_103 : entry false policyL575k16h16 16 16 56239 54760 4 639217437826 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_104 : entry false policyL575k16h16 16 16 54760 52256 4 645523426610 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_105 : entry false policyL575k16h16 16 16 52256 47981 4 656247406568 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_106 : entry false policyL575k16h16 16 16 47981 40516 4 674703368738 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_107 : entry false policyL575k16h16 16 16 40516 27086 4 707381287074 55532 66639 = true := by
  decide +kernel

private theorem partL575k16h16_108 : entry false policyL575k16h16 16 16 27086 0 3 812136964858 55532 66639 = true := by
  decide +kernel

private theorem chainL575k16h16_105 : ChainAt false policyL575k16h16 16 16 52256 55532 66639 :=
  ChainAt.cons partL575k16h16_105 (ChainAt.cons partL575k16h16_106 (ChainAt.cons partL575k16h16_107 (ChainAt.endAt partL575k16h16_108)))

private theorem chainL575k16h16_87 : ChainAt false policyL575k16h16 16 16 59774 44426 66639 :=
  ChainAt.split (mid:=55532) (ChainAt.cons partL575k16h16_88 (ChainAt.cons partL575k16h16_89 (ChainAt.cons partL575k16h16_90 (ChainAt.cons partL575k16h16_91 (ChainAt.cons partL575k16h16_92 (ChainAt.cons partL575k16h16_93 (chainL575k16h16_94))))))) (ChainAt.cons partL575k16h16_99 (ChainAt.cons partL575k16h16_100 (ChainAt.cons partL575k16h16_101 (ChainAt.cons partL575k16h16_102 (ChainAt.cons partL575k16h16_103 (ChainAt.cons partL575k16h16_104 (chainL575k16h16_105)))))))

private theorem partL575k16h16_109 : entry false policyL575k16h16 16 16 63354 61372 4 842705 66639 88852 = true := by
  decide +kernel

private theorem partL575k16h16_110 : entry false policyL575k16h16 16 16 61372 60048 4 819873 66639 88852 = true := by
  decide +kernel

private theorem partL575k16h16_111 : entry false policyL575k16h16 16 16 60048 59160 4 804187 66639 88852 = true := by
  decide +kernel

private theorem partL575k16h16_112 : entry false policyL575k16h16 16 16 59160 58608 4 793457 66639 88852 = true := by
  decide +kernel

private theorem partL575k16h16_113 : entry false policyL575k16h16 16 16 58608 58243 4 786697 66639 88852 = true := by
  decide +kernel

private theorem partL575k16h16_114 : entry false policyL575k16h16 16 16 58243 57928 4 782189 66639 88852 = true := by
  decide +kernel

private theorem partL575k16h16_116 : entry false policyL575k16h16 16 16 57928 56874 4 778271 66639 77745 = true := by
  decide +kernel

private theorem partL575k16h16_117 : entry false policyL575k16h16 16 16 56874 55926 4 594625359612 66639 77745 = true := by
  decide +kernel

private theorem partL575k16h16_118 : entry false policyL575k16h16 16 16 55926 54269 4 598631351428 66639 77745 = true := by
  decide +kernel

private theorem partL575k16h16_119 : entry false policyL575k16h16 16 16 54269 51450 4 605657336546 66639 77745 = true := by
  decide +kernel

private theorem partL575k16h16_120 : entry false policyL575k16h16 16 16 51450 46471 4 617671309302 66639 77745 = true := by
  decide +kernel

private theorem partL575k16h16_121 : entry false policyL575k16h16 16 16 46471 37664 4 639079253556 66639 77745 = true := by
  decide +kernel

private theorem partL575k16h16_122 : entry false policyL575k16h16 16 16 37664 20861 4 677565109776 66639 77745 = true := by
  decide +kernel

private theorem chainL575k16h16_123 : ChainAt false policyL575k16h16 16 16 20861 66639 77745 :=
  ChainAt.close (by decide +kernel : min 77745 (Maple.exteriorCost 20861) < 66639)

private theorem chainL575k16h16_120 : ChainAt false policyL575k16h16 16 16 51450 66639 77745 :=
  ChainAt.cons partL575k16h16_120 (ChainAt.cons partL575k16h16_121 (ChainAt.cons partL575k16h16_122 (chainL575k16h16_123)))

private theorem partL575k16h16_124 : entry false policyL575k16h16 16 16 57928 56301 4 732643 77745 88852 = true := by
  decide +kernel

private theorem partL575k16h16_125 : entry false policyL575k16h16 16 16 56301 54850 4 555365264850 77745 88852 = true := by
  decide +kernel

private theorem partL575k16h16_126 : entry false policyL575k16h16 16 16 54850 52294 4 561471249448 77745 88852 = true := by
  decide +kernel

private theorem partL575k16h16_127 : entry false policyL575k16h16 16 16 52294 47757 4 572277220072 77745 88852 = true := by
  decide +kernel

private theorem partL575k16h16_128 : entry false policyL575k16h16 16 16 47757 39447 4 591609158444 77745 88852 = true := by
  decide +kernel

private theorem partL575k16h16_129 : entry false policyL575k16h16 16 16 39447 20585 4 627548969222 77745 88852 = true := by
  decide +kernel

private theorem chainL575k16h16_130 : ChainAt false policyL575k16h16 16 16 20585 77745 88852 :=
  ChainAt.close (by decide +kernel : min 88852 (Maple.exteriorCost 20585) < 77745)

private theorem chainL575k16h16_128 : ChainAt false policyL575k16h16 16 16 47757 77745 88852 :=
  ChainAt.cons partL575k16h16_128 (ChainAt.cons partL575k16h16_129 (chainL575k16h16_130))

private theorem chainL575k16h16_115 : ChainAt false policyL575k16h16 16 16 57928 66639 88852 :=
  ChainAt.split (mid:=77745) (ChainAt.cons partL575k16h16_116 (ChainAt.cons partL575k16h16_117 (ChainAt.cons partL575k16h16_118 (ChainAt.cons partL575k16h16_119 (chainL575k16h16_120))))) (ChainAt.cons partL575k16h16_124 (ChainAt.cons partL575k16h16_125 (ChainAt.cons partL575k16h16_126 (ChainAt.cons partL575k16h16_127 (chainL575k16h16_128)))))

private theorem chainL575k16h16_82 : ChainAt false policyL575k16h16 16 16 63354 44426 88852 :=
  ChainAt.split (mid:=66639) (ChainAt.cons partL575k16h16_83 (ChainAt.cons partL575k16h16_84 (ChainAt.cons partL575k16h16_85 (ChainAt.cons partL575k16h16_86 (chainL575k16h16_87))))) (ChainAt.cons partL575k16h16_109 (ChainAt.cons partL575k16h16_110 (ChainAt.cons partL575k16h16_111 (ChainAt.cons partL575k16h16_112 (ChainAt.cons partL575k16h16_113 (ChainAt.cons partL575k16h16_114 (chainL575k16h16_115)))))))

private theorem chainL575k16h16_80 : ChainAt false policyL575k16h16 16 16 64184 44426 88852 :=
  ChainAt.cons partL575k16h16_80 (ChainAt.cons partL575k16h16_81 (chainL575k16h16_82))

private theorem chainL575k16h16_23 : ChainAt false policyL575k16h16 16 16 68743 0 88852 :=
  ChainAt.split (mid:=44426) (ChainAt.cons partL575k16h16_24 (ChainAt.cons partL575k16h16_25 (ChainAt.cons partL575k16h16_26 (chainL575k16h16_27)))) (ChainAt.cons partL575k16h16_77 (ChainAt.cons partL575k16h16_78 (ChainAt.cons partL575k16h16_79 (chainL575k16h16_80))))

private theorem partL575k16h16_131 : entry false policyL575k16h16 16 16 80957 76381 4 966121 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_132 : entry false policyL575k16h16 16 16 76381 72670 4 918005 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_133 : entry false policyL575k16h16 16 16 72670 69673 4 876545 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_134 : entry false policyL575k16h16 16 16 69673 67255 4 841163 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_135 : entry false policyL575k16h16 16 16 67255 65213 4 811171 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_136 : entry false policyL575k16h16 16 16 65213 63517 4 784681 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_137 : entry false policyL575k16h16 16 16 63517 62057 4 761763 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_138 : entry false policyL575k16h16 16 16 62057 60744 4 741283 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_139 : entry false policyL575k16h16 16 16 60744 59582 4 722203 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_140 : entry false policyL575k16h16 16 16 59582 58598 4 704737 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_141 : entry false policyL575k16h16 16 16 58598 57710 4 689479 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_142 : entry false policyL575k16h16 16 16 57710 56825 4 675303 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_143 : entry false policyL575k16h16 16 16 56825 55598 5 660761 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_144 : entry false policyL575k16h16 16 16 55598 53976 5 639835 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_145 : entry false policyL575k16h16 16 16 53976 51719 5 610609 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_146 : entry false policyL575k16h16 16 16 51719 48353 5 566271 88852 1000000 = true := by
  decide +kernel

private theorem partL575k16h16_147 : entry false policyL575k16h16 16 16 48353 40014 4 547381035858 88852 1000000 = true := by
  decide +kernel

private theorem chainL575k16h16_148 : ChainAt false policyL575k16h16 16 16 40014 88852 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 40014) < 88852)

private theorem chainL575k16h16_141 : ChainAt false policyL575k16h16 16 16 58598 88852 1000000 :=
  ChainAt.cons partL575k16h16_141 (ChainAt.cons partL575k16h16_142 (ChainAt.cons partL575k16h16_143 (ChainAt.cons partL575k16h16_144 (ChainAt.cons partL575k16h16_145 (ChainAt.cons partL575k16h16_146 (ChainAt.cons partL575k16h16_147 (chainL575k16h16_148)))))))

private theorem chainL575k16h16_16 : ChainAt false policyL575k16h16 16 16 80957 0 1000000 :=
  ChainAt.split (mid:=88852) (ChainAt.cons partL575k16h16_17 (ChainAt.cons partL575k16h16_18 (ChainAt.cons partL575k16h16_19 (ChainAt.cons partL575k16h16_20 (ChainAt.cons partL575k16h16_21 (ChainAt.cons partL575k16h16_22 (chainL575k16h16_23))))))) (ChainAt.cons partL575k16h16_131 (ChainAt.cons partL575k16h16_132 (ChainAt.cons partL575k16h16_133 (ChainAt.cons partL575k16h16_134 (ChainAt.cons partL575k16h16_135 (ChainAt.cons partL575k16h16_136 (ChainAt.cons partL575k16h16_137 (ChainAt.cons partL575k16h16_138 (ChainAt.cons partL575k16h16_139 (ChainAt.cons partL575k16h16_140 (chainL575k16h16_141)))))))))))

private theorem chainL575k16h16_13 : ChainAt false policyL575k16h16 16 16 82110 0 1000000 :=
  ChainAt.cons partL575k16h16_13 (ChainAt.cons partL575k16h16_14 (ChainAt.cons partL575k16h16_15 (chainL575k16h16_16)))

private theorem coverL575k16h16 : Covers false policyL575k16h16 16 16 :=
  ChainAt.cons partL575k16h16_0 (ChainAt.cons partL575k16h16_1 (ChainAt.cons partL575k16h16_2 (ChainAt.cons partL575k16h16_3 (ChainAt.cons partL575k16h16_4 (ChainAt.cons partL575k16h16_5 (ChainAt.cons partL575k16h16_6 (ChainAt.cons partL575k16h16_7 (ChainAt.cons partL575k16h16_8 (ChainAt.cons partL575k16h16_9 (ChainAt.cons partL575k16h16_10 (ChainAt.cons partL575k16h16_11 (ChainAt.cons partL575k16h16_12 (chainL575k16h16_13)))))))))))))

theorem rangeL575k16h16 : Section 575 576 16 16 :=
  section_of (p:=9601) (u:=101837) (P:=37939) coverL575k16h16 tollL575k16h16 gainL575k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
