module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 575 to 603, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP575k15h15 : Mid.Policy := ⟨575, 603, 8, 5, 9806, 96424, false⟩

private theorem gainP575k15h15 : WorstPoint.Gram.checkGain false 15 30345 575 29 = true := by
  decide +kernel

private theorem tollP575k15h15 : WorstPoint.crestToll policyP575k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP575k15h15_0 : entry false policyP575k15h15 15 15 254000 160299 3 999 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_1 : entry false policyP575k15h15 15 15 160299 131679 3 1605007 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_2 : entry false policyP575k15h15 15 15 131679 116873 3 1455017 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_3 : entry false policyP575k15h15 15 15 116873 102213 3 1370979 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_4 : entry false policyP575k15h15 15 15 102213 92655 3 1282343 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_5 : entry false policyP575k15h15 15 15 92655 86386 4 1221083 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_6 : entry false policyP575k15h15 15 15 86386 81290 4 1179171 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_7 : entry false policyP575k15h15 15 15 81290 77185 4 1143969 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_8 : entry false policyP575k15h15 15 15 77185 73828 4 1114799 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_9 : entry false policyP575k15h15 15 15 73828 71064 4 1090365 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_10 : entry false policyP575k15h15 15 15 71064 68818 4 1069825 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_11 : entry false policyP575k15h15 15 15 68818 66814 4 1052839 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_12 : entry false policyP575k15h15 15 15 66814 65229 4 1037449 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_13 : entry false policyP575k15h15 15 15 65229 63964 4 1025111 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_14 : entry false policyP575k15h15 15 15 63964 62953 4 1015157 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_15 : entry false policyP575k15h15 15 15 62953 62167 4 1007129 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_16 : entry false policyP575k15h15 15 15 62167 61585 4 1000845 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_17 : entry false policyP575k15h15 15 15 61585 61022 4 996165 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_18 : entry false policyP575k15h15 15 15 61022 60637 4 991617 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_19 : entry false policyP575k15h15 15 15 60637 60326 4 988495 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_20 : entry false policyP575k15h15 15 15 60326 59987 4 985967 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_21 : entry false policyP575k15h15 15 15 59987 59713 4 983201 0 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_23 : entry false policyP575k15h15 15 15 59713 55352 4 980961 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_24 : entry false policyP575k15h15 15 15 55352 52433 4 944593 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_25 : entry false policyP575k15h15 15 15 52433 50537 4 919443 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_26 : entry false policyP575k15h15 15 15 50537 49159 4 902729 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_27 : entry false policyP575k15h15 15 15 49159 48186 4 890385 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_28 : entry false policyP575k15h15 15 15 48186 47570 4 881565 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_29 : entry false policyP575k15h15 15 15 47570 47153 4 875933 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_30 : entry false policyP575k15h15 15 15 47153 46769 4 872101 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_31 : entry false policyP575k15h15 15 15 46769 46533 4 868557 0 63781 = true := by
  decide +kernel

private theorem partP575k15h15_33 : entry false policyP575k15h15 15 15 46533 44252 4 866373 0 31890 = true := by
  decide +kernel

private theorem partP575k15h15_34 : entry false policyP575k15h15 15 15 44252 42649 4 844959 0 31890 = true := by
  decide +kernel

private theorem partP575k15h15_35 : entry false policyP575k15h15 15 15 42649 41465 4 829577 0 31890 = true := by
  decide +kernel

private theorem partP575k15h15_36 : entry false policyP575k15h15 15 15 41465 40670 4 818031 0 31890 = true := by
  decide +kernel

private theorem partP575k15h15_37 : entry false policyP575k15h15 15 15 40670 40123 4 810185 0 31890 = true := by
  decide +kernel

private theorem partP575k15h15_38 : entry false policyP575k15h15 15 15 40123 39725 4 804741 0 31890 = true := by
  decide +kernel

private theorem partP575k15h15_39 : entry false policyP575k15h15 15 15 39725 39437 4 800757 0 31890 = true := by
  decide +kernel

private theorem partP575k15h15_40 : entry false policyP575k15h15 15 15 39437 39205 4 797863 0 31890 = true := by
  decide +kernel

private theorem partP575k15h15_42 : entry false policyP575k15h15 15 15 39205 37928 4 795523 0 15945 = true := by
  decide +kernel

private theorem partP575k15h15_43 : entry false policyP575k15h15 15 15 37928 37028 4 782517 0 15945 = true := by
  decide +kernel

private theorem partP575k15h15_44 : entry false policyP575k15h15 15 15 37028 36383 4 773219 0 15945 = true := by
  decide +kernel

private theorem partP575k15h15_45 : entry false policyP575k15h15 15 15 36383 35952 4 766485 0 15945 = true := by
  decide +kernel

private theorem partP575k15h15_46 : entry false policyP575k15h15 15 15 35952 35662 4 761953 0 15945 = true := by
  decide +kernel

private theorem partP575k15h15_47 : entry false policyP575k15h15 15 15 35662 35440 4 758887 0 15945 = true := by
  decide +kernel

private theorem partP575k15h15_49 : entry false policyP575k15h15 15 15 35440 34733 4 756533 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_50 : entry false policyP575k15h15 15 15 34733 34217 4 748983 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_51 : entry false policyP575k15h15 15 15 34217 33862 4 743425 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_52 : entry false policyP575k15h15 15 15 33862 33633 4 739577 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_53 : entry false policyP575k15h15 15 15 33633 33444 4 737085 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_54 : entry false policyP575k15h15 15 15 33444 33310 4 735021 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_55 : entry false policyP575k15h15 15 15 33310 33213 4 733553 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_56 : entry false policyP575k15h15 15 15 33213 33129 4 732489 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_57 : entry false policyP575k15h15 15 15 33129 33082 4 731567 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_58 : entry false policyP575k15h15 15 15 33082 33038 4 731051 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_59 : entry false policyP575k15h15 15 15 33038 33013 4 730567 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_60 : entry false policyP575k15h15 15 15 33013 33000 4 730291 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_61 : entry false policyP575k15h15 15 15 33000 32981 4 730149 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_62 : entry false policyP575k15h15 15 15 32981 32971 4 729939 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_63 : entry false policyP575k15h15 15 15 32971 32966 4 729829 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_64 : entry false policyP575k15h15 15 15 32966 32963 4 729773 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_65 : entry false policyP575k15h15 15 15 32963 32962 4 729741 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_66 : entry false policyP575k15h15 15 15 32962 32961 4 729729 0 7972 = true := by
  decide +kernel

private theorem partP575k15h15_68 : entry false policyP575k15h15 15 15 32961 31799 4 954145683862 0 3986 = true := by
  decide +kernel

private theorem partP575k15h15_69 : entry false policyP575k15h15 15 15 31799 29387 4 959581676382 0 3986 = true := by
  decide +kernel

private theorem partP575k15h15_70 : entry false policyP575k15h15 15 15 29387 24271 4 970923660138 0 3986 = true := by
  decide +kernel

private theorem partP575k15h15_71 : entry false policyP575k15h15 15 15 24271 13082 3 1042845669522 0 3986 = true := by
  decide +kernel

private theorem partP575k15h15_72 : entry false policyP575k15h15 15 15 13082 0 2 1149803610820 0 3986 = true := by
  decide +kernel

private theorem chainP575k15h15_69 : ChainAt false policyP575k15h15 15 15 31799 0 3986 :=
  ChainAt.cons partP575k15h15_69 (ChainAt.cons partP575k15h15_70 (ChainAt.cons partP575k15h15_71 (ChainAt.endAt partP575k15h15_72)))

private theorem partP575k15h15_73 : entry false policyP575k15h15 15 15 32961 31659 4 938361653798 3986 7972 = true := by
  decide +kernel

private theorem partP575k15h15_74 : entry false policyP575k15h15 15 15 31659 28922 4 944437644918 3986 7972 = true := by
  decide +kernel

private theorem partP575k15h15_75 : entry false policyP575k15h15 15 15 28922 23157 4 957277625210 3986 7972 = true := by
  decide +kernel

private theorem partP575k15h15_76 : entry false policyP575k15h15 15 15 23157 10299 3 1032261625712 3986 7972 = true := by
  decide +kernel

private theorem partP575k15h15_77 : entry false policyP575k15h15 15 15 10299 0 2 1148049524168 3986 7972 = true := by
  decide +kernel

private theorem chainP575k15h15_74 : ChainAt false policyP575k15h15 15 15 31659 3986 7972 :=
  ChainAt.cons partP575k15h15_74 (ChainAt.cons partP575k15h15_75 (ChainAt.cons partP575k15h15_76 (ChainAt.endAt partP575k15h15_77)))

private theorem chainP575k15h15_67 : ChainAt false policyP575k15h15 15 15 32961 0 7972 :=
  ChainAt.split (mid:=3986) (ChainAt.cons partP575k15h15_68 (chainP575k15h15_69)) (ChainAt.cons partP575k15h15_73 (chainP575k15h15_74))

private theorem chainP575k15h15_55 : ChainAt false policyP575k15h15 15 15 33310 0 7972 :=
  ChainAt.cons partP575k15h15_55 (ChainAt.cons partP575k15h15_56 (ChainAt.cons partP575k15h15_57 (ChainAt.cons partP575k15h15_58 (ChainAt.cons partP575k15h15_59 (ChainAt.cons partP575k15h15_60 (ChainAt.cons partP575k15h15_61 (ChainAt.cons partP575k15h15_62 (ChainAt.cons partP575k15h15_63 (ChainAt.cons partP575k15h15_64 (ChainAt.cons partP575k15h15_65 (ChainAt.cons partP575k15h15_66 (chainP575k15h15_67))))))))))))

private theorem partP575k15h15_78 : entry false policyP575k15h15 15 15 35440 34592 4 729047 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_79 : entry false policyP575k15h15 15 15 34592 33985 4 719421 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_80 : entry false policyP575k15h15 15 15 33985 33573 4 712449 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_81 : entry false policyP575k15h15 15 15 33573 33227 4 707675 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_82 : entry false policyP575k15h15 15 15 33227 32977 4 703641 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_83 : entry false policyP575k15h15 15 15 32977 32789 4 700713 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_84 : entry false policyP575k15h15 15 15 32789 32498 4 923413621912 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_85 : entry false policyP575k15h15 15 15 32498 31914 4 924765619828 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_86 : entry false policyP575k15h15 15 15 31914 30686 4 927483615594 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_87 : entry false policyP575k15h15 15 15 30686 28123 4 933211606464 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_88 : entry false policyP575k15h15 15 15 28123 22721 4 945229586330 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_89 : entry false policyP575k15h15 15 15 22721 10886 3 1018361585550 7972 15945 = true := by
  decide +kernel

private theorem partP575k15h15_90 : entry false policyP575k15h15 15 15 10886 0 2 352102 7972 15945 = true := by
  decide +kernel

private theorem chainP575k15h15_84 : ChainAt false policyP575k15h15 15 15 32789 7972 15945 :=
  ChainAt.cons partP575k15h15_84 (ChainAt.cons partP575k15h15_85 (ChainAt.cons partP575k15h15_86 (ChainAt.cons partP575k15h15_87 (ChainAt.cons partP575k15h15_88 (ChainAt.cons partP575k15h15_89 (ChainAt.endAt partP575k15h15_90))))))

private theorem chainP575k15h15_48 : ChainAt false policyP575k15h15 15 15 35440 0 15945 :=
  ChainAt.split (mid:=7972) (ChainAt.cons partP575k15h15_49 (ChainAt.cons partP575k15h15_50 (ChainAt.cons partP575k15h15_51 (ChainAt.cons partP575k15h15_52 (ChainAt.cons partP575k15h15_53 (ChainAt.cons partP575k15h15_54 (chainP575k15h15_55))))))) (ChainAt.cons partP575k15h15_78 (ChainAt.cons partP575k15h15_79 (ChainAt.cons partP575k15h15_80 (ChainAt.cons partP575k15h15_81 (ChainAt.cons partP575k15h15_82 (ChainAt.cons partP575k15h15_83 (chainP575k15h15_84)))))))

private theorem partP575k15h15_91 : entry false policyP575k15h15 15 15 39205 37706 4 743029 15945 31890 = true := by
  decide +kernel

private theorem partP575k15h15_92 : entry false policyP575k15h15 15 15 37706 36573 4 725875 15945 31890 = true := by
  decide +kernel

private theorem partP575k15h15_93 : entry false policyP575k15h15 15 15 36573 35749 4 712621 15945 31890 = true := by
  decide +kernel

private theorem partP575k15h15_94 : entry false policyP575k15h15 15 15 35749 35146 4 702815 15945 31890 = true := by
  decide +kernel

private theorem partP575k15h15_95 : entry false policyP575k15h15 15 15 35146 34699 4 695549 15945 31890 = true := by
  decide +kernel

private theorem partP575k15h15_96 : entry false policyP575k15h15 15 15 34699 34366 4 690109 15945 31890 = true := by
  decide +kernel

private theorem partP575k15h15_97 : entry false policyP575k15h15 15 15 34366 34137 4 686027 15945 31890 = true := by
  decide +kernel

private theorem partP575k15h15_99 : entry false policyP575k15h15 15 15 34137 33384 4 683205 15945 23917 = true := by
  decide +kernel

private theorem partP575k15h15_100 : entry false policyP575k15h15 15 15 33384 32782 4 673839 15945 23917 = true := by
  decide +kernel

private theorem partP575k15h15_101 : entry false policyP575k15h15 15 15 32782 32202 4 892049558296 15945 23917 = true := by
  decide +kernel

private theorem partP575k15h15_102 : entry false policyP575k15h15 15 15 32202 30994 4 894731553580 15945 23917 = true := by
  decide +kernel

private theorem partP575k15h15_103 : entry false policyP575k15h15 15 15 30994 28434 4 900327543478 15945 23917 = true := by
  decide +kernel

private theorem partP575k15h15_104 : entry false policyP575k15h15 15 15 28434 23011 4 912249520712 15945 23917 = true := by
  decide +kernel

private theorem partP575k15h15_105 : entry false policyP575k15h15 15 15 23011 11155 3 984961511922 15945 23917 = true := by
  decide +kernel

private theorem partP575k15h15_106 : entry false policyP575k15h15 15 15 11155 0 2 263298 15945 23917 = true := by
  decide +kernel

private theorem chainP575k15h15_104 : ChainAt false policyP575k15h15 15 15 28434 15945 23917 :=
  ChainAt.cons partP575k15h15_104 (ChainAt.cons partP575k15h15_105 (ChainAt.endAt partP575k15h15_106))

private theorem partP575k15h15_107 : entry false policyP575k15h15 15 15 34137 32972 4 648961 23917 31890 = true := by
  decide +kernel

private theorem partP575k15h15_108 : entry false policyP575k15h15 15 15 32972 32073 4 633157 23917 31890 = true := by
  decide +kernel

private theorem partP575k15h15_109 : entry false policyP575k15h15 15 15 32073 30344 4 864055484714 23917 31890 = true := by
  decide +kernel

private theorem partP575k15h15_110 : entry false policyP575k15h15 15 15 30344 26648 4 872027467848 23917 31890 = true := by
  decide +kernel

private theorem partP575k15h15_111 : entry false policyP575k15h15 15 15 26648 18678 4 889195427694 23917 31890 = true := by
  decide +kernel

private theorem partP575k15h15_112 : entry false policyP575k15h15 15 15 18678 0 3 382706 23917 31890 = true := by
  decide +kernel

private theorem chainP575k15h15_98 : ChainAt false policyP575k15h15 15 15 34137 15945 31890 :=
  ChainAt.split (mid:=23917) (ChainAt.cons partP575k15h15_99 (ChainAt.cons partP575k15h15_100 (ChainAt.cons partP575k15h15_101 (ChainAt.cons partP575k15h15_102 (ChainAt.cons partP575k15h15_103 (chainP575k15h15_104)))))) (ChainAt.cons partP575k15h15_107 (ChainAt.cons partP575k15h15_108 (ChainAt.cons partP575k15h15_109 (ChainAt.cons partP575k15h15_110 (ChainAt.cons partP575k15h15_111 (ChainAt.endAt partP575k15h15_112))))))

private theorem chainP575k15h15_41 : ChainAt false policyP575k15h15 15 15 39205 0 31890 :=
  ChainAt.split (mid:=15945) (ChainAt.cons partP575k15h15_42 (ChainAt.cons partP575k15h15_43 (ChainAt.cons partP575k15h15_44 (ChainAt.cons partP575k15h15_45 (ChainAt.cons partP575k15h15_46 (ChainAt.cons partP575k15h15_47 (chainP575k15h15_48))))))) (ChainAt.cons partP575k15h15_91 (ChainAt.cons partP575k15h15_92 (ChainAt.cons partP575k15h15_93 (ChainAt.cons partP575k15h15_94 (ChainAt.cons partP575k15h15_95 (ChainAt.cons partP575k15h15_96 (ChainAt.cons partP575k15h15_97 (chainP575k15h15_98))))))))

private theorem partP575k15h15_113 : entry false policyP575k15h15 15 15 46533 43909 4 769771 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_114 : entry false policyP575k15h15 15 15 43909 41980 4 739223 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_115 : entry false policyP575k15h15 15 15 41980 40445 4 715851 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_116 : entry false policyP575k15h15 15 15 40445 39264 4 696631 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_117 : entry false policyP575k15h15 15 15 39264 38345 4 681435 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_118 : entry false policyP575k15h15 15 15 38345 37661 4 669345 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_119 : entry false policyP575k15h15 15 15 37661 36967 4 660187 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_120 : entry false policyP575k15h15 15 15 36967 36418 4 650747 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_121 : entry false policyP575k15h15 15 15 36418 35966 4 643171 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_122 : entry false policyP575k15h15 15 15 35966 35646 4 636857 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_123 : entry false policyP575k15h15 15 15 35646 35369 4 632345 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_124 : entry false policyP575k15h15 15 15 35369 35139 4 628409 31890 63781 = true := by
  decide +kernel

private theorem partP575k15h15_126 : entry false policyP575k15h15 15 15 35139 33825 4 625119 31890 47835 = true := by
  decide +kernel

private theorem partP575k15h15_127 : entry false policyP575k15h15 15 15 33825 32824 4 605945 31890 47835 = true := by
  decide +kernel

private theorem partP575k15h15_128 : entry false policyP575k15h15 15 15 32824 32003 4 590869 31890 47835 = true := by
  decide +kernel

private theorem partP575k15h15_129 : entry false policyP575k15h15 15 15 32003 31361 4 578169 31890 47835 = true := by
  decide +kernel

private theorem partP575k15h15_130 : entry false policyP575k15h15 15 15 31361 30805 4 568015 31890 47835 = true := by
  decide +kernel

private theorem partP575k15h15_131 : entry false policyP575k15h15 15 15 30805 29871 4 838725397774 31890 47835 = true := by
  decide +kernel

private theorem partP575k15h15_132 : entry false policyP575k15h15 15 15 29871 27873 4 843017386630 31890 47835 = true := by
  decide +kernel

private theorem partP575k15h15_133 : entry false policyP575k15h15 15 15 27873 23613 4 508784 31890 47835 = true := by
  decide +kernel

private theorem partP575k15h15_134 : entry false policyP575k15h15 15 15 23613 12375 4 423318 31890 47835 = true := by
  decide +kernel

private theorem chainP575k15h15_135 : ChainAt false policyP575k15h15 15 15 12375 31890 47835 :=
  ChainAt.close (by decide +kernel : min 47835 (Maple.exteriorCost 12375) < 31890)

private theorem partP575k15h15_136 : entry false policyP575k15h15 15 15 35139 32220 4 533575 47835 63781 = true := by
  decide +kernel

private theorem partP575k15h15_137 : entry false policyP575k15h15 15 15 32220 29513 4 476001 47835 63781 = true := by
  decide +kernel

private theorem partP575k15h15_138 : entry false policyP575k15h15 15 15 29513 23572 4 413316 47835 63781 = true := by
  decide +kernel

private theorem partP575k15h15_139 : entry false policyP575k15h15 15 15 23572 4439 4 809940969326 47835 63781 = true := by
  decide +kernel

private theorem chainP575k15h15_140 : ChainAt false policyP575k15h15 15 15 4439 47835 63781 :=
  ChainAt.close (by decide +kernel : min 63781 (Maple.exteriorCost 4439) < 47835)

private theorem chainP575k15h15_125 : ChainAt false policyP575k15h15 15 15 35139 31890 63781 :=
  ChainAt.split (mid:=47835) (ChainAt.cons partP575k15h15_126 (ChainAt.cons partP575k15h15_127 (ChainAt.cons partP575k15h15_128 (ChainAt.cons partP575k15h15_129 (ChainAt.cons partP575k15h15_130 (ChainAt.cons partP575k15h15_131 (ChainAt.cons partP575k15h15_132 (ChainAt.cons partP575k15h15_133 (ChainAt.cons partP575k15h15_134 (chainP575k15h15_135)))))))))) (ChainAt.cons partP575k15h15_136 (ChainAt.cons partP575k15h15_137 (ChainAt.cons partP575k15h15_138 (ChainAt.cons partP575k15h15_139 (chainP575k15h15_140)))))

private theorem chainP575k15h15_121 : ChainAt false policyP575k15h15 15 15 36418 31890 63781 :=
  ChainAt.cons partP575k15h15_121 (ChainAt.cons partP575k15h15_122 (ChainAt.cons partP575k15h15_123 (ChainAt.cons partP575k15h15_124 (chainP575k15h15_125))))

private theorem chainP575k15h15_32 : ChainAt false policyP575k15h15 15 15 46533 0 63781 :=
  ChainAt.split (mid:=31890) (ChainAt.cons partP575k15h15_33 (ChainAt.cons partP575k15h15_34 (ChainAt.cons partP575k15h15_35 (ChainAt.cons partP575k15h15_36 (ChainAt.cons partP575k15h15_37 (ChainAt.cons partP575k15h15_38 (ChainAt.cons partP575k15h15_39 (ChainAt.cons partP575k15h15_40 (chainP575k15h15_41))))))))) (ChainAt.cons partP575k15h15_113 (ChainAt.cons partP575k15h15_114 (ChainAt.cons partP575k15h15_115 (ChainAt.cons partP575k15h15_116 (ChainAt.cons partP575k15h15_117 (ChainAt.cons partP575k15h15_118 (ChainAt.cons partP575k15h15_119 (ChainAt.cons partP575k15h15_120 (chainP575k15h15_121)))))))))

private theorem chainP575k15h15_27 : ChainAt false policyP575k15h15 15 15 49159 0 63781 :=
  ChainAt.cons partP575k15h15_27 (ChainAt.cons partP575k15h15_28 (ChainAt.cons partP575k15h15_29 (ChainAt.cons partP575k15h15_30 (ChainAt.cons partP575k15h15_31 (chainP575k15h15_32)))))

private theorem partP575k15h15_141 : entry false policyP575k15h15 15 15 59713 54695 4 810361 63781 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_142 : entry false policyP575k15h15 15 15 54695 50025 4 748443 63781 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_143 : entry false policyP575k15h15 15 15 50025 45467 4 684629 63781 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_144 : entry false policyP575k15h15 15 15 45467 40832 4 614289 63781 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_145 : entry false policyP575k15h15 15 15 40832 35699 4 530243 63781 1000000 = true := by
  decide +kernel

private theorem partP575k15h15_146 : entry false policyP575k15h15 15 15 35699 28900 5 408937 63781 1000000 = true := by
  decide +kernel

private theorem chainP575k15h15_147 : ChainAt false policyP575k15h15 15 15 28900 63781 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 28900) < 63781)

private theorem chainP575k15h15_145 : ChainAt false policyP575k15h15 15 15 40832 63781 1000000 :=
  ChainAt.cons partP575k15h15_145 (ChainAt.cons partP575k15h15_146 (chainP575k15h15_147))

private theorem chainP575k15h15_22 : ChainAt false policyP575k15h15 15 15 59713 0 1000000 :=
  ChainAt.split (mid:=63781) (ChainAt.cons partP575k15h15_23 (ChainAt.cons partP575k15h15_24 (ChainAt.cons partP575k15h15_25 (ChainAt.cons partP575k15h15_26 (chainP575k15h15_27))))) (ChainAt.cons partP575k15h15_141 (ChainAt.cons partP575k15h15_142 (ChainAt.cons partP575k15h15_143 (ChainAt.cons partP575k15h15_144 (chainP575k15h15_145)))))

private theorem chainP575k15h15_13 : ChainAt false policyP575k15h15 15 15 65229 0 1000000 :=
  ChainAt.cons partP575k15h15_13 (ChainAt.cons partP575k15h15_14 (ChainAt.cons partP575k15h15_15 (ChainAt.cons partP575k15h15_16 (ChainAt.cons partP575k15h15_17 (ChainAt.cons partP575k15h15_18 (ChainAt.cons partP575k15h15_19 (ChainAt.cons partP575k15h15_20 (ChainAt.cons partP575k15h15_21 (chainP575k15h15_22)))))))))

private theorem coverP575k15h15 : Covers false policyP575k15h15 15 15 :=
  ChainAt.cons partP575k15h15_0 (ChainAt.cons partP575k15h15_1 (ChainAt.cons partP575k15h15_2 (ChainAt.cons partP575k15h15_3 (ChainAt.cons partP575k15h15_4 (ChainAt.cons partP575k15h15_5 (ChainAt.cons partP575k15h15_6 (ChainAt.cons partP575k15h15_7 (ChainAt.cons partP575k15h15_8 (ChainAt.cons partP575k15h15_9 (ChainAt.cons partP575k15h15_10 (ChainAt.cons partP575k15h15_11 (ChainAt.cons partP575k15h15_12 (chainP575k15h15_13)))))))))))))

theorem rangeP575k15h15 : Section false 575 603 15 15 :=
  section_of (p:=9806) (u:=96424) (P:=30345) coverP575k15h15 tollP575k15h15 gainP575k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
