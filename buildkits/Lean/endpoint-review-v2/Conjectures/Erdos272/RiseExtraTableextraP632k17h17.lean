module

public import Conjectures.Erdos272.RiseExtraForceChain

/-! Refined column bounds for boards 632 to 639, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
open Conjectures.Erdos272.ShortBound.RiseForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP632k17h17 : Mid.Policy := ⟨632, 639, 7, 4, 9745, 98103, false⟩

private theorem gainextraP632k17h17 : WorstPoint.Gram.checkGain false 17 36137 632 8 = true := by
  decide +kernel

private theorem tollextraP632k17h17 : WorstPoint.hitToll policyextraP632k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraP632k17h17_0 : entry false policyextraP632k17h17 17 17 254000 153087 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_1 : entry false policyextraP632k17h17 17 17 153087 127859 4 1568255 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_2 : entry false policyextraP632k17h17 17 17 127859 114281 4 1433497 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_3 : entry false policyextraP632k17h17 17 17 114281 99306 4 1355421 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_4 : entry false policyextraP632k17h17 17 17 99306 88935 4 1263717 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_5 : entry false policyextraP632k17h17 17 17 88935 82164 4 1196081 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_6 : entry false policyextraP632k17h17 17 17 82164 77657 4 1149773 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_7 : entry false policyextraP632k17h17 17 17 77657 74485 4 1117883 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_8 : entry false policyextraP632k17h17 17 17 74485 72468 4 1094879 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_9 : entry false policyextraP632k17h17 17 17 72468 71192 4 1079997 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_10 : entry false policyextraP632k17h17 17 17 71192 70385 4 1070475 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_11 : entry false policyextraP632k17h17 17 17 70385 69798 4 1064409 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_12 : entry false policyextraP632k17h17 17 17 69798 69453 4 1059975 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_13 : entry false policyextraP632k17h17 17 17 69453 69140 4 1057359 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_15 : entry false policyextraP632k17h17 17 17 69140 64912 4 1054981 0 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_16 : entry false policyextraP632k17h17 17 17 64912 62762 4 1022315 0 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_17 : entry false policyextraP632k17h17 17 17 62762 61609 4 1005295 0 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_18 : entry false policyextraP632k17h17 17 17 61609 60982 4 996049 0 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_19 : entry false policyextraP632k17h17 17 17 60982 60645 4 990983 0 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_21 : entry false policyextraP632k17h17 17 17 60645 58376 4 988251 0 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_22 : entry false policyextraP632k17h17 17 17 58376 57112 4 969647 0 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_23 : entry false policyextraP632k17h17 17 17 57112 56456 4 959127 0 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_24 : entry false policyextraP632k17h17 17 17 56456 56132 4 953621 0 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_26 : entry false policyextraP632k17h17 17 17 56132 54752 4 950889 0 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_27 : entry false policyextraP632k17h17 17 17 54752 53851 5 939167 0 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_28 : entry false policyextraP632k17h17 17 17 53851 53239 5 931435 0 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_29 : entry false policyextraP632k17h17 17 17 53239 52741 5 926145 0 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_30 : entry false policyextraP632k17h17 17 17 52741 52331 5 921819 0 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_31 : entry false policyextraP632k17h17 17 17 52331 52042 5 918241 0 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_33 : entry false policyextraP632k17h17 17 17 52042 51154 5 915711 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_34 : entry false policyextraP632k17h17 17 17 51154 50490 5 907893 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_35 : entry false policyextraP632k17h17 17 17 50490 49991 5 902001 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_36 : entry false policyextraP632k17h17 17 17 49991 49231 4 897548 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_37 : entry false policyextraP632k17h17 17 17 49231 47833 4 890724 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_38 : entry false policyextraP632k17h17 17 17 47833 45172 4 878032 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_39 : entry false policyextraP632k17h17 17 17 45172 40108 4 853350 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_40 : entry false policyextraP632k17h17 17 17 40108 30275 4 804280 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_41 : entry false policyextraP632k17h17 17 17 30275 10730 4 699190 0 9340 = true := by
  decide +kernel

private theorem partextraP632k17h17_42 : entry false policyextraP632k17h17 17 17 10730 0 2 417544 0 9340 = true := by
  decide +kernel

private theorem chainextraP632k17h17_41 : ChainAt false policyextraP632k17h17 17 17 30275 0 9340 :=
  ChainAt.cons partextraP632k17h17_41 (ChainAt.endAt partextraP632k17h17_42)

private theorem partextraP632k17h17_43 : entry false policyextraP632k17h17 17 17 52042 51028 5 892687 9340 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_44 : entry false policyextraP632k17h17 17 17 51028 50262 5 883321 9340 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_45 : entry false policyextraP632k17h17 17 17 50262 49463 4 876176 9340 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_46 : entry false policyextraP632k17h17 17 17 49463 47997 4 868662 9340 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_47 : entry false policyextraP632k17h17 17 17 47997 45212 4 854696 9340 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_48 : entry false policyextraP632k17h17 17 17 45212 39913 4 827500 9340 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_49 : entry false policyextraP632k17h17 17 17 39913 29653 4 773038 9340 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_50 : entry false policyextraP632k17h17 17 17 29653 9105 4 654398 9340 18681 = true := by
  decide +kernel

private theorem partextraP632k17h17_51 : entry false policyextraP632k17h17 17 17 9105 0 2 288918 9340 18681 = true := by
  decide +kernel

private theorem chainextraP632k17h17_32 : ChainAt false policyextraP632k17h17 17 17 52042 0 18681 :=
  ChainAt.split (mid:=9340) (ChainAt.cons partextraP632k17h17_33 (ChainAt.cons partextraP632k17h17_34 (ChainAt.cons partextraP632k17h17_35 (ChainAt.cons partextraP632k17h17_36 (ChainAt.cons partextraP632k17h17_37 (ChainAt.cons partextraP632k17h17_38 (ChainAt.cons partextraP632k17h17_39 (ChainAt.cons partextraP632k17h17_40 (chainextraP632k17h17_41))))))))) (ChainAt.cons partextraP632k17h17_43 (ChainAt.cons partextraP632k17h17_44 (ChainAt.cons partextraP632k17h17_45 (ChainAt.cons partextraP632k17h17_46 (ChainAt.cons partextraP632k17h17_47 (ChainAt.cons partextraP632k17h17_48 (ChainAt.cons partextraP632k17h17_49 (ChainAt.cons partextraP632k17h17_50 (ChainAt.endAt partextraP632k17h17_51)))))))))

private theorem chainextraP632k17h17_27 : ChainAt false policyextraP632k17h17 17 17 54752 0 18681 :=
  ChainAt.cons partextraP632k17h17_27 (ChainAt.cons partextraP632k17h17_28 (ChainAt.cons partextraP632k17h17_29 (ChainAt.cons partextraP632k17h17_30 (ChainAt.cons partextraP632k17h17_31 (chainextraP632k17h17_32)))))

private theorem partextraP632k17h17_52 : entry false policyextraP632k17h17 17 17 56132 54678 5 906623 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_53 : entry false policyextraP632k17h17 17 17 54678 53600 5 893087 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_54 : entry false policyextraP632k17h17 17 17 53600 52800 5 882911 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_55 : entry false policyextraP632k17h17 17 17 52800 52123 5 875279 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_56 : entry false policyextraP632k17h17 17 17 52123 51613 5 868765 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_57 : entry false policyextraP632k17h17 17 17 51613 51174 5 863823 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_58 : entry false policyextraP632k17h17 17 17 51174 50852 5 859547 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_59 : entry false policyextraP632k17h17 17 17 50852 50615 5 856395 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_60 : entry false policyextraP632k17h17 17 17 50615 50344 4 854066 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_61 : entry false policyextraP632k17h17 17 17 50344 49840 4 851398 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_62 : entry false policyextraP632k17h17 17 17 49840 48918 4 846410 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_63 : entry false policyextraP632k17h17 17 17 48918 47187 4 837204 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_64 : entry false policyextraP632k17h17 17 17 47187 43864 4 819626 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_65 : entry false policyextraP632k17h17 17 17 43864 37522 4 784722 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_66 : entry false policyextraP632k17h17 17 17 37522 25089 4 713096 18681 37362 = true := by
  decide +kernel

private theorem partextraP632k17h17_67 : entry false policyextraP632k17h17 17 17 25089 0 4 543924 18681 37362 = true := by
  decide +kernel

private theorem chainextraP632k17h17_53 : ChainAt false policyextraP632k17h17 17 17 54678 18681 37362 :=
  ChainAt.cons partextraP632k17h17_53 (ChainAt.cons partextraP632k17h17_54 (ChainAt.cons partextraP632k17h17_55 (ChainAt.cons partextraP632k17h17_56 (ChainAt.cons partextraP632k17h17_57 (ChainAt.cons partextraP632k17h17_58 (ChainAt.cons partextraP632k17h17_59 (ChainAt.cons partextraP632k17h17_60 (ChainAt.cons partextraP632k17h17_61 (ChainAt.cons partextraP632k17h17_62 (ChainAt.cons partextraP632k17h17_63 (ChainAt.cons partextraP632k17h17_64 (ChainAt.cons partextraP632k17h17_65 (ChainAt.cons partextraP632k17h17_66 (ChainAt.endAt partextraP632k17h17_67))))))))))))))

private theorem chainextraP632k17h17_25 : ChainAt false policyextraP632k17h17 17 17 56132 0 37362 :=
  ChainAt.split (mid:=18681) (ChainAt.cons partextraP632k17h17_26 (chainextraP632k17h17_27)) (ChainAt.cons partextraP632k17h17_52 (chainextraP632k17h17_53))

private theorem partextraP632k17h17_68 : entry false policyextraP632k17h17 17 17 60645 58689 4 900731 37362 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_69 : entry false policyextraP632k17h17 17 17 58689 57556 5 881487 37362 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_70 : entry false policyextraP632k17h17 17 17 57556 56575 5 870127 37362 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_71 : entry false policyextraP632k17h17 17 17 56575 55806 5 860159 37362 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_72 : entry false policyextraP632k17h17 17 17 55806 55207 5 852253 37362 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_73 : entry false policyextraP632k17h17 17 17 55207 54739 5 846041 37362 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_74 : entry false policyextraP632k17h17 17 17 54739 54394 5 841151 37362 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_75 : entry false policyextraP632k17h17 17 17 54394 54147 5 837525 37362 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_77 : entry false policyextraP632k17h17 17 17 54147 52573 5 834919 37362 56043 = true := by
  decide +kernel

private theorem partextraP632k17h17_78 : entry false policyextraP632k17h17 17 17 52573 51276 5 818099 37362 56043 = true := by
  decide +kernel

private theorem partextraP632k17h17_79 : entry false policyextraP632k17h17 17 17 51276 50211 5 803945 37362 56043 = true := by
  decide +kernel

private theorem partextraP632k17h17_80 : entry false policyextraP632k17h17 17 17 50211 48822 4 792112 37362 56043 = true := by
  decide +kernel

private theorem partextraP632k17h17_81 : entry false policyextraP632k17h17 17 17 48822 46157 4 776380 37362 56043 = true := by
  decide +kernel

private theorem partextraP632k17h17_82 : entry false policyextraP632k17h17 17 17 46157 41059 4 745158 37362 56043 = true := by
  decide +kernel

private theorem partextraP632k17h17_83 : entry false policyextraP632k17h17 17 17 41059 31084 4 680944 37362 56043 = true := by
  decide +kernel

private theorem partextraP632k17h17_84 : entry false policyextraP632k17h17 17 17 31084 10803 4 529624 37362 56043 = true := by
  decide +kernel

private theorem chainextraP632k17h17_85 : ChainAt false policyextraP632k17h17 17 17 10803 37362 56043 :=
  ChainAt.close (by decide +kernel : min 56043 (Maple.exteriorCost 10803) < 37362)

private theorem partextraP632k17h17_86 : entry false policyextraP632k17h17 17 17 54147 51453 5 771467 56043 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_87 : entry false policyextraP632k17h17 17 17 51453 49042 5 737757 56043 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_88 : entry false policyextraP632k17h17 17 17 49042 45467 4 705958 56043 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_89 : entry false policyextraP632k17h17 17 17 45467 38457 4 655372 56043 74724 = true := by
  decide +kernel

private theorem partextraP632k17h17_90 : entry false policyextraP632k17h17 17 17 38457 24235 4 538998 56043 74724 = true := by
  decide +kernel

private theorem chainextraP632k17h17_91 : ChainAt false policyextraP632k17h17 17 17 24235 56043 74724 :=
  ChainAt.close (by decide +kernel : min 74724 (Maple.exteriorCost 24235) < 56043)

private theorem chainextraP632k17h17_76 : ChainAt false policyextraP632k17h17 17 17 54147 37362 74724 :=
  ChainAt.split (mid:=56043) (ChainAt.cons partextraP632k17h17_77 (ChainAt.cons partextraP632k17h17_78 (ChainAt.cons partextraP632k17h17_79 (ChainAt.cons partextraP632k17h17_80 (ChainAt.cons partextraP632k17h17_81 (ChainAt.cons partextraP632k17h17_82 (ChainAt.cons partextraP632k17h17_83 (ChainAt.cons partextraP632k17h17_84 (chainextraP632k17h17_85))))))))) (ChainAt.cons partextraP632k17h17_86 (ChainAt.cons partextraP632k17h17_87 (ChainAt.cons partextraP632k17h17_88 (ChainAt.cons partextraP632k17h17_89 (ChainAt.cons partextraP632k17h17_90 (chainextraP632k17h17_91))))))

private theorem chainextraP632k17h17_74 : ChainAt false policyextraP632k17h17 17 17 54739 37362 74724 :=
  ChainAt.cons partextraP632k17h17_74 (ChainAt.cons partextraP632k17h17_75 (chainextraP632k17h17_76))

private theorem chainextraP632k17h17_20 : ChainAt false policyextraP632k17h17 17 17 60645 0 74724 :=
  ChainAt.split (mid:=37362) (ChainAt.cons partextraP632k17h17_21 (ChainAt.cons partextraP632k17h17_22 (ChainAt.cons partextraP632k17h17_23 (ChainAt.cons partextraP632k17h17_24 (chainextraP632k17h17_25))))) (ChainAt.cons partextraP632k17h17_68 (ChainAt.cons partextraP632k17h17_69 (ChainAt.cons partextraP632k17h17_70 (ChainAt.cons partextraP632k17h17_71 (ChainAt.cons partextraP632k17h17_72 (ChainAt.cons partextraP632k17h17_73 (chainextraP632k17h17_74)))))))

private theorem partextraP632k17h17_92 : entry false policyextraP632k17h17 17 17 69140 65056 4 881199 74724 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_93 : entry false policyextraP632k17h17 17 17 65056 62091 4 834881 74724 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_94 : entry false policyextraP632k17h17 17 17 62091 59478 5 799179 74724 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_95 : entry false policyextraP632k17h17 17 17 59478 56834 5 765993 74724 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_96 : entry false policyextraP632k17h17 17 17 56834 53896 5 730479 74724 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_97 : entry false policyextraP632k17h17 17 17 53896 50772 5 688261 74724 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_98 : entry false policyextraP632k17h17 17 17 50772 47039 5 639369 74724 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_99 : entry false policyextraP632k17h17 17 17 47039 39848 4 573560 74724 1000000 = true := by
  decide +kernel

private theorem partextraP632k17h17_100 : entry false policyextraP632k17h17 17 17 39848 23472 4 401870 74724 1000000 = true := by
  decide +kernel

private theorem chainextraP632k17h17_101 : ChainAt false policyextraP632k17h17 17 17 23472 74724 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23472) < 74724)

private theorem chainextraP632k17h17_14 : ChainAt false policyextraP632k17h17 17 17 69140 0 1000000 :=
  ChainAt.split (mid:=74724) (ChainAt.cons partextraP632k17h17_15 (ChainAt.cons partextraP632k17h17_16 (ChainAt.cons partextraP632k17h17_17 (ChainAt.cons partextraP632k17h17_18 (ChainAt.cons partextraP632k17h17_19 (chainextraP632k17h17_20)))))) (ChainAt.cons partextraP632k17h17_92 (ChainAt.cons partextraP632k17h17_93 (ChainAt.cons partextraP632k17h17_94 (ChainAt.cons partextraP632k17h17_95 (ChainAt.cons partextraP632k17h17_96 (ChainAt.cons partextraP632k17h17_97 (ChainAt.cons partextraP632k17h17_98 (ChainAt.cons partextraP632k17h17_99 (ChainAt.cons partextraP632k17h17_100 (chainextraP632k17h17_101))))))))))

private theorem chainextraP632k17h17_13 : ChainAt false policyextraP632k17h17 17 17 69453 0 1000000 :=
  ChainAt.cons partextraP632k17h17_13 (chainextraP632k17h17_14)

private theorem coverextraP632k17h17 : Covers false policyextraP632k17h17 17 17 :=
  ChainAt.cons partextraP632k17h17_0 (ChainAt.cons partextraP632k17h17_1 (ChainAt.cons partextraP632k17h17_2 (ChainAt.cons partextraP632k17h17_3 (ChainAt.cons partextraP632k17h17_4 (ChainAt.cons partextraP632k17h17_5 (ChainAt.cons partextraP632k17h17_6 (ChainAt.cons partextraP632k17h17_7 (ChainAt.cons partextraP632k17h17_8 (ChainAt.cons partextraP632k17h17_9 (ChainAt.cons partextraP632k17h17_10 (ChainAt.cons partextraP632k17h17_11 (ChainAt.cons partextraP632k17h17_12 (chainextraP632k17h17_13)))))))))))))

theorem rangeextraP632k17h17 : Section false 632 639 17 17 :=
  section_of (p:=9745) (u:=98103) (P:=36137) coverextraP632k17h17 tollextraP632k17h17 gainextraP632k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
