module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 583 to 589, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL583k16h16 : Mid.Policy := ⟨583, 589, 8, 5, 9582, 101111, false⟩

private theorem gainL583k16h16 : WorstPoint.Gram.checkGain true 15 37052 583 7 = true := by
  decide +kernel

private theorem tollL583k16h16 : WorstPoint.crestToll policyL583k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL583k16h16_0 : entry false policyL583k16h16 16 16 254000 156470 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_1 : entry false policyL583k16h16 16 16 156470 136335 3 1585763 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_2 : entry false policyL583k16h16 16 16 136335 124420 4 1480455 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_3 : entry false policyL583k16h16 16 16 124420 113279 4 1414441 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_4 : entry false policyL583k16h16 16 16 113279 103272 4 1349789 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_5 : entry false policyL583k16h16 16 16 103272 95996 4 1288951 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_6 : entry false policyL583k16h16 16 16 95996 90716 4 1242841 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_7 : entry false policyL583k16h16 16 16 90716 86816 4 1208275 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_8 : entry false policyL583k16h16 16 16 86816 84236 4 1182095 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_9 : entry false policyL583k16h16 16 16 84236 82452 4 1164449 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_10 : entry false policyL583k16h16 16 16 82452 80993 4 1152091 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_11 : entry false policyL583k16h16 16 16 80993 79923 4 1141883 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_12 : entry false policyL583k16h16 16 16 79923 79231 4 1134339 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_13 : entry false policyL583k16h16 16 16 79231 78791 4 1129433 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_14 : entry false policyL583k16h16 16 16 78791 78399 4 1126301 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_15 : entry false policyL583k16h16 16 16 78399 78132 4 1123505 0 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_17 : entry false policyL583k16h16 16 16 78132 72999 4 1121597 0 85431 = true := by
  decide +kernel

private theorem partL583k16h16_18 : entry false policyL583k16h16 16 16 72999 69908 4 1084245 0 85431 = true := by
  decide +kernel

private theorem partL583k16h16_19 : entry false policyL583k16h16 16 16 69908 68200 4 1061117 0 85431 = true := by
  decide +kernel

private theorem partL583k16h16_20 : entry false policyL583k16h16 16 16 68200 67223 4 1048117 0 85431 = true := by
  decide +kernel

private theorem partL583k16h16_21 : entry false policyL583k16h16 16 16 67223 66675 4 1040607 0 85431 = true := by
  decide +kernel

private theorem partL583k16h16_22 : entry false policyL583k16h16 16 16 66675 66373 4 1036373 0 85431 = true := by
  decide +kernel

private theorem partL583k16h16_24 : entry false policyL583k16h16 16 16 66373 63587 4 1034031 0 42715 = true := by
  decide +kernel

private theorem partL583k16h16_25 : entry false policyL583k16h16 16 16 63587 62078 4 1012171 0 42715 = true := by
  decide +kernel

private theorem partL583k16h16_26 : entry false policyL583k16h16 16 16 62078 61209 4 1000131 0 42715 = true := by
  decide +kernel

private theorem partL583k16h16_27 : entry false policyL583k16h16 16 16 61209 60730 4 993131 0 42715 = true := by
  decide +kernel

private theorem partL583k16h16_28 : entry false policyL583k16h16 16 16 60730 60431 4 989251 0 42715 = true := by
  decide +kernel

private theorem partL583k16h16_30 : entry false policyL583k16h16 16 16 60431 58876 4 986821 0 21357 = true := by
  decide +kernel

private theorem partL583k16h16_31 : entry false policyL583k16h16 16 16 58876 57986 4 974087 0 21357 = true := by
  decide +kernel

private theorem partL583k16h16_32 : entry false policyL583k16h16 16 16 57986 57466 4 966723 0 21357 = true := by
  decide +kernel

private theorem partL583k16h16_33 : entry false policyL583k16h16 16 16 57466 57167 4 962395 0 21357 = true := by
  decide +kernel

private theorem partL583k16h16_35 : entry false policyL583k16h16 16 16 57167 56221 4 959897 0 10678 = true := by
  decide +kernel

private theorem partL583k16h16_36 : entry false policyL583k16h16 16 16 56221 55160 4 852679804628 0 10678 = true := by
  decide +kernel

private theorem partL583k16h16_37 : entry false policyL583k16h16 16 16 55160 53328 4 857363800320 0 10678 = true := by
  decide +kernel

private theorem partL583k16h16_38 : entry false policyL583k16h16 16 16 53328 50223 4 865481792706 0 10678 = true := by
  decide +kernel

private theorem partL583k16h16_39 : entry false policyL583k16h16 16 16 50223 44870 4 879327779256 0 10678 = true := by
  decide +kernel

private theorem partL583k16h16_40 : entry false policyL583k16h16 16 16 44870 35672 4 903449754260 0 10678 = true := by
  decide +kernel

private theorem partL583k16h16_41 : entry false policyL583k16h16 16 16 35672 19345 4 945687704678 0 10678 = true := by
  decide +kernel

private theorem partL583k16h16_42 : entry false policyL583k16h16 16 16 19345 0 3 1070663630518 0 10678 = true := by
  decide +kernel

private theorem chainL583k16h16_41 : ChainAt false policyL583k16h16 16 16 35672 0 10678 :=
  ChainAt.cons partL583k16h16_41 (ChainAt.endAt partL583k16h16_42)

private theorem partL583k16h16_43 : entry false policyL583k16h16 16 16 57167 56339 4 935749 10678 21357 = true := by
  decide +kernel

private theorem partL583k16h16_44 : entry false policyL583k16h16 16 16 56339 55647 4 810725739170 10678 21357 = true := by
  decide +kernel

private theorem partL583k16h16_45 : entry false policyL583k16h16 16 16 55647 54465 4 813755736052 10678 21357 = true := by
  decide +kernel

private theorem partL583k16h16_46 : entry false policyL583k16h16 16 16 54465 52436 4 818947730646 10678 21357 = true := by
  decide +kernel

private theorem partL583k16h16_47 : entry false policyL583k16h16 16 16 52436 49036 4 827891721094 10678 21357 = true := by
  decide +kernel

private theorem partL583k16h16_48 : entry false policyL583k16h16 16 16 49036 43192 4 842979704270 10678 21357 = true := by
  decide +kernel

private theorem partL583k16h16_49 : entry false policyL583k16h16 16 16 43192 33070 4 869213672606 10678 21357 = true := by
  decide +kernel

private theorem partL583k16h16_50 : entry false policyL583k16h16 16 16 33070 14964 4 915597606910 10678 21357 = true := by
  decide +kernel

private theorem partL583k16h16_51 : entry false policyL583k16h16 16 16 14964 0 2 417876 10678 21357 = true := by
  decide +kernel

private theorem chainL583k16h16_49 : ChainAt false policyL583k16h16 16 16 43192 10678 21357 :=
  ChainAt.cons partL583k16h16_49 (ChainAt.cons partL583k16h16_50 (ChainAt.endAt partL583k16h16_51))

private theorem chainL583k16h16_34 : ChainAt false policyL583k16h16 16 16 57167 0 21357 :=
  ChainAt.split (mid:=10678) (ChainAt.cons partL583k16h16_35 (ChainAt.cons partL583k16h16_36 (ChainAt.cons partL583k16h16_37 (ChainAt.cons partL583k16h16_38 (ChainAt.cons partL583k16h16_39 (ChainAt.cons partL583k16h16_40 (chainL583k16h16_41))))))) (ChainAt.cons partL583k16h16_43 (ChainAt.cons partL583k16h16_44 (ChainAt.cons partL583k16h16_45 (ChainAt.cons partL583k16h16_46 (ChainAt.cons partL583k16h16_47 (ChainAt.cons partL583k16h16_48 (chainL583k16h16_49)))))))

private theorem partL583k16h16_52 : entry false policyL583k16h16 16 16 60431 59114 4 939459 21357 42715 = true := by
  decide +kernel

private theorem partL583k16h16_53 : entry false policyL583k16h16 16 16 59114 58324 4 927585 21357 42715 = true := by
  decide +kernel

private theorem partL583k16h16_54 : entry false policyL583k16h16 16 16 58324 57877 4 920385 21357 42715 = true := by
  decide +kernel

private theorem partL583k16h16_55 : entry false policyL583k16h16 16 16 57877 57599 4 916283 21357 42715 = true := by
  decide +kernel

private theorem partL583k16h16_57 : entry false policyL583k16h16 16 16 57599 56641 4 913723 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_58 : entry false policyL583k16h16 16 16 56641 56062 4 904843 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_59 : entry false policyL583k16h16 16 16 56062 55534 4 770717670148 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_60 : entry false policyL583k16h16 16 16 55534 54646 4 773017667482 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_61 : entry false policyL583k16h16 16 16 54646 53099 4 776889662938 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_62 : entry false policyL583k16h16 16 16 53099 50472 4 783653654834 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_63 : entry false policyL583k16h16 16 16 50472 45930 4 795199640498 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_64 : entry false policyL583k16h16 16 16 45930 38140 4 815335613788 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_65 : entry false policyL583k16h16 16 16 38140 24418 4 850409560868 21357 32036 = true := by
  decide +kernel

private theorem partL583k16h16_66 : entry false policyL583k16h16 16 16 24418 0 4 913953430982 21357 32036 = true := by
  decide +kernel

private theorem chainL583k16h16_63 : ChainAt false policyL583k16h16 16 16 50472 21357 32036 :=
  ChainAt.cons partL583k16h16_63 (ChainAt.cons partL583k16h16_64 (ChainAt.cons partL583k16h16_65 (ChainAt.endAt partL583k16h16_66)))

private theorem partL583k16h16_67 : entry false policyL583k16h16 16 16 57599 56591 4 885753 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_68 : entry false policyL583k16h16 16 16 56591 55960 4 875837 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_69 : entry false policyL583k16h16 16 16 55960 55587 4 869567 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_70 : entry false policyL583k16h16 16 16 55587 55037 4 731777597612 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_71 : entry false policyL583k16h16 16 16 55037 54088 4 734157594462 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_72 : entry false policyL583k16h16 16 16 54088 52473 4 738273588942 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_73 : entry false policyL583k16h16 16 16 52473 49725 4 745295579288 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_74 : entry false policyL583k16h16 16 16 49725 44933 4 757309562060 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_75 : entry false policyL583k16h16 16 16 44933 36619 4 778451529220 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_76 : entry false policyL583k16h16 16 16 36619 21792 4 815729460998 32036 42715 = true := by
  decide +kernel

private theorem partL583k16h16_77 : entry false policyL583k16h16 16 16 21792 0 3 378210 32036 42715 = true := by
  decide +kernel

private theorem chainL583k16h16_73 : ChainAt false policyL583k16h16 16 16 52473 32036 42715 :=
  ChainAt.cons partL583k16h16_73 (ChainAt.cons partL583k16h16_74 (ChainAt.cons partL583k16h16_75 (ChainAt.cons partL583k16h16_76 (ChainAt.endAt partL583k16h16_77))))

private theorem chainL583k16h16_56 : ChainAt false policyL583k16h16 16 16 57599 21357 42715 :=
  ChainAt.split (mid:=32036) (ChainAt.cons partL583k16h16_57 (ChainAt.cons partL583k16h16_58 (ChainAt.cons partL583k16h16_59 (ChainAt.cons partL583k16h16_60 (ChainAt.cons partL583k16h16_61 (ChainAt.cons partL583k16h16_62 (chainL583k16h16_63))))))) (ChainAt.cons partL583k16h16_67 (ChainAt.cons partL583k16h16_68 (ChainAt.cons partL583k16h16_69 (ChainAt.cons partL583k16h16_70 (ChainAt.cons partL583k16h16_71 (ChainAt.cons partL583k16h16_72 (chainL583k16h16_73)))))))

private theorem chainL583k16h16_29 : ChainAt false policyL583k16h16 16 16 60431 0 42715 :=
  ChainAt.split (mid:=21357) (ChainAt.cons partL583k16h16_30 (ChainAt.cons partL583k16h16_31 (ChainAt.cons partL583k16h16_32 (ChainAt.cons partL583k16h16_33 (chainL583k16h16_34))))) (ChainAt.cons partL583k16h16_52 (ChainAt.cons partL583k16h16_53 (ChainAt.cons partL583k16h16_54 (ChainAt.cons partL583k16h16_55 (chainL583k16h16_56)))))

private theorem chainL583k16h16_27 : ChainAt false policyL583k16h16 16 16 61209 0 42715 :=
  ChainAt.cons partL583k16h16_27 (ChainAt.cons partL583k16h16_28 (chainL583k16h16_29))

private theorem partL583k16h16_78 : entry false policyL583k16h16 16 16 66373 64079 4 941905 42715 85431 = true := by
  decide +kernel

private theorem partL583k16h16_79 : entry false policyL583k16h16 16 16 64079 62716 4 920111 42715 85431 = true := by
  decide +kernel

private theorem partL583k16h16_80 : entry false policyL583k16h16 16 16 62716 61813 4 906887 42715 85431 = true := by
  decide +kernel

private theorem partL583k16h16_81 : entry false policyL583k16h16 16 16 61813 61279 4 898007 42715 85431 = true := by
  decide +kernel

private theorem partL583k16h16_82 : entry false policyL583k16h16 16 16 61279 60978 4 892709 42715 85431 = true := by
  decide +kernel

private theorem partL583k16h16_83 : entry false policyL583k16h16 16 16 60978 60699 4 889709 42715 85431 = true := by
  decide +kernel

private theorem partL583k16h16_85 : entry false policyL583k16h16 16 16 60699 59190 4 886915 42715 64073 = true := by
  decide +kernel

private theorem partL583k16h16_86 : entry false policyL583k16h16 16 16 59190 58279 4 871641 42715 64073 = true := by
  decide +kernel

private theorem partL583k16h16_87 : entry false policyL583k16h16 16 16 58279 57720 4 862273 42715 64073 = true := by
  decide +kernel

private theorem partL583k16h16_88 : entry false policyL583k16h16 16 16 57720 57369 4 856469 42715 64073 = true := by
  decide +kernel

private theorem partL583k16h16_89 : entry false policyL583k16h16 16 16 57369 57142 4 852803 42715 64073 = true := by
  decide +kernel

private theorem partL583k16h16_91 : entry false policyL583k16h16 16 16 57142 56141 4 850421 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_92 : entry false policyL583k16h16 16 16 56141 55564 4 839831 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_93 : entry false policyL583k16h16 16 16 55564 55183 4 833659 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_94 : entry false policyL583k16h16 16 16 55183 54569 4 692725522278 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_95 : entry false policyL583k16h16 16 16 54569 53521 4 695367518256 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_96 : entry false policyL583k16h16 16 16 53521 51737 4 699887511264 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_97 : entry false policyL583k16h16 16 16 51737 48644 4 707605498948 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_98 : entry false policyL583k16h16 16 16 48644 43284 4 721065476250 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_99 : entry false policyL583k16h16 16 16 43284 33828 4 744627432000 42715 53394 = true := by
  decide +kernel

private theorem partL583k16h16_100 : entry false policyL583k16h16 16 16 33828 16495 4 786959330680 42715 53394 = true := by
  decide +kernel

private theorem chainL583k16h16_101 : ChainAt false policyL583k16h16 16 16 16495 42715 53394 :=
  ChainAt.close (by decide +kernel : min 53394 (Maple.exteriorCost 16495) < 42715)

private theorem chainL583k16h16_95 : ChainAt false policyL583k16h16 16 16 54569 42715 53394 :=
  ChainAt.cons partL583k16h16_95 (ChainAt.cons partL583k16h16_96 (ChainAt.cons partL583k16h16_97 (ChainAt.cons partL583k16h16_98 (ChainAt.cons partL583k16h16_99 (ChainAt.cons partL583k16h16_100 (chainL583k16h16_101))))))

private theorem partL583k16h16_102 : entry false policyL583k16h16 16 16 57142 55885 4 816363 53394 64073 = true := by
  decide +kernel

private theorem partL583k16h16_103 : entry false policyL583k16h16 16 16 55885 55110 4 801973 53394 64073 = true := by
  decide +kernel

private theorem partL583k16h16_104 : entry false policyL583k16h16 16 16 55110 54588 4 792951 53394 64073 = true := by
  decide +kernel

private theorem partL583k16h16_105 : entry false policyL583k16h16 16 16 54588 53711 4 654685441488 53394 64073 = true := by
  decide +kernel

private theorem partL583k16h16_106 : entry false policyL583k16h16 16 16 53711 52214 4 658443434794 53394 64073 = true := by
  decide +kernel

private theorem partL583k16h16_107 : entry false policyL583k16h16 16 16 52214 49590 4 664871422992 53394 64073 = true := by
  decide +kernel

private theorem partL583k16h16_108 : entry false policyL583k16h16 16 16 49590 45004 4 676195401060 53394 64073 = true := by
  decide +kernel

private theorem partL583k16h16_109 : entry false policyL583k16h16 16 16 45004 36872 4 696155358102 53394 64073 = true := by
  decide +kernel

private theorem partL583k16h16_110 : entry false policyL583k16h16 16 16 36872 21876 4 732095259770 53394 64073 = true := by
  decide +kernel

private theorem chainL583k16h16_111 : ChainAt false policyL583k16h16 16 16 21876 53394 64073 :=
  ChainAt.close (by decide +kernel : min 64073 (Maple.exteriorCost 21876) < 53394)

private theorem chainL583k16h16_106 : ChainAt false policyL583k16h16 16 16 53711 53394 64073 :=
  ChainAt.cons partL583k16h16_106 (ChainAt.cons partL583k16h16_107 (ChainAt.cons partL583k16h16_108 (ChainAt.cons partL583k16h16_109 (ChainAt.cons partL583k16h16_110 (chainL583k16h16_111)))))

private theorem chainL583k16h16_90 : ChainAt false policyL583k16h16 16 16 57142 42715 64073 :=
  ChainAt.split (mid:=53394) (ChainAt.cons partL583k16h16_91 (ChainAt.cons partL583k16h16_92 (ChainAt.cons partL583k16h16_93 (ChainAt.cons partL583k16h16_94 (chainL583k16h16_95))))) (ChainAt.cons partL583k16h16_102 (ChainAt.cons partL583k16h16_103 (ChainAt.cons partL583k16h16_104 (ChainAt.cons partL583k16h16_105 (chainL583k16h16_106)))))

private theorem partL583k16h16_112 : entry false policyL583k16h16 16 16 60699 58747 4 820875 64073 85431 = true := by
  decide +kernel

private theorem partL583k16h16_113 : entry false policyL583k16h16 16 16 58747 57476 4 797833 64073 85431 = true := by
  decide +kernel

private theorem partL583k16h16_114 : entry false policyL583k16h16 16 16 57476 56626 4 782391 64073 85431 = true := by
  decide +kernel

private theorem partL583k16h16_115 : entry false policyL583k16h16 16 16 56626 56035 4 771855 64073 85431 = true := by
  decide +kernel

private theorem partL583k16h16_116 : entry false policyL583k16h16 16 16 56035 55637 4 764427 64073 85431 = true := by
  decide +kernel

private theorem partL583k16h16_117 : entry false policyL583k16h16 16 16 55637 55325 4 759375 64073 85431 = true := by
  decide +kernel

private theorem partL583k16h16_118 : entry false policyL583k16h16 16 16 55325 55092 4 755387 64073 85431 = true := by
  decide +kernel

private theorem partL583k16h16_120 : entry false policyL583k16h16 16 16 55092 54132 4 752391 64073 74752 = true := by
  decide +kernel

private theorem partL583k16h16_121 : entry false policyL583k16h16 16 16 54132 52953 4 616237356128 64073 74752 = true := by
  decide +kernel

private theorem partL583k16h16_122 : entry false policyL583k16h16 16 16 52953 50914 4 621263345444 64073 74752 = true := by
  decide +kernel

private theorem partL583k16h16_123 : entry false policyL583k16h16 16 16 50914 47283 4 629985325964 64073 74752 = true := by
  decide +kernel

private theorem partL583k16h16_124 : entry false policyL583k16h16 16 16 47283 40808 4 645619287536 64073 74752 = true := by
  decide +kernel

private theorem partL583k16h16_125 : entry false policyL583k16h16 16 16 40808 28757 4 673831201424 64073 74752 = true := by
  decide +kernel

private theorem chainL583k16h16_126 : ChainAt false policyL583k16h16 16 16 28757 64073 74752 :=
  ChainAt.close (by decide +kernel : min 74752 (Maple.exteriorCost 28757) < 64073)

private theorem chainL583k16h16_122 : ChainAt false policyL583k16h16 16 16 52953 64073 74752 :=
  ChainAt.cons partL583k16h16_122 (ChainAt.cons partL583k16h16_123 (ChainAt.cons partL583k16h16_124 (ChainAt.cons partL583k16h16_125 (chainL583k16h16_126))))

private theorem partL583k16h16_127 : entry false policyL583k16h16 16 16 55092 53541 4 706015 74752 85431 = true := by
  decide +kernel

private theorem partL583k16h16_128 : entry false policyL583k16h16 16 16 53541 51788 4 578549261650 74752 85431 = true := by
  decide +kernel

private theorem partL583k16h16_129 : entry false policyL583k16h16 16 16 51788 48605 4 585989241938 74752 85431 = true := by
  decide +kernel

private theorem partL583k16h16_130 : entry false policyL583k16h16 16 16 48605 42765 4 599573202048 74752 85431 = true := by
  decide +kernel

private theorem partL583k16h16_131 : entry false policyL583k16h16 16 16 42765 31555 4 624757107278 74752 85431 = true := by
  decide +kernel

private theorem chainL583k16h16_132 : ChainAt false policyL583k16h16 16 16 31555 74752 85431 :=
  ChainAt.close (by decide +kernel : min 85431 (Maple.exteriorCost 31555) < 74752)

private theorem chainL583k16h16_129 : ChainAt false policyL583k16h16 16 16 51788 74752 85431 :=
  ChainAt.cons partL583k16h16_129 (ChainAt.cons partL583k16h16_130 (ChainAt.cons partL583k16h16_131 (chainL583k16h16_132)))

private theorem chainL583k16h16_119 : ChainAt false policyL583k16h16 16 16 55092 64073 85431 :=
  ChainAt.split (mid:=74752) (ChainAt.cons partL583k16h16_120 (ChainAt.cons partL583k16h16_121 (chainL583k16h16_122))) (ChainAt.cons partL583k16h16_127 (ChainAt.cons partL583k16h16_128 (chainL583k16h16_129)))

private theorem chainL583k16h16_84 : ChainAt false policyL583k16h16 16 16 60699 42715 85431 :=
  ChainAt.split (mid:=64073) (ChainAt.cons partL583k16h16_85 (ChainAt.cons partL583k16h16_86 (ChainAt.cons partL583k16h16_87 (ChainAt.cons partL583k16h16_88 (ChainAt.cons partL583k16h16_89 (chainL583k16h16_90)))))) (ChainAt.cons partL583k16h16_112 (ChainAt.cons partL583k16h16_113 (ChainAt.cons partL583k16h16_114 (ChainAt.cons partL583k16h16_115 (ChainAt.cons partL583k16h16_116 (ChainAt.cons partL583k16h16_117 (ChainAt.cons partL583k16h16_118 (chainL583k16h16_119))))))))

private theorem chainL583k16h16_81 : ChainAt false policyL583k16h16 16 16 61813 42715 85431 :=
  ChainAt.cons partL583k16h16_81 (ChainAt.cons partL583k16h16_82 (ChainAt.cons partL583k16h16_83 (chainL583k16h16_84)))

private theorem chainL583k16h16_23 : ChainAt false policyL583k16h16 16 16 66373 0 85431 :=
  ChainAt.split (mid:=42715) (ChainAt.cons partL583k16h16_24 (ChainAt.cons partL583k16h16_25 (ChainAt.cons partL583k16h16_26 (chainL583k16h16_27)))) (ChainAt.cons partL583k16h16_78 (ChainAt.cons partL583k16h16_79 (ChainAt.cons partL583k16h16_80 (chainL583k16h16_81))))

private theorem partL583k16h16_133 : entry false policyL583k16h16 16 16 78132 73622 4 946293 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_134 : entry false policyL583k16h16 16 16 73622 69966 4 898043 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_135 : entry false policyL583k16h16 16 16 69966 66968 4 856431 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_136 : entry false policyL583k16h16 16 16 66968 64574 4 820311 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_137 : entry false policyL583k16h16 16 16 64574 62554 4 789947 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_138 : entry false policyL583k16h16 16 16 62554 60798 4 763109 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_139 : entry false policyL583k16h16 16 16 60798 59226 4 738745 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_140 : entry false policyL583k16h16 16 16 59226 57871 4 716003 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_141 : entry false policyL583k16h16 16 16 57871 56714 4 695605 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_142 : entry false policyL583k16h16 16 16 56714 55566 4 677533 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_143 : entry false policyL583k16h16 16 16 55566 54216 5 658937 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_144 : entry false policyL583k16h16 16 16 54216 52372 5 636111 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_145 : entry false policyL583k16h16 16 16 52372 49830 5 602973 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_146 : entry false policyL583k16h16 16 16 49830 45940 5 552561 85431 1000000 = true := by
  decide +kernel

private theorem partL583k16h16_147 : entry false policyL583k16h16 16 16 45940 36762 4 570823029424 85431 1000000 = true := by
  decide +kernel

private theorem chainL583k16h16_148 : ChainAt false policyL583k16h16 16 16 36762 85431 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 36762) < 85431)

private theorem chainL583k16h16_143 : ChainAt false policyL583k16h16 16 16 55566 85431 1000000 :=
  ChainAt.cons partL583k16h16_143 (ChainAt.cons partL583k16h16_144 (ChainAt.cons partL583k16h16_145 (ChainAt.cons partL583k16h16_146 (ChainAt.cons partL583k16h16_147 (chainL583k16h16_148)))))

private theorem chainL583k16h16_16 : ChainAt false policyL583k16h16 16 16 78132 0 1000000 :=
  ChainAt.split (mid:=85431) (ChainAt.cons partL583k16h16_17 (ChainAt.cons partL583k16h16_18 (ChainAt.cons partL583k16h16_19 (ChainAt.cons partL583k16h16_20 (ChainAt.cons partL583k16h16_21 (ChainAt.cons partL583k16h16_22 (chainL583k16h16_23))))))) (ChainAt.cons partL583k16h16_133 (ChainAt.cons partL583k16h16_134 (ChainAt.cons partL583k16h16_135 (ChainAt.cons partL583k16h16_136 (ChainAt.cons partL583k16h16_137 (ChainAt.cons partL583k16h16_138 (ChainAt.cons partL583k16h16_139 (ChainAt.cons partL583k16h16_140 (ChainAt.cons partL583k16h16_141 (ChainAt.cons partL583k16h16_142 (chainL583k16h16_143)))))))))))

private theorem chainL583k16h16_13 : ChainAt false policyL583k16h16 16 16 79231 0 1000000 :=
  ChainAt.cons partL583k16h16_13 (ChainAt.cons partL583k16h16_14 (ChainAt.cons partL583k16h16_15 (chainL583k16h16_16)))

private theorem coverL583k16h16 : Covers false policyL583k16h16 16 16 :=
  ChainAt.cons partL583k16h16_0 (ChainAt.cons partL583k16h16_1 (ChainAt.cons partL583k16h16_2 (ChainAt.cons partL583k16h16_3 (ChainAt.cons partL583k16h16_4 (ChainAt.cons partL583k16h16_5 (ChainAt.cons partL583k16h16_6 (ChainAt.cons partL583k16h16_7 (ChainAt.cons partL583k16h16_8 (ChainAt.cons partL583k16h16_9 (ChainAt.cons partL583k16h16_10 (ChainAt.cons partL583k16h16_11 (ChainAt.cons partL583k16h16_12 (chainL583k16h16_13)))))))))))))

theorem rangeL583k16h16 : Section 583 589 16 16 :=
  section_of (p:=9582) (u:=101111) (P:=37052) coverL583k16h16 tollL583k16h16 gainL583k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
