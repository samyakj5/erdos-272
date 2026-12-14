module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 575 to 582, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP575k16h16 : Mid.Policy := ⟨575, 582, 8, 5, 9708, 97713, false⟩

private theorem gainP575k16h16 : WorstPoint.Gram.checkGain false 16 32468 575 8 = true := by
  decide +kernel

private theorem tollP575k16h16 : WorstPoint.crestToll policyP575k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP575k16h16_0 : entry false policyP575k16h16 16 16 254000 161815 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_1 : entry false policyP575k16h16 16 16 161815 135767 3 1612561 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_2 : entry false policyP575k16h16 16 16 135767 122697 4 1477375 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_3 : entry false policyP575k16h16 16 16 122697 109639 4 1404637 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_4 : entry false policyP575k16h16 16 16 109639 99116 4 1327983 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_5 : entry false policyP575k16h16 16 16 99116 91339 4 1262819 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_6 : entry false policyP575k16h16 16 16 91339 85823 4 1212405 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_7 : entry false policyP575k16h16 16 16 85823 82145 4 1175335 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_8 : entry false policyP575k16h16 16 16 82145 79320 4 1149949 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_9 : entry false policyP575k16h16 16 16 79320 77347 4 1130065 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_10 : entry false policyP575k16h16 16 16 77347 76012 4 1115965 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_11 : entry false policyP575k16h16 16 16 76012 75069 4 1106323 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_12 : entry false policyP575k16h16 16 16 75069 74166 4 1099461 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_13 : entry false policyP575k16h16 16 16 74166 73569 4 1092849 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_14 : entry false policyP575k16h16 16 16 73569 73166 4 1088457 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_15 : entry false policyP575k16h16 16 16 73166 72920 4 1085481 0 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_17 : entry false policyP575k16h16 16 16 72920 68196 4 1083661 0 79192 = true := by
  decide +kernel

private theorem partP575k16h16_18 : entry false policyP575k16h16 16 16 68196 65421 4 1048087 0 79192 = true := by
  decide +kernel

private theorem partP575k16h16_19 : entry false policyP575k16h16 16 16 65421 63892 4 1026613 0 79192 = true := by
  decide +kernel

private theorem partP575k16h16_20 : entry false policyP575k16h16 16 16 63892 63029 4 1014587 0 79192 = true := by
  decide +kernel

private theorem partP575k16h16_21 : entry false policyP575k16h16 16 16 63029 62531 4 1007735 0 79192 = true := by
  decide +kernel

private theorem partP575k16h16_22 : entry false policyP575k16h16 16 16 62531 62241 4 1003759 0 79192 = true := by
  decide +kernel

private theorem partP575k16h16_24 : entry false policyP575k16h16 16 16 62241 59697 4 1001437 0 39596 = true := by
  decide +kernel

private theorem partP575k16h16_25 : entry false policyP575k16h16 16 16 59697 58200 4 980831 0 39596 = true := by
  decide +kernel

private theorem partP575k16h16_26 : entry false policyP575k16h16 16 16 58200 57394 4 968499 0 39596 = true := by
  decide +kernel

private theorem partP575k16h16_27 : entry false policyP575k16h16 16 16 57394 56848 4 961793 0 39596 = true := by
  decide +kernel

private theorem partP575k16h16_28 : entry false policyP575k16h16 16 16 56848 56548 4 957225 0 39596 = true := by
  decide +kernel

private theorem partP575k16h16_30 : entry false policyP575k16h16 16 16 56548 55028 4 954705 0 19798 = true := by
  decide +kernel

private theorem partP575k16h16_31 : entry false policyP575k16h16 16 16 55028 54137 4 941833 0 19798 = true := by
  decide +kernel

private theorem partP575k16h16_32 : entry false policyP575k16h16 16 16 54137 53618 4 934207 0 19798 = true := by
  decide +kernel

private theorem partP575k16h16_33 : entry false policyP575k16h16 16 16 53618 53337 4 929735 0 19798 = true := by
  decide +kernel

private theorem partP575k16h16_35 : entry false policyP575k16h16 16 16 53337 52515 4 927305 0 9899 = true := by
  decide +kernel

private theorem partP575k16h16_36 : entry false policyP575k16h16 16 16 52515 51733 4 866855787012 0 9899 = true := by
  decide +kernel

private theorem partP575k16h16_37 : entry false policyP575k16h16 16 16 51733 50436 4 870335783640 0 9899 = true := by
  decide +kernel

private theorem partP575k16h16_38 : entry false policyP575k16h16 16 16 50436 48168 4 876119777948 0 9899 = true := by
  decide +kernel

private theorem partP575k16h16_39 : entry false policyP575k16h16 16 16 48168 44305 4 886281767680 0 9899 = true := by
  decide +kernel

private theorem partP575k16h16_40 : entry false policyP575k16h16 16 16 44305 37588 4 903725749186 0 9899 = true := by
  decide +kernel

private theorem partP575k16h16_41 : entry false policyP575k16h16 16 16 37588 25756 4 934475713490 0 9899 = true := by
  decide +kernel

private theorem partP575k16h16_42 : entry false policyP575k16h16 16 16 25756 4139 4 990009635466 0 9899 = true := by
  decide +kernel

private theorem partP575k16h16_43 : entry false policyP575k16h16 16 16 4139 0 2 260852 0 9899 = true := by
  decide +kernel

private theorem chainP575k16h16_41 : ChainAt false policyP575k16h16 16 16 37588 0 9899 :=
  ChainAt.cons partP575k16h16_41 (ChainAt.cons partP575k16h16_42 (ChainAt.endAt partP575k16h16_43))

private theorem partP575k16h16_44 : entry false policyP575k16h16 16 16 53337 52572 4 903419 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_45 : entry false policyP575k16h16 16 16 52572 52056 4 896437 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_46 : entry false policyP575k16h16 16 16 52056 51315 4 830365722060 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_47 : entry false policyP575k16h16 16 16 51315 50031 4 833643718484 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_48 : entry false policyP575k16h16 16 16 50031 47843 4 839337712172 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_49 : entry false policyP575k16h16 16 16 47843 44146 4 849083701058 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_50 : entry false policyP575k16h16 16 16 44146 37707 4 865671681150 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_51 : entry false policyP575k16h16 16 16 37707 26376 4 894941642480 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_52 : entry false policyP575k16h16 16 16 26376 5663 4 947675556830 9899 19798 = true := by
  decide +kernel

private theorem partP575k16h16_53 : entry false policyP575k16h16 16 16 5663 0 2 131974 9899 19798 = true := by
  decide +kernel

private theorem chainP575k16h16_50 : ChainAt false policyP575k16h16 16 16 44146 9899 19798 :=
  ChainAt.cons partP575k16h16_50 (ChainAt.cons partP575k16h16_51 (ChainAt.cons partP575k16h16_52 (ChainAt.endAt partP575k16h16_53)))

private theorem chainP575k16h16_34 : ChainAt false policyP575k16h16 16 16 53337 0 19798 :=
  ChainAt.split (mid:=9899) (ChainAt.cons partP575k16h16_35 (ChainAt.cons partP575k16h16_36 (ChainAt.cons partP575k16h16_37 (ChainAt.cons partP575k16h16_38 (ChainAt.cons partP575k16h16_39 (ChainAt.cons partP575k16h16_40 (chainP575k16h16_41))))))) (ChainAt.cons partP575k16h16_44 (ChainAt.cons partP575k16h16_45 (ChainAt.cons partP575k16h16_46 (ChainAt.cons partP575k16h16_47 (ChainAt.cons partP575k16h16_48 (ChainAt.cons partP575k16h16_49 (chainP575k16h16_50)))))))

private theorem partP575k16h16_54 : entry false policyP575k16h16 16 16 56548 55248 4 907951 19798 39596 = true := by
  decide +kernel

private theorem partP575k16h16_55 : entry false policyP575k16h16 16 16 55248 54416 4 895839 19798 39596 = true := by
  decide +kernel

private theorem partP575k16h16_56 : entry false policyP575k16h16 16 16 54416 53922 4 887999 19798 39596 = true := by
  decide +kernel

private theorem partP575k16h16_57 : entry false policyP575k16h16 16 16 53922 53658 4 883307 19798 39596 = true := by
  decide +kernel

private theorem partP575k16h16_59 : entry false policyP575k16h16 16 16 53658 52759 4 880791 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_60 : entry false policyP575k16h16 16 16 52759 52171 4 872161 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_61 : entry false policyP575k16h16 16 16 52171 51834 4 866467 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_62 : entry false policyP575k16h16 16 16 51834 51328 4 793007656190 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_63 : entry false policyP575k16h16 16 16 51328 50415 4 795233653466 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_64 : entry false policyP575k16h16 16 16 50415 48862 4 799253648476 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_65 : entry false policyP575k16h16 16 16 48862 46237 4 806113639774 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_66 : entry false policyP575k16h16 16 16 46237 41715 4 817767624402 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_67 : entry false policyP575k16h16 16 16 41715 33811 4 838023595708 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_68 : entry false policyP575k16h16 16 16 33811 19639 4 873993536906 19798 29697 = true := by
  decide +kernel

private theorem partP575k16h16_69 : entry false policyP575k16h16 16 16 19639 0 3 439854 19798 29697 = true := by
  decide +kernel

private theorem chainP575k16h16_65 : ChainAt false policyP575k16h16 16 16 48862 19798 29697 :=
  ChainAt.cons partP575k16h16_65 (ChainAt.cons partP575k16h16_66 (ChainAt.cons partP575k16h16_67 (ChainAt.cons partP575k16h16_68 (ChainAt.endAt partP575k16h16_69))))

private theorem partP575k16h16_70 : entry false policyP575k16h16 16 16 53658 52680 4 853147 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_71 : entry false policyP575k16h16 16 16 52680 52033 4 843183 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_72 : entry false policyP575k16h16 16 16 52033 51658 4 836521 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_73 : entry false policyP575k16h16 16 16 51658 51334 4 755635588266 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_74 : entry false policyP575k16h16 16 16 51334 50772 4 757051586308 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_75 : entry false policyP575k16h16 16 16 50772 49799 4 759509582876 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_76 : entry false policyP575k16h16 16 16 49799 48136 4 763771576832 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_77 : entry false policyP575k16h16 16 16 48136 45303 4 771081566192 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_78 : entry false policyP575k16h16 16 16 45303 40400 4 783601547076 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_79 : entry false policyP575k16h16 16 16 40400 31748 4 805479510530 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_80 : entry false policyP575k16h16 16 16 31748 16035 4 844753431030 29697 39596 = true := by
  decide +kernel

private theorem partP575k16h16_81 : entry false policyP575k16h16 16 16 16035 0 2 212944 29697 39596 = true := by
  decide +kernel

private theorem chainP575k16h16_76 : ChainAt false policyP575k16h16 16 16 49799 29697 39596 :=
  ChainAt.cons partP575k16h16_76 (ChainAt.cons partP575k16h16_77 (ChainAt.cons partP575k16h16_78 (ChainAt.cons partP575k16h16_79 (ChainAt.cons partP575k16h16_80 (ChainAt.endAt partP575k16h16_81)))))

private theorem chainP575k16h16_58 : ChainAt false policyP575k16h16 16 16 53658 19798 39596 :=
  ChainAt.split (mid:=29697) (ChainAt.cons partP575k16h16_59 (ChainAt.cons partP575k16h16_60 (ChainAt.cons partP575k16h16_61 (ChainAt.cons partP575k16h16_62 (ChainAt.cons partP575k16h16_63 (ChainAt.cons partP575k16h16_64 (chainP575k16h16_65))))))) (ChainAt.cons partP575k16h16_70 (ChainAt.cons partP575k16h16_71 (ChainAt.cons partP575k16h16_72 (ChainAt.cons partP575k16h16_73 (ChainAt.cons partP575k16h16_74 (ChainAt.cons partP575k16h16_75 (chainP575k16h16_76)))))))

private theorem chainP575k16h16_29 : ChainAt false policyP575k16h16 16 16 56548 0 39596 :=
  ChainAt.split (mid:=19798) (ChainAt.cons partP575k16h16_30 (ChainAt.cons partP575k16h16_31 (ChainAt.cons partP575k16h16_32 (ChainAt.cons partP575k16h16_33 (chainP575k16h16_34))))) (ChainAt.cons partP575k16h16_54 (ChainAt.cons partP575k16h16_55 (ChainAt.cons partP575k16h16_56 (ChainAt.cons partP575k16h16_57 (chainP575k16h16_58)))))

private theorem chainP575k16h16_27 : ChainAt false policyP575k16h16 16 16 57394 0 39596 :=
  ChainAt.cons partP575k16h16_27 (ChainAt.cons partP575k16h16_28 (chainP575k16h16_29))

private theorem partP575k16h16_82 : entry false policyP575k16h16 16 16 62241 59941 4 910569 39596 79192 = true := by
  decide +kernel

private theorem partP575k16h16_83 : entry false policyP575k16h16 16 16 59941 58519 4 888035 39596 79192 = true := by
  decide +kernel

private theorem partP575k16h16_84 : entry false policyP575k16h16 16 16 58519 57699 4 873783 39596 79192 = true := by
  decide +kernel

private theorem partP575k16h16_85 : entry false policyP575k16h16 16 16 57699 57122 4 865447 39596 79192 = true := by
  decide +kernel

private theorem partP575k16h16_86 : entry false policyP575k16h16 16 16 57122 56788 4 859527 39596 79192 = true := by
  decide +kernel

private theorem partP575k16h16_88 : entry false policyP575k16h16 16 16 56788 55280 4 856081 39596 59394 = true := by
  decide +kernel

private theorem partP575k16h16_89 : entry false policyP575k16h16 16 16 55280 54282 4 840321 39596 59394 = true := by
  decide +kernel

private theorem partP575k16h16_90 : entry false policyP575k16h16 16 16 54282 53675 4 829709 39596 59394 = true := by
  decide +kernel

private theorem partP575k16h16_91 : entry false policyP575k16h16 16 16 53675 53322 4 823179 39596 59394 = true := by
  decide +kernel

private theorem partP575k16h16_92 : entry false policyP575k16h16 16 16 53322 53090 4 819355 39596 59394 = true := by
  decide +kernel

private theorem partP575k16h16_94 : entry false policyP575k16h16 16 16 53090 52184 4 816831 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_95 : entry false policyP575k16h16 16 16 52184 51575 4 806891 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_96 : entry false policyP575k16h16 16 16 51575 51167 4 800133 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_97 : entry false policyP575k16h16 16 16 51167 50765 4 719813515380 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_98 : entry false policyP575k16h16 16 16 50765 50074 4 721561512602 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_99 : entry false policyP575k16h16 16 16 50074 48871 4 724569507762 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_100 : entry false policyP575k16h16 16 16 48871 46834 4 729817499134 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_101 : entry false policyP575k16h16 16 16 46834 43252 4 738737483894 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_102 : entry false policyP575k16h16 16 16 43252 37015 4 754531454918 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_103 : entry false policyP575k16h16 16 16 37015 25806 4 782365395862 39596 49495 = true := by
  decide +kernel

private theorem partP575k16h16_104 : entry false policyP575k16h16 16 16 25806 3742 4 402702 39596 49495 = true := by
  decide +kernel

private theorem chainP575k16h16_105 : ChainAt false policyP575k16h16 16 16 3742 39596 49495 :=
  ChainAt.close (by decide +kernel : min 49495 (Maple.exteriorCost 3742) < 39596)

private theorem chainP575k16h16_99 : ChainAt false policyP575k16h16 16 16 50074 39596 49495 :=
  ChainAt.cons partP575k16h16_99 (ChainAt.cons partP575k16h16_100 (ChainAt.cons partP575k16h16_101 (ChainAt.cons partP575k16h16_102 (ChainAt.cons partP575k16h16_103 (ChainAt.cons partP575k16h16_104 (chainP575k16h16_105))))))

private theorem partP575k16h16_106 : entry false policyP575k16h16 16 16 53090 51910 4 783149 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_107 : entry false policyP575k16h16 16 16 51910 51108 4 769135 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_108 : entry false policyP575k16h16 16 16 51108 50517 4 759439 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_109 : entry false policyP575k16h16 16 16 50517 49856 4 684845437046 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_110 : entry false policyP575k16h16 16 16 49856 48688 4 687707431716 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_111 : entry false policyP575k16h16 16 16 48688 46696 4 692773422048 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_112 : entry false policyP575k16h16 16 16 46696 43167 4 701445404756 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_113 : entry false policyP575k16h16 16 16 43167 36913 4 716911371236 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_114 : entry false policyP575k16h16 16 16 36913 25417 4 744645299304 49495 59394 = true := by
  decide +kernel

private theorem partP575k16h16_115 : entry false policyP575k16h16 16 16 25417 0 4 796783042500 49495 59394 = true := by
  decide +kernel

private theorem chainP575k16h16_111 : ChainAt false policyP575k16h16 16 16 48688 49495 59394 :=
  ChainAt.cons partP575k16h16_111 (ChainAt.cons partP575k16h16_112 (ChainAt.cons partP575k16h16_113 (ChainAt.cons partP575k16h16_114 (ChainAt.endAt partP575k16h16_115))))

private theorem chainP575k16h16_93 : ChainAt false policyP575k16h16 16 16 53090 39596 59394 :=
  ChainAt.split (mid:=49495) (ChainAt.cons partP575k16h16_94 (ChainAt.cons partP575k16h16_95 (ChainAt.cons partP575k16h16_96 (ChainAt.cons partP575k16h16_97 (ChainAt.cons partP575k16h16_98 (chainP575k16h16_99)))))) (ChainAt.cons partP575k16h16_106 (ChainAt.cons partP575k16h16_107 (ChainAt.cons partP575k16h16_108 (ChainAt.cons partP575k16h16_109 (ChainAt.cons partP575k16h16_110 (chainP575k16h16_111))))))

private theorem partP575k16h16_116 : entry false policyP575k16h16 16 16 56788 54772 4 791305 59394 79192 = true := by
  decide +kernel

private theorem partP575k16h16_117 : entry false policyP575k16h16 16 16 54772 53380 4 766745 59394 79192 = true := by
  decide +kernel

private theorem partP575k16h16_118 : entry false policyP575k16h16 16 16 53380 52465 4 749227 59394 79192 = true := by
  decide +kernel

private theorem partP575k16h16_119 : entry false policyP575k16h16 16 16 52465 51810 4 737441 59394 79192 = true := by
  decide +kernel

private theorem partP575k16h16_120 : entry false policyP575k16h16 16 16 51810 51378 4 728863 59394 79192 = true := by
  decide +kernel

private theorem partP575k16h16_121 : entry false policyP575k16h16 16 16 51378 51054 4 723139 59394 79192 = true := by
  decide +kernel

private theorem partP575k16h16_122 : entry false policyP575k16h16 16 16 51054 50737 4 718809 59394 79192 = true := by
  decide +kernel

private theorem partP575k16h16_123 : entry false policyP575k16h16 16 16 50737 50509 4 714543 59394 79192 = true := by
  decide +kernel

private theorem partP575k16h16_125 : entry false policyP575k16h16 16 16 50509 49668 4 711455 59394 69293 = true := by
  decide +kernel

private theorem partP575k16h16_126 : entry false policyP575k16h16 16 16 49668 48443 4 650891350810 59394 69293 = true := by
  decide +kernel

private theorem partP575k16h16_127 : entry false policyP575k16h16 16 16 48443 46298 4 656175338872 59394 69293 = true := by
  decide +kernel

private theorem partP575k16h16_128 : entry false policyP575k16h16 16 16 46298 42465 4 665463316652 59394 69293 = true := by
  decide +kernel

private theorem partP575k16h16_129 : entry false policyP575k16h16 16 16 42465 35489 4 682179271808 59394 69293 = true := by
  decide +kernel

private theorem partP575k16h16_130 : entry false policyP575k16h16 16 16 35489 22130 4 713001162076 59394 69293 = true := by
  decide +kernel

private theorem chainP575k16h16_131 : ChainAt false policyP575k16h16 16 16 22130 59394 69293 :=
  ChainAt.close (by decide +kernel : min 69293 (Maple.exteriorCost 22130) < 59394)

private theorem chainP575k16h16_127 : ChainAt false policyP575k16h16 16 16 48443 59394 69293 :=
  ChainAt.cons partP575k16h16_127 (ChainAt.cons partP575k16h16_128 (ChainAt.cons partP575k16h16_129 (ChainAt.cons partP575k16h16_130 (chainP575k16h16_131))))

private theorem partP575k16h16_132 : entry false policyP575k16h16 16 16 50509 48892 5 664597 69293 79192 = true := by
  decide +kernel

private theorem partP575k16h16_133 : entry false policyP575k16h16 16 16 48892 46958 4 616771255992 69293 79192 = true := by
  decide +kernel

private theorem partP575k16h16_134 : entry false policyP575k16h16 16 16 46958 43441 4 625085232144 69293 79192 = true := by
  decide +kernel

private theorem partP575k16h16_135 : entry false policyP575k16h16 16 16 43441 36818 4 640301182294 69293 79192 = true := by
  decide +kernel

private theorem partP575k16h16_136 : entry false policyP575k16h16 16 16 36818 22708 4 669299043666 69293 79192 = true := by
  decide +kernel

private theorem chainP575k16h16_137 : ChainAt false policyP575k16h16 16 16 22708 69293 79192 :=
  ChainAt.close (by decide +kernel : min 79192 (Maple.exteriorCost 22708) < 69293)

private theorem chainP575k16h16_134 : ChainAt false policyP575k16h16 16 16 46958 69293 79192 :=
  ChainAt.cons partP575k16h16_134 (ChainAt.cons partP575k16h16_135 (ChainAt.cons partP575k16h16_136 (chainP575k16h16_137)))

private theorem chainP575k16h16_124 : ChainAt false policyP575k16h16 16 16 50509 59394 79192 :=
  ChainAt.split (mid:=69293) (ChainAt.cons partP575k16h16_125 (ChainAt.cons partP575k16h16_126 (chainP575k16h16_127))) (ChainAt.cons partP575k16h16_132 (ChainAt.cons partP575k16h16_133 (chainP575k16h16_134)))

private theorem chainP575k16h16_87 : ChainAt false policyP575k16h16 16 16 56788 39596 79192 :=
  ChainAt.split (mid:=59394) (ChainAt.cons partP575k16h16_88 (ChainAt.cons partP575k16h16_89 (ChainAt.cons partP575k16h16_90 (ChainAt.cons partP575k16h16_91 (ChainAt.cons partP575k16h16_92 (chainP575k16h16_93)))))) (ChainAt.cons partP575k16h16_116 (ChainAt.cons partP575k16h16_117 (ChainAt.cons partP575k16h16_118 (ChainAt.cons partP575k16h16_119 (ChainAt.cons partP575k16h16_120 (ChainAt.cons partP575k16h16_121 (ChainAt.cons partP575k16h16_122 (ChainAt.cons partP575k16h16_123 (chainP575k16h16_124)))))))))

private theorem chainP575k16h16_85 : ChainAt false policyP575k16h16 16 16 57699 39596 79192 :=
  ChainAt.cons partP575k16h16_85 (ChainAt.cons partP575k16h16_86 (chainP575k16h16_87))

private theorem chainP575k16h16_23 : ChainAt false policyP575k16h16 16 16 62241 0 79192 :=
  ChainAt.split (mid:=39596) (ChainAt.cons partP575k16h16_24 (ChainAt.cons partP575k16h16_25 (ChainAt.cons partP575k16h16_26 (chainP575k16h16_27)))) (ChainAt.cons partP575k16h16_82 (ChainAt.cons partP575k16h16_83 (ChainAt.cons partP575k16h16_84 (chainP575k16h16_85))))

private theorem partP575k16h16_138 : entry false policyP575k16h16 16 16 72920 68458 4 909071 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_139 : entry false policyP575k16h16 16 16 68458 64870 4 859663 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_140 : entry false policyP575k16h16 16 16 64870 62007 4 817235 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_141 : entry false policyP575k16h16 16 16 62007 59595 4 781301 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_142 : entry false policyP575k16h16 16 16 59595 57519 4 749323 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_143 : entry false policyP575k16h16 16 16 57519 55706 4 720335 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_144 : entry false policyP575k16h16 16 16 55706 54037 4 693729 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_145 : entry false policyP575k16h16 16 16 54037 52566 4 668001 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_146 : entry false policyP575k16h16 16 16 52566 51197 4 644187 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_147 : entry false policyP575k16h16 16 16 51197 49488 5 620919 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_148 : entry false policyP575k16h16 16 16 49488 47058 5 590099 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_149 : entry false policyP575k16h16 16 16 47058 43433 5 541997 79192 1000000 = true := by
  decide +kernel

private theorem partP575k16h16_150 : entry false policyP575k16h16 16 16 43433 36413 4 602913058878 79192 1000000 = true := by
  decide +kernel

private theorem chainP575k16h16_151 : ChainAt false policyP575k16h16 16 16 36413 79192 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 36413) < 79192)

private theorem chainP575k16h16_148 : ChainAt false policyP575k16h16 16 16 49488 79192 1000000 :=
  ChainAt.cons partP575k16h16_148 (ChainAt.cons partP575k16h16_149 (ChainAt.cons partP575k16h16_150 (chainP575k16h16_151)))

private theorem chainP575k16h16_16 : ChainAt false policyP575k16h16 16 16 72920 0 1000000 :=
  ChainAt.split (mid:=79192) (ChainAt.cons partP575k16h16_17 (ChainAt.cons partP575k16h16_18 (ChainAt.cons partP575k16h16_19 (ChainAt.cons partP575k16h16_20 (ChainAt.cons partP575k16h16_21 (ChainAt.cons partP575k16h16_22 (chainP575k16h16_23))))))) (ChainAt.cons partP575k16h16_138 (ChainAt.cons partP575k16h16_139 (ChainAt.cons partP575k16h16_140 (ChainAt.cons partP575k16h16_141 (ChainAt.cons partP575k16h16_142 (ChainAt.cons partP575k16h16_143 (ChainAt.cons partP575k16h16_144 (ChainAt.cons partP575k16h16_145 (ChainAt.cons partP575k16h16_146 (ChainAt.cons partP575k16h16_147 (chainP575k16h16_148)))))))))))

private theorem chainP575k16h16_13 : ChainAt false policyP575k16h16 16 16 74166 0 1000000 :=
  ChainAt.cons partP575k16h16_13 (ChainAt.cons partP575k16h16_14 (ChainAt.cons partP575k16h16_15 (chainP575k16h16_16)))

private theorem coverP575k16h16 : Covers false policyP575k16h16 16 16 :=
  ChainAt.cons partP575k16h16_0 (ChainAt.cons partP575k16h16_1 (ChainAt.cons partP575k16h16_2 (ChainAt.cons partP575k16h16_3 (ChainAt.cons partP575k16h16_4 (ChainAt.cons partP575k16h16_5 (ChainAt.cons partP575k16h16_6 (ChainAt.cons partP575k16h16_7 (ChainAt.cons partP575k16h16_8 (ChainAt.cons partP575k16h16_9 (ChainAt.cons partP575k16h16_10 (ChainAt.cons partP575k16h16_11 (ChainAt.cons partP575k16h16_12 (chainP575k16h16_13)))))))))))))

theorem rangeP575k16h16 : Section false 575 582 16 16 :=
  section_of (p:=9708) (u:=97713) (P:=32468) coverP575k16h16 tollP575k16h16 gainP575k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
