module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 577 to 578, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL577k16h16 : Mid.Policy := ⟨577, 578, 8, 5, 9613, 101095, false⟩

private theorem gainL577k16h16 : WorstPoint.Gram.checkGain true 15 36350 577 2 = true := by
  decide +kernel

private theorem tollL577k16h16 : WorstPoint.crestToll policyL577k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL577k16h16_0 : entry false policyL577k16h16 16 16 254000 157296 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_1 : entry false policyL577k16h16 16 16 157296 137564 4 1589935 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_2 : entry false policyL577k16h16 16 16 137564 125983 4 1487097 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_3 : entry false policyL577k16h16 16 16 125983 119336 4 1423275 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_4 : entry false policyL577k16h16 16 16 119336 109161 4 1385313 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_5 : entry false policyL577k16h16 16 16 109161 101105 4 1325093 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_6 : entry false policyL577k16h16 16 16 101105 95023 4 1275393 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_7 : entry false policyL577k16h16 16 16 95023 90984 4 1236545 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_8 : entry false policyL577k16h16 16 16 90984 87957 4 1210055 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_9 : entry false policyL577k16h16 16 16 87957 85994 4 1189813 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_10 : entry false policyL577k16h16 16 16 85994 84590 4 1176501 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_11 : entry false policyL577k16h16 16 16 84590 83362 4 1166887 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_12 : entry false policyL577k16h16 16 16 83362 82555 4 1158411 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_13 : entry false policyL577k16h16 16 16 82555 81937 4 1152807 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_14 : entry false policyL577k16h16 16 16 81937 81556 4 1148497 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_15 : entry false policyL577k16h16 16 16 81556 81324 4 1145833 0 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_17 : entry false policyL577k16h16 16 16 81324 76029 4 1144207 0 89298 = true := by
  decide +kernel

private theorem partL577k16h16_18 : entry false policyL577k16h16 16 16 76029 72804 4 1106447 0 89298 = true := by
  decide +kernel

private theorem partL577k16h16_19 : entry false policyL577k16h16 16 16 72804 71147 4 1082801 0 89298 = true := by
  decide +kernel

private theorem partL577k16h16_20 : entry false policyL577k16h16 16 16 71147 70122 4 1070447 0 89298 = true := by
  decide +kernel

private theorem partL577k16h16_21 : entry false policyL577k16h16 16 16 70122 69566 4 1062735 0 89298 = true := by
  decide +kernel

private theorem partL577k16h16_22 : entry false policyL577k16h16 16 16 69566 69230 4 1058527 0 89298 = true := by
  decide +kernel

private theorem partL577k16h16_24 : entry false policyL577k16h16 16 16 69230 66380 4 1055975 0 44649 = true := by
  decide +kernel

private theorem partL577k16h16_25 : entry false policyL577k16h16 16 16 66380 64827 4 1034085 0 44649 = true := by
  decide +kernel

private theorem partL577k16h16_26 : entry false policyL577k16h16 16 16 64827 63975 4 1021957 0 44649 = true := by
  decide +kernel

private theorem partL577k16h16_27 : entry false policyL577k16h16 16 16 63975 63440 4 1015243 0 44649 = true := by
  decide +kernel

private theorem partL577k16h16_28 : entry false policyL577k16h16 16 16 63440 63159 4 1011003 0 44649 = true := by
  decide +kernel

private theorem partL577k16h16_30 : entry false policyL577k16h16 16 16 63159 61518 4 1008771 0 22324 = true := by
  decide +kernel

private theorem partL577k16h16_31 : entry false policyL577k16h16 16 16 61518 60595 4 995625 0 22324 = true := by
  decide +kernel

private theorem partL577k16h16_32 : entry false policyL577k16h16 16 16 60595 60007 4 988155 0 22324 = true := by
  decide +kernel

private theorem partL577k16h16_33 : entry false policyL577k16h16 16 16 60007 59697 4 983365 0 22324 = true := by
  decide +kernel

private theorem partL577k16h16_35 : entry false policyL577k16h16 16 16 59697 58753 4 980831 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_36 : entry false policyL577k16h16 16 16 58753 58242 4 973073 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_37 : entry false policyL577k16h16 16 16 58242 57435 4 843243812088 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_38 : entry false policyL577k16h16 16 16 57435 56055 4 846787808922 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_39 : entry false policyL577k16h16 16 16 56055 53729 4 852863803410 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_40 : entry false policyL577k16h16 16 16 53729 49849 4 863151793842 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_41 : entry false policyL577k16h16 16 16 49849 43219 4 880445777030 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_42 : entry false policyL577k16h16 16 16 43219 31852 4 910391745468 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_43 : entry false policyL577k16h16 16 16 31852 11646 4 962955680350 0 11162 = true := by
  decide +kernel

private theorem partL577k16h16_44 : entry false policyL577k16h16 16 16 11646 0 2 435178 0 11162 = true := by
  decide +kernel

private theorem chainL577k16h16_41 : ChainAt false policyL577k16h16 16 16 49849 0 11162 :=
  ChainAt.cons partL577k16h16_41 (ChainAt.cons partL577k16h16_42 (ChainAt.cons partL577k16h16_43 (ChainAt.endAt partL577k16h16_44)))

private theorem partL577k16h16_45 : entry false policyL577k16h16 16 16 59697 58895 4 956617 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_46 : entry false policyL577k16h16 16 16 58895 58495 4 949699 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_47 : entry false policyL577k16h16 16 16 58495 58155 4 798901745128 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_48 : entry false policyL577k16h16 16 16 58155 57546 4 800381743648 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_49 : entry false policyL577k16h16 16 16 57546 56548 4 803035740976 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_50 : entry false policyL577k16h16 16 16 56548 54855 4 807395736540 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_51 : entry false policyL577k16h16 16 16 54855 52013 4 814813728838 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_52 : entry false policyL577k16h16 16 16 52013 47244 4 827333715380 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_53 : entry false policyL577k16h16 16 16 47244 39111 4 848541691140 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_54 : entry false policyL577k16h16 16 16 39111 25031 4 885301643924 11162 22324 = true := by
  decide +kernel

private theorem partL577k16h16_55 : entry false policyL577k16h16 16 16 25031 0 4 950833534966 11162 22324 = true := by
  decide +kernel

private theorem chainL577k16h16_51 : ChainAt false policyL577k16h16 16 16 54855 11162 22324 :=
  ChainAt.cons partL577k16h16_51 (ChainAt.cons partL577k16h16_52 (ChainAt.cons partL577k16h16_53 (ChainAt.cons partL577k16h16_54 (ChainAt.endAt partL577k16h16_55))))

private theorem chainL577k16h16_34 : ChainAt false policyL577k16h16 16 16 59697 0 22324 :=
  ChainAt.split (mid:=11162) (ChainAt.cons partL577k16h16_35 (ChainAt.cons partL577k16h16_36 (ChainAt.cons partL577k16h16_37 (ChainAt.cons partL577k16h16_38 (ChainAt.cons partL577k16h16_39 (ChainAt.cons partL577k16h16_40 (chainL577k16h16_41))))))) (ChainAt.cons partL577k16h16_45 (ChainAt.cons partL577k16h16_46 (ChainAt.cons partL577k16h16_47 (ChainAt.cons partL577k16h16_48 (ChainAt.cons partL577k16h16_49 (ChainAt.cons partL577k16h16_50 (chainL577k16h16_51)))))))

private theorem partL577k16h16_56 : entry false policyL577k16h16 16 16 63159 61847 4 961367 22324 44649 = true := by
  decide +kernel

private theorem partL577k16h16_57 : entry false policyL577k16h16 16 16 61847 61069 4 949799 22324 44649 = true := by
  decide +kernel

private theorem partL577k16h16_58 : entry false policyL577k16h16 16 16 61069 60635 4 942869 22324 44649 = true := by
  decide +kernel

private theorem partL577k16h16_59 : entry false policyL577k16h16 16 16 60635 60353 4 938981 22324 44649 = true := by
  decide +kernel

private theorem partL577k16h16_61 : entry false policyL577k16h16 16 16 60353 59354 4 936445 22324 33486 = true := by
  decide +kernel

private theorem partL577k16h16_62 : entry false policyL577k16h16 16 16 59354 58812 4 927401 22324 33486 = true := by
  decide +kernel

private theorem partL577k16h16_63 : entry false policyL577k16h16 16 16 58812 58484 4 922455 22324 33486 = true := by
  decide +kernel

private theorem partL577k16h16_65 : entry false policyL577k16h16 16 16 58484 57112 4 755961675408 22324 27905 = true := by
  decide +kernel

private theorem partL577k16h16_66 : entry false policyL577k16h16 16 16 57112 54764 4 761899668656 22324 27905 = true := by
  decide +kernel

private theorem partL577k16h16_67 : entry false policyL577k16h16 16 16 54764 50764 4 772107656702 22324 27905 = true := by
  decide +kernel

private theorem partL577k16h16_68 : entry false policyL577k16h16 16 16 50764 43903 4 789629635048 22324 27905 = true := by
  decide +kernel

private theorem partL577k16h16_69 : entry false policyL577k16h16 16 16 43903 32016 4 820085593398 22324 27905 = true := by
  decide +kernel

private theorem partL577k16h16_70 : entry false policyL577k16h16 16 16 32016 10556 4 874115501632 22324 27905 = true := by
  decide +kernel

private theorem chainL577k16h16_71 : ChainAt false policyL577k16h16 16 16 10556 22324 27905 :=
  ChainAt.close (by decide +kernel : min 27905 (Maple.exteriorCost 10556) < 22324)

private theorem chainL577k16h16_67 : ChainAt false policyL577k16h16 16 16 54764 22324 27905 :=
  ChainAt.cons partL577k16h16_67 (ChainAt.cons partL577k16h16_68 (ChainAt.cons partL577k16h16_69 (ChainAt.cons partL577k16h16_70 (chainL577k16h16_71))))

private theorem partL577k16h16_72 : entry false policyL577k16h16 16 16 58484 57302 4 734557639820 27905 33486 = true := by
  decide +kernel

private theorem partL577k16h16_73 : entry false policyL577k16h16 16 16 57302 55245 4 739655633664 27905 33486 = true := by
  decide +kernel

private theorem partL577k16h16_74 : entry false policyL577k16h16 16 16 55245 51730 4 748559622616 27905 33486 = true := by
  decide +kernel

private theorem partL577k16h16_75 : entry false policyL577k16h16 16 16 51730 45719 4 763875602652 27905 33486 = true := by
  decide +kernel

private theorem partL577k16h16_76 : entry false policyL577k16h16 16 16 45719 35347 4 790367564794 27905 33486 = true := by
  decide +kernel

private theorem partL577k16h16_77 : entry false policyL577k16h16 16 16 35347 16781 4 837021484072 27905 33486 = true := by
  decide +kernel

private theorem partL577k16h16_78 : entry false policyL577k16h16 16 16 16781 0 2 279254 27905 33486 = true := by
  decide +kernel

private theorem chainL577k16h16_74 : ChainAt false policyL577k16h16 16 16 55245 27905 33486 :=
  ChainAt.cons partL577k16h16_74 (ChainAt.cons partL577k16h16_75 (ChainAt.cons partL577k16h16_76 (ChainAt.cons partL577k16h16_77 (ChainAt.endAt partL577k16h16_78))))

private theorem chainL577k16h16_64 : ChainAt false policyL577k16h16 16 16 58484 22324 33486 :=
  ChainAt.split (mid:=27905) (ChainAt.cons partL577k16h16_65 (ChainAt.cons partL577k16h16_66 (chainL577k16h16_67))) (ChainAt.cons partL577k16h16_72 (ChainAt.cons partL577k16h16_73 (chainL577k16h16_74)))

private theorem partL577k16h16_79 : entry false policyL577k16h16 16 16 60353 59340 4 908485 33486 44649 = true := by
  decide +kernel

private theorem partL577k16h16_80 : entry false policyL577k16h16 16 16 59340 58751 4 898757 33486 44649 = true := by
  decide +kernel

private theorem partL577k16h16_81 : entry false policyL577k16h16 16 16 58751 58409 4 893049 33486 44649 = true := by
  decide +kernel

private theorem partL577k16h16_83 : entry false policyL577k16h16 16 16 58409 57299 4 713537603252 33486 39067 = true := by
  decide +kernel

private theorem partL577k16h16_84 : entry false policyL577k16h16 16 16 57299 55408 4 718307597110 33486 39067 = true := by
  decide +kernel

private theorem partL577k16h16_85 : entry false policyL577k16h16 16 16 55408 52154 4 726463586328 33486 39067 = true := by
  decide +kernel

private theorem partL577k16h16_86 : entry false policyL577k16h16 16 16 52154 46583 4 740581566748 33486 39067 = true := by
  decide +kernel

private theorem partL577k16h16_87 : entry false policyL577k16h16 16 16 46583 36944 4 765007529698 33486 39067 = true := by
  decide +kernel

private theorem partL577k16h16_88 : entry false policyL577k16h16 16 16 36944 19702 4 808067451000 33486 39067 = true := by
  decide +kernel

private theorem partL577k16h16_89 : entry false policyL577k16h16 16 16 19702 0 3 298144 33486 39067 = true := by
  decide +kernel

private theorem chainL577k16h16_85 : ChainAt false policyL577k16h16 16 16 55408 33486 39067 :=
  ChainAt.cons partL577k16h16_85 (ChainAt.cons partL577k16h16_86 (ChainAt.cons partL577k16h16_87 (ChainAt.cons partL577k16h16_88 (ChainAt.endAt partL577k16h16_89))))

private theorem partL577k16h16_90 : entry false policyL577k16h16 16 16 58409 57459 4 692253566432 39067 44649 = true := by
  decide +kernel

private theorem partL577k16h16_91 : entry false policyL577k16h16 16 16 57459 55830 4 696321560852 39067 44649 = true := by
  decide +kernel

private theorem partL577k16h16_92 : entry false policyL577k16h16 16 16 55830 53002 4 703317551022 39067 44649 = true := by
  decide +kernel

private theorem partL577k16h16_93 : entry false policyL577k16h16 16 16 53002 48145 4 715527533106 39067 44649 = true := by
  decide +kernel

private theorem partL577k16h16_94 : entry false policyL577k16h16 16 16 48145 39775 4 736685499422 39067 44649 = true := by
  decide +kernel

private theorem partL577k16h16_95 : entry false policyL577k16h16 16 16 39775 24886 4 773735429808 39067 44649 = true := by
  decide +kernel

private theorem partL577k16h16_96 : entry false policyL577k16h16 16 16 24886 0 3 886897271436 39067 44649 = true := by
  decide +kernel

private theorem chainL577k16h16_92 : ChainAt false policyL577k16h16 16 16 55830 39067 44649 :=
  ChainAt.cons partL577k16h16_92 (ChainAt.cons partL577k16h16_93 (ChainAt.cons partL577k16h16_94 (ChainAt.cons partL577k16h16_95 (ChainAt.endAt partL577k16h16_96))))

private theorem chainL577k16h16_82 : ChainAt false policyL577k16h16 16 16 58409 33486 44649 :=
  ChainAt.split (mid:=39067) (ChainAt.cons partL577k16h16_83 (ChainAt.cons partL577k16h16_84 (chainL577k16h16_85))) (ChainAt.cons partL577k16h16_90 (ChainAt.cons partL577k16h16_91 (chainL577k16h16_92)))

private theorem chainL577k16h16_60 : ChainAt false policyL577k16h16 16 16 60353 22324 44649 :=
  ChainAt.split (mid:=33486) (ChainAt.cons partL577k16h16_61 (ChainAt.cons partL577k16h16_62 (ChainAt.cons partL577k16h16_63 (chainL577k16h16_64)))) (ChainAt.cons partL577k16h16_79 (ChainAt.cons partL577k16h16_80 (ChainAt.cons partL577k16h16_81 (chainL577k16h16_82))))

private theorem chainL577k16h16_29 : ChainAt false policyL577k16h16 16 16 63159 0 44649 :=
  ChainAt.split (mid:=22324) (ChainAt.cons partL577k16h16_30 (ChainAt.cons partL577k16h16_31 (ChainAt.cons partL577k16h16_32 (ChainAt.cons partL577k16h16_33 (chainL577k16h16_34))))) (ChainAt.cons partL577k16h16_56 (ChainAt.cons partL577k16h16_57 (ChainAt.cons partL577k16h16_58 (ChainAt.cons partL577k16h16_59 (chainL577k16h16_60)))))

private theorem chainL577k16h16_27 : ChainAt false policyL577k16h16 16 16 63975 0 44649 :=
  ChainAt.cons partL577k16h16_27 (ChainAt.cons partL577k16h16_28 (chainL577k16h16_29))

private theorem partL577k16h16_97 : entry false policyL577k16h16 16 16 69230 66924 4 963707 44649 89298 = true := by
  decide +kernel

private theorem partL577k16h16_98 : entry false policyL577k16h16 16 16 66924 65513 4 942261 44649 89298 = true := by
  decide +kernel

private theorem partL577k16h16_99 : entry false policyL577k16h16 16 16 65513 64713 4 928867 44649 89298 = true := by
  decide +kernel

private theorem partL577k16h16_100 : entry false policyL577k16h16 16 16 64713 64185 4 921175 44649 89298 = true := by
  decide +kernel

private theorem partL577k16h16_101 : entry false policyL577k16h16 16 16 64185 63883 4 916061 44649 89298 = true := by
  decide +kernel

private theorem partL577k16h16_103 : entry false policyL577k16h16 16 16 63883 62253 4 913121 44649 66973 = true := by
  decide +kernel

private theorem partL577k16h16_104 : entry false policyL577k16h16 16 16 62253 61291 4 897067 44649 66973 = true := by
  decide +kernel

private theorem partL577k16h16_105 : entry false policyL577k16h16 16 16 61291 60710 4 887441 44649 66973 = true := by
  decide +kernel

private theorem partL577k16h16_106 : entry false policyL577k16h16 16 16 60710 60343 4 881569 44649 66973 = true := by
  decide +kernel

private theorem partL577k16h16_107 : entry false policyL577k16h16 16 16 60343 60082 4 877839 44649 66973 = true := by
  decide +kernel

private theorem partL577k16h16_109 : entry false policyL577k16h16 16 16 60082 59069 4 875175 44649 55811 = true := by
  decide +kernel

private theorem partL577k16h16_110 : entry false policyL577k16h16 16 16 59069 58484 4 864747 44649 55811 = true := by
  decide +kernel

private theorem partL577k16h16_111 : entry false policyL577k16h16 16 16 58484 58145 4 858659 44649 55811 = true := by
  decide +kernel

private theorem partL577k16h16_112 : entry false policyL577k16h16 16 16 58145 57882 4 855111 44649 55811 = true := by
  decide +kernel

private theorem partL577k16h16_114 : entry false policyL577k16h16 16 16 57882 56633 4 673271525614 44649 50230 = true := by
  decide +kernel

private theorem partL577k16h16_115 : entry false policyL577k16h16 16 16 56633 54513 4 678609517682 44649 50230 = true := by
  decide +kernel

private theorem partL577k16h16_116 : entry false policyL577k16h16 16 16 54513 50879 4 687705503694 44649 50230 = true := by
  decide +kernel

private theorem partL577k16h16_117 : entry false policyL577k16h16 16 16 50879 44572 4 703403478008 44649 50230 = true := by
  decide +kernel

private theorem partL577k16h16_118 : entry false policyL577k16h16 16 16 44572 33496 4 730967427044 44649 50230 = true := by
  decide +kernel

private theorem partL577k16h16_119 : entry false policyL577k16h16 16 16 33496 13120 4 780417305334 44649 50230 = true := by
  decide +kernel

private theorem chainL577k16h16_120 : ChainAt false policyL577k16h16 16 16 13120 44649 50230 :=
  ChainAt.close (by decide +kernel : min 50230 (Maple.exteriorCost 13120) < 44649)

private theorem chainL577k16h16_114 : ChainAt false policyL577k16h16 16 16 57882 44649 50230 :=
  ChainAt.cons partL577k16h16_114 (ChainAt.cons partL577k16h16_115 (ChainAt.cons partL577k16h16_116 (ChainAt.cons partL577k16h16_117 (ChainAt.cons partL577k16h16_118 (ChainAt.cons partL577k16h16_119 (chainL577k16h16_120))))))

private theorem partL577k16h16_121 : entry false policyL577k16h16 16 16 57882 56734 4 652095487068 50230 55811 = true := by
  decide +kernel

private theorem partL577k16h16_122 : entry false policyL577k16h16 16 16 56734 54782 4 656985479284 50230 55811 = true := by
  decide +kernel

private theorem partL577k16h16_123 : entry false policyL577k16h16 16 16 54782 51418 4 665329465550 50230 55811 = true := by
  decide +kernel

private theorem partL577k16h16_124 : entry false policyL577k16h16 16 16 51418 45561 4 679797440228 50230 55811 = true := by
  decide +kernel

private theorem partL577k16h16_125 : entry false policyL577k16h16 16 16 45561 35277 4 705259389942 50230 55811 = true := by
  decide +kernel

private theorem partL577k16h16_126 : entry false policyL577k16h16 16 16 35277 16325 4 750847270370 50230 55811 = true := by
  decide +kernel

private theorem chainL577k16h16_127 : ChainAt false policyL577k16h16 16 16 16325 50230 55811 :=
  ChainAt.close (by decide +kernel : min 55811 (Maple.exteriorCost 16325) < 50230)

private theorem chainL577k16h16_121 : ChainAt false policyL577k16h16 16 16 57882 50230 55811 :=
  ChainAt.cons partL577k16h16_121 (ChainAt.cons partL577k16h16_122 (ChainAt.cons partL577k16h16_123 (ChainAt.cons partL577k16h16_124 (ChainAt.cons partL577k16h16_125 (ChainAt.cons partL577k16h16_126 (chainL577k16h16_127))))))

private theorem chainL577k16h16_113 : ChainAt false policyL577k16h16 16 16 57882 44649 55811 :=
  ChainAt.split (mid:=50230) (chainL577k16h16_114) (chainL577k16h16_121)

private theorem partL577k16h16_128 : entry false policyL577k16h16 16 16 60082 58852 4 841277 55811 66973 = true := by
  decide +kernel

private theorem partL577k16h16_129 : entry false policyL577k16h16 16 16 58852 58097 4 827597 55811 66973 = true := by
  decide +kernel

private theorem partL577k16h16_130 : entry false policyL577k16h16 16 16 58097 57588 4 819069 55811 66973 = true := by
  decide +kernel

private theorem partL577k16h16_131 : entry false policyL577k16h16 16 16 57588 57266 4 813259 55811 66973 = true := by
  decide +kernel

private theorem partL577k16h16_133 : entry false policyL577k16h16 16 16 57266 55787 4 633591443150 55811 61392 = true := by
  decide +kernel

private theorem partL577k16h16_134 : entry false policyL577k16h16 16 16 55787 53216 4 639881432186 55811 61392 = true := by
  decide +kernel

private theorem partL577k16h16_135 : entry false policyL577k16h16 16 16 53216 48756 4 650867412086 55811 61392 = true := by
  decide +kernel

private theorem partL577k16h16_136 : entry false policyL577k16h16 16 16 48756 40940 4 670077373484 55811 61392 = true := by
  decide +kernel

private theorem partL577k16h16_137 : entry false policyL577k16h16 16 16 40940 26799 4 704231289482 55811 61392 = true := by
  decide +kernel

private theorem chainL577k16h16_138 : ChainAt false policyL577k16h16 16 16 26799 55811 61392 :=
  ChainAt.close (by decide +kernel : min 61392 (Maple.exteriorCost 26799) < 55811)

private theorem chainL577k16h16_133 : ChainAt false policyL577k16h16 16 16 57266 55811 61392 :=
  ChainAt.cons partL577k16h16_133 (ChainAt.cons partL577k16h16_134 (ChainAt.cons partL577k16h16_135 (ChainAt.cons partL577k16h16_136 (ChainAt.cons partL577k16h16_137 (chainL577k16h16_138)))))

private theorem partL577k16h16_139 : entry false policyL577k16h16 16 16 57266 55836 4 612523402290 61392 66973 = true := by
  decide +kernel

private theorem partL577k16h16_140 : entry false policyL577k16h16 16 16 55836 53338 4 618585390878 61392 66973 = true := by
  decide +kernel

private theorem partL577k16h16_141 : entry false policyL577k16h16 16 16 53338 49019 4 629219369800 61392 66973 = true := by
  decide +kernel

private theorem partL577k16h16_142 : entry false policyL577k16h16 16 16 49019 41362 4 647751329242 61392 66973 = true := by
  decide +kernel

private theorem partL577k16h16_143 : entry false policyL577k16h16 16 16 41362 27329 4 681069238330 61392 66973 = true := by
  decide +kernel

private theorem chainL577k16h16_144 : ChainAt false policyL577k16h16 16 16 27329 61392 66973 :=
  ChainAt.close (by decide +kernel : min 66973 (Maple.exteriorCost 27329) < 61392)

private theorem chainL577k16h16_139 : ChainAt false policyL577k16h16 16 16 57266 61392 66973 :=
  ChainAt.cons partL577k16h16_139 (ChainAt.cons partL577k16h16_140 (ChainAt.cons partL577k16h16_141 (ChainAt.cons partL577k16h16_142 (ChainAt.cons partL577k16h16_143 (chainL577k16h16_144)))))

private theorem chainL577k16h16_132 : ChainAt false policyL577k16h16 16 16 57266 55811 66973 :=
  ChainAt.split (mid:=61392) (chainL577k16h16_133) (chainL577k16h16_139)

private theorem chainL577k16h16_108 : ChainAt false policyL577k16h16 16 16 60082 44649 66973 :=
  ChainAt.split (mid:=55811) (ChainAt.cons partL577k16h16_109 (ChainAt.cons partL577k16h16_110 (ChainAt.cons partL577k16h16_111 (ChainAt.cons partL577k16h16_112 (chainL577k16h16_113))))) (ChainAt.cons partL577k16h16_128 (ChainAt.cons partL577k16h16_129 (ChainAt.cons partL577k16h16_130 (ChainAt.cons partL577k16h16_131 (chainL577k16h16_132)))))

private theorem partL577k16h16_145 : entry false policyL577k16h16 16 16 63883 61878 4 847589 66973 89298 = true := by
  decide +kernel

private theorem partL577k16h16_146 : entry false policyL577k16h16 16 16 61878 60552 4 824631 66973 89298 = true := by
  decide +kernel

private theorem partL577k16h16_147 : entry false policyL577k16h16 16 16 60552 59680 4 809015 66973 89298 = true := by
  decide +kernel

private theorem partL577k16h16_148 : entry false policyL577k16h16 16 16 59680 59112 4 798547 66973 89298 = true := by
  decide +kernel

private theorem partL577k16h16_149 : entry false policyL577k16h16 16 16 59112 58761 4 791637 66973 89298 = true := by
  decide +kernel

private theorem partL577k16h16_150 : entry false policyL577k16h16 16 16 58761 58525 4 787329 66973 89298 = true := by
  decide +kernel

private theorem partL577k16h16_152 : entry false policyL577k16h16 16 16 58525 57509 4 784419 66973 78135 = true := by
  decide +kernel

private theorem partL577k16h16_153 : entry false policyL577k16h16 16 16 57509 56794 4 771731 66973 78135 = true := by
  decide +kernel

private theorem partL577k16h16_154 : entry false policyL577k16h16 16 16 56794 56270 4 762647 66973 78135 = true := by
  decide +kernel

private theorem partL577k16h16_155 : entry false policyL577k16h16 16 16 56270 55567 4 595717351620 66973 78135 = true := by
  decide +kernel

private theorem partL577k16h16_156 : entry false policyL577k16h16 16 16 55567 54369 4 598691345434 66973 78135 = true := by
  decide +kernel

private theorem partL577k16h16_157 : entry false policyL577k16h16 16 16 54369 52306 4 603769334572 66973 78135 = true := by
  decide +kernel

private theorem partL577k16h16_158 : entry false policyL577k16h16 16 16 52306 48713 4 612549314854 66973 78135 = true := by
  decide +kernel

private theorem partL577k16h16_159 : entry false policyL577k16h16 16 16 48713 42341 4 627939276830 66973 78135 = true := by
  decide +kernel

private theorem partL577k16h16_160 : entry false policyL577k16h16 16 16 42341 30613 4 655547192520 66973 78135 = true := by
  decide +kernel

private theorem chainL577k16h16_161 : ChainAt false policyL577k16h16 16 16 30613 66973 78135 :=
  ChainAt.close (by decide +kernel : min 78135 (Maple.exteriorCost 30613) < 66973)

private theorem chainL577k16h16_156 : ChainAt false policyL577k16h16 16 16 55567 66973 78135 :=
  ChainAt.cons partL577k16h16_156 (ChainAt.cons partL577k16h16_157 (ChainAt.cons partL577k16h16_158 (ChainAt.cons partL577k16h16_159 (ChainAt.cons partL577k16h16_160 (chainL577k16h16_161)))))

private theorem partL577k16h16_162 : entry false policyL577k16h16 16 16 58525 56931 4 739213 78135 89298 = true := by
  decide +kernel

private theorem partL577k16h16_163 : entry false policyL577k16h16 16 16 56931 55769 4 716771 78135 89298 = true := by
  decide +kernel

private theorem partL577k16h16_164 : entry false policyL577k16h16 16 16 55769 54581 4 555939255760 78135 89298 = true := by
  decide +kernel

private theorem partL577k16h16_165 : entry false policyL577k16h16 16 16 54581 52496 4 560941242866 78135 89298 = true := by
  decide +kernel

private theorem partL577k16h16_166 : entry false policyL577k16h16 16 16 52496 48761 4 569753218692 78135 89298 = true := by
  decide +kernel

private theorem partL577k16h16_167 : entry false policyL577k16h16 16 16 48761 41893 4 585641169114 78135 89298 = true := by
  decide +kernel

private theorem partL577k16h16_168 : entry false policyL577k16h16 16 16 41893 27997 4 615215038866 78135 89298 = true := by
  decide +kernel

private theorem chainL577k16h16_169 : ChainAt false policyL577k16h16 16 16 27997 78135 89298 :=
  ChainAt.close (by decide +kernel : min 89298 (Maple.exteriorCost 27997) < 78135)

private theorem chainL577k16h16_166 : ChainAt false policyL577k16h16 16 16 52496 78135 89298 :=
  ChainAt.cons partL577k16h16_166 (ChainAt.cons partL577k16h16_167 (ChainAt.cons partL577k16h16_168 (chainL577k16h16_169)))

private theorem chainL577k16h16_151 : ChainAt false policyL577k16h16 16 16 58525 66973 89298 :=
  ChainAt.split (mid:=78135) (ChainAt.cons partL577k16h16_152 (ChainAt.cons partL577k16h16_153 (ChainAt.cons partL577k16h16_154 (ChainAt.cons partL577k16h16_155 (chainL577k16h16_156))))) (ChainAt.cons partL577k16h16_162 (ChainAt.cons partL577k16h16_163 (ChainAt.cons partL577k16h16_164 (ChainAt.cons partL577k16h16_165 (chainL577k16h16_166)))))

private theorem chainL577k16h16_102 : ChainAt false policyL577k16h16 16 16 63883 44649 89298 :=
  ChainAt.split (mid:=66973) (ChainAt.cons partL577k16h16_103 (ChainAt.cons partL577k16h16_104 (ChainAt.cons partL577k16h16_105 (ChainAt.cons partL577k16h16_106 (ChainAt.cons partL577k16h16_107 (chainL577k16h16_108)))))) (ChainAt.cons partL577k16h16_145 (ChainAt.cons partL577k16h16_146 (ChainAt.cons partL577k16h16_147 (ChainAt.cons partL577k16h16_148 (ChainAt.cons partL577k16h16_149 (ChainAt.cons partL577k16h16_150 (chainL577k16h16_151)))))))

private theorem chainL577k16h16_100 : ChainAt false policyL577k16h16 16 16 64713 44649 89298 :=
  ChainAt.cons partL577k16h16_100 (ChainAt.cons partL577k16h16_101 (chainL577k16h16_102))

private theorem chainL577k16h16_23 : ChainAt false policyL577k16h16 16 16 69230 0 89298 :=
  ChainAt.split (mid:=44649) (ChainAt.cons partL577k16h16_24 (ChainAt.cons partL577k16h16_25 (ChainAt.cons partL577k16h16_26 (chainL577k16h16_27)))) (ChainAt.cons partL577k16h16_97 (ChainAt.cons partL577k16h16_98 (ChainAt.cons partL577k16h16_99 (chainL577k16h16_100))))

private theorem partL577k16h16_170 : entry false policyL577k16h16 16 16 81324 76770 4 968681 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_171 : entry false policyL577k16h16 16 16 76770 73175 4 920913 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_172 : entry false policyL577k16h16 16 16 73175 70263 4 880901 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_173 : entry false policyL577k16h16 16 16 70263 67849 4 846729 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_174 : entry false policyL577k16h16 16 16 67849 65895 4 817007 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_175 : entry false policyL577k16h16 16 16 65895 64267 4 791889 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_176 : entry false policyL577k16h16 16 16 64267 62833 4 770143 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_177 : entry false policyL577k16h16 16 16 62833 61596 4 750299 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_178 : entry false policyL577k16h16 16 16 61596 60479 4 732607 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_179 : entry false policyL577k16h16 16 16 60479 59478 4 716127 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_180 : entry false policyL577k16h16 16 16 59478 58621 4 700915 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_181 : entry false policyL577k16h16 16 16 58621 57842 4 687527 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_182 : entry false policyL577k16h16 16 16 57842 57056 4 675043 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_183 : entry false policyL577k16h16 16 16 57056 56273 5 662117 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_184 : entry false policyL577k16h16 16 16 56273 54912 5 648885 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_185 : entry false policyL577k16h16 16 16 54912 53081 5 624945 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_186 : entry false policyL577k16h16 16 16 53081 50535 5 590531 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_187 : entry false policyL577k16h16 16 16 50535 46020 4 536261073434 89298 1000000 = true := by
  decide +kernel

private theorem partL577k16h16_188 : entry false policyL577k16h16 16 16 46020 34035 4 555446969572 89298 1000000 = true := by
  decide +kernel

private theorem chainL577k16h16_189 : ChainAt false policyL577k16h16 16 16 34035 89298 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 34035) < 89298)

private theorem chainL577k16h16_180 : ChainAt false policyL577k16h16 16 16 59478 89298 1000000 :=
  ChainAt.cons partL577k16h16_180 (ChainAt.cons partL577k16h16_181 (ChainAt.cons partL577k16h16_182 (ChainAt.cons partL577k16h16_183 (ChainAt.cons partL577k16h16_184 (ChainAt.cons partL577k16h16_185 (ChainAt.cons partL577k16h16_186 (ChainAt.cons partL577k16h16_187 (ChainAt.cons partL577k16h16_188 (chainL577k16h16_189)))))))))

private theorem chainL577k16h16_16 : ChainAt false policyL577k16h16 16 16 81324 0 1000000 :=
  ChainAt.split (mid:=89298) (ChainAt.cons partL577k16h16_17 (ChainAt.cons partL577k16h16_18 (ChainAt.cons partL577k16h16_19 (ChainAt.cons partL577k16h16_20 (ChainAt.cons partL577k16h16_21 (ChainAt.cons partL577k16h16_22 (chainL577k16h16_23))))))) (ChainAt.cons partL577k16h16_170 (ChainAt.cons partL577k16h16_171 (ChainAt.cons partL577k16h16_172 (ChainAt.cons partL577k16h16_173 (ChainAt.cons partL577k16h16_174 (ChainAt.cons partL577k16h16_175 (ChainAt.cons partL577k16h16_176 (ChainAt.cons partL577k16h16_177 (ChainAt.cons partL577k16h16_178 (ChainAt.cons partL577k16h16_179 (chainL577k16h16_180)))))))))))

private theorem chainL577k16h16_13 : ChainAt false policyL577k16h16 16 16 82555 0 1000000 :=
  ChainAt.cons partL577k16h16_13 (ChainAt.cons partL577k16h16_14 (ChainAt.cons partL577k16h16_15 (chainL577k16h16_16)))

private theorem coverL577k16h16 : Covers false policyL577k16h16 16 16 :=
  ChainAt.cons partL577k16h16_0 (ChainAt.cons partL577k16h16_1 (ChainAt.cons partL577k16h16_2 (ChainAt.cons partL577k16h16_3 (ChainAt.cons partL577k16h16_4 (ChainAt.cons partL577k16h16_5 (ChainAt.cons partL577k16h16_6 (ChainAt.cons partL577k16h16_7 (ChainAt.cons partL577k16h16_8 (ChainAt.cons partL577k16h16_9 (ChainAt.cons partL577k16h16_10 (ChainAt.cons partL577k16h16_11 (ChainAt.cons partL577k16h16_12 (chainL577k16h16_13)))))))))))))

theorem rangeL577k16h16 : Section 577 578 16 16 :=
  section_of (p:=9613) (u:=101095) (P:=36350) coverL577k16h16 tollL577k16h16 gainL577k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
