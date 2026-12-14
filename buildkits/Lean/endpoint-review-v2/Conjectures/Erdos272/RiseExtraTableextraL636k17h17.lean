module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 636 to 639, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL636k17h17 : Mid.Policy := ⟨636, 639, 7, 4, 9659, 101333, false⟩

private theorem gainextraL636k17h17 : WorstPoint.Gram.checkGain true 16 40642 636 4 = true := by
  decide +kernel

private theorem tollextraL636k17h17 : WorstPoint.hitToll policyextraL636k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL636k17h17_0 : entry false policyextraL636k17h17 17 17 254000 148061 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_1 : entry false policyextraL636k17h17 17 17 148061 126837 4 1542349 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_2 : entry false policyextraL636k17h17 17 17 126837 115462 4 1427769 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_3 : entry false policyextraL636k17h17 17 17 115462 101951 4 1362389 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_4 : entry false policyextraL636k17h17 17 17 101951 92613 4 1280393 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_5 : entry false policyextraL636k17h17 17 17 92613 86417 4 1220497 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_6 : entry false policyextraL636k17h17 17 17 86417 82444 4 1179073 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_7 : entry false policyextraL636k17h17 17 17 82444 79816 4 1151725 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_8 : entry false policyextraL636k17h17 17 17 79816 77854 4 1133271 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_9 : entry false policyextraL636k17h17 17 17 77854 76629 4 1119295 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_10 : entry false policyextraL636k17h17 17 17 76629 75812 4 1110479 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_11 : entry false policyextraL636k17h17 17 17 75812 75338 4 1104561 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_12 : entry false policyextraL636k17h17 17 17 75338 75069 4 1101113 0 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_14 : entry false policyextraL636k17h17 17 17 75069 70526 4 1099151 0 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_15 : entry false policyextraL636k17h17 17 17 70526 68164 4 1065471 0 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_16 : entry false policyextraL636k17h17 17 17 68164 66860 4 1047531 0 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_17 : entry false policyextraL636k17h17 17 17 66860 66199 4 1037495 0 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_18 : entry false policyextraL636k17h17 17 17 66199 65886 4 1032369 0 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_20 : entry false policyextraL636k17h17 17 17 65886 63449 4 1029933 0 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_21 : entry false policyextraL636k17h17 17 17 63449 62152 4 1010765 0 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_22 : entry false policyextraL636k17h17 17 17 62152 61483 4 1000415 0 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_23 : entry false policyextraL636k17h17 17 17 61483 61143 4 995033 0 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_25 : entry false policyextraL636k17h17 17 17 61143 59659 5 992287 0 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_26 : entry false policyextraL636k17h17 17 17 59659 58648 5 980209 0 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_27 : entry false policyextraL636k17h17 17 17 58648 57833 5 971895 0 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_28 : entry false policyextraL636k17h17 17 17 57833 57253 5 965141 0 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_29 : entry false policyextraL636k17h17 17 17 57253 56837 5 960305 0 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_30 : entry false policyextraL636k17h17 17 17 56837 56512 5 956823 0 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_31 : entry false policyextraL636k17h17 17 17 56512 56290 5 954093 0 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_33 : entry false policyextraL636k17h17 17 17 56290 55369 5 952223 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_34 : entry false policyextraL636k17h17 17 17 55369 54684 5 944427 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_35 : entry false policyextraL636k17h17 17 17 54684 54223 5 938587 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_36 : entry false policyextraL636k17h17 17 17 54223 53511 4 934634 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_37 : entry false policyextraL636k17h17 17 17 53511 52180 4 928498 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_38 : entry false policyextraL636k17h17 17 17 52180 49672 4 916918 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_39 : entry false policyextraL636k17h17 17 17 49672 45001 4 894690 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_40 : entry false policyextraL636k17h17 17 17 45001 36149 4 851738 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_41 : entry false policyextraL636k17h17 17 17 36149 18942 4 763716 0 10219 = true := by
  decide +kernel

private theorem partextraL636k17h17_42 : entry false policyextraL636k17h17 17 17 18942 0 2 553720 0 10219 = true := by
  decide +kernel

private theorem chainextraL636k17h17_41 : ChainAt false policyextraL636k17h17 17 17 36149 0 10219 :=
  ChainAt.cons partextraL636k17h17_41 (ChainAt.endAt partextraL636k17h17_42)

private theorem partextraL636k17h17_43 : entry false policyextraL636k17h17 17 17 56290 55285 5 928795 10219 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_44 : entry false policyextraL636k17h17 17 17 55285 54544 5 919869 10219 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_45 : entry false policyextraL636k17h17 17 17 54544 53739 4 913228 10219 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_46 : entry false policyextraL636k17h17 17 17 53739 52272 4 905960 10219 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_47 : entry false policyextraL636k17h17 17 17 52272 49492 4 892556 10219 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_48 : entry false policyextraL636k17h17 17 17 49492 44319 4 866572 10219 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_49 : entry false policyextraL636k17h17 17 17 44319 34471 4 815958 10219 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_50 : entry false policyextraL636k17h17 17 17 34471 15187 4 709352 10219 20438 = true := by
  decide +kernel

private theorem partextraL636k17h17_51 : entry false policyextraL636k17h17 17 17 15187 0 2 425706 10219 20438 = true := by
  decide +kernel

private theorem chainextraL636k17h17_32 : ChainAt false policyextraL636k17h17 17 17 56290 0 20438 :=
  ChainAt.split (mid:=10219) (ChainAt.cons partextraL636k17h17_33 (ChainAt.cons partextraL636k17h17_34 (ChainAt.cons partextraL636k17h17_35 (ChainAt.cons partextraL636k17h17_36 (ChainAt.cons partextraL636k17h17_37 (ChainAt.cons partextraL636k17h17_38 (ChainAt.cons partextraL636k17h17_39 (ChainAt.cons partextraL636k17h17_40 (chainextraL636k17h17_41))))))))) (ChainAt.cons partextraL636k17h17_43 (ChainAt.cons partextraL636k17h17_44 (ChainAt.cons partextraL636k17h17_45 (ChainAt.cons partextraL636k17h17_46 (ChainAt.cons partextraL636k17h17_47 (ChainAt.cons partextraL636k17h17_48 (ChainAt.cons partextraL636k17h17_49 (ChainAt.cons partextraL636k17h17_50 (ChainAt.endAt partextraL636k17h17_51)))))))))

private theorem chainextraL636k17h17_27 : ChainAt false policyextraL636k17h17 17 17 58648 0 20438 :=
  ChainAt.cons partextraL636k17h17_27 (ChainAt.cons partextraL636k17h17_28 (ChainAt.cons partextraL636k17h17_29 (ChainAt.cons partextraL636k17h17_30 (ChainAt.cons partextraL636k17h17_31 (chainextraL636k17h17_32)))))

private theorem partextraL636k17h17_52 : entry false policyextraL636k17h17 17 17 61143 59602 5 947657 20438 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_53 : entry false policyextraL636k17h17 17 17 59602 58465 5 933909 20438 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_54 : entry false policyextraL636k17h17 17 17 58465 57563 5 923627 20438 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_55 : entry false policyextraL636k17h17 17 17 57563 56873 5 915385 20438 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_56 : entry false policyextraL636k17h17 17 17 56873 56375 5 909025 20438 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_57 : entry false policyextraL636k17h17 17 17 56375 55987 5 904407 20438 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_58 : entry false policyextraL636k17h17 17 17 55987 55692 5 900791 20438 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_59 : entry false policyextraL636k17h17 17 17 55692 55468 5 898033 20438 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_61 : entry false policyextraL636k17h17 17 17 55468 54449 5 895931 20438 30657 = true := by
  decide +kernel

private theorem partextraL636k17h17_62 : entry false policyextraL636k17h17 17 17 54449 53164 4 886306 20438 30657 = true := by
  decide +kernel

private theorem partextraL636k17h17_63 : entry false policyextraL636k17h17 17 17 53164 50748 4 874012 20438 30657 = true := by
  decide +kernel

private theorem partextraL636k17h17_64 : entry false policyextraL636k17h17 17 17 50748 46202 4 850386 20438 30657 = true := by
  decide +kernel

private theorem partextraL636k17h17_65 : entry false policyextraL636k17h17 17 17 46202 37634 4 803944 20438 30657 = true := by
  decide +kernel

private theorem partextraL636k17h17_66 : entry false policyextraL636k17h17 17 17 37634 20955 4 707636 20438 30657 = true := by
  decide +kernel

private theorem partextraL636k17h17_67 : entry false policyextraL636k17h17 17 17 20955 0 3 460546 20438 30657 = true := by
  decide +kernel

private theorem partextraL636k17h17_68 : entry false policyextraL636k17h17 17 17 55468 54132 5 868251 30657 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_69 : entry false policyextraL636k17h17 17 17 54132 52112 4 854842 30657 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_70 : entry false policyextraL636k17h17 17 17 52112 48303 4 834122 30657 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_71 : entry false policyextraL636k17h17 17 17 48303 41099 4 793454 30657 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_72 : entry false policyextraL636k17h17 17 17 41099 27192 4 709564 30657 40876 = true := by
  decide +kernel

private theorem partextraL636k17h17_73 : entry false policyextraL636k17h17 17 17 27192 0 4 504488 30657 40876 = true := by
  decide +kernel

private theorem chainextraL636k17h17_60 : ChainAt false policyextraL636k17h17 17 17 55468 20438 40876 :=
  ChainAt.split (mid:=30657) (ChainAt.cons partextraL636k17h17_61 (ChainAt.cons partextraL636k17h17_62 (ChainAt.cons partextraL636k17h17_63 (ChainAt.cons partextraL636k17h17_64 (ChainAt.cons partextraL636k17h17_65 (ChainAt.cons partextraL636k17h17_66 (ChainAt.endAt partextraL636k17h17_67))))))) (ChainAt.cons partextraL636k17h17_68 (ChainAt.cons partextraL636k17h17_69 (ChainAt.cons partextraL636k17h17_70 (ChainAt.cons partextraL636k17h17_71 (ChainAt.cons partextraL636k17h17_72 (ChainAt.endAt partextraL636k17h17_73))))))

private theorem chainextraL636k17h17_54 : ChainAt false policyextraL636k17h17 17 17 58465 20438 40876 :=
  ChainAt.cons partextraL636k17h17_54 (ChainAt.cons partextraL636k17h17_55 (ChainAt.cons partextraL636k17h17_56 (ChainAt.cons partextraL636k17h17_57 (ChainAt.cons partextraL636k17h17_58 (ChainAt.cons partextraL636k17h17_59 (chainextraL636k17h17_60))))))

private theorem chainextraL636k17h17_24 : ChainAt false policyextraL636k17h17 17 17 61143 0 40876 :=
  ChainAt.split (mid:=20438) (ChainAt.cons partextraL636k17h17_25 (ChainAt.cons partextraL636k17h17_26 (chainextraL636k17h17_27))) (ChainAt.cons partextraL636k17h17_52 (ChainAt.cons partextraL636k17h17_53 (chainextraL636k17h17_54)))

private theorem partextraL636k17h17_74 : entry false policyextraL636k17h17 17 17 65886 63891 4 941605 40876 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_75 : entry false policyextraL636k17h17 17 17 63891 62718 4 922767 40876 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_76 : entry false policyextraL636k17h17 17 17 62718 61901 5 911491 40876 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_77 : entry false policyextraL636k17h17 17 17 61901 61266 5 903545 40876 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_78 : entry false policyextraL636k17h17 17 17 61266 60722 5 897315 40876 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_79 : entry false policyextraL636k17h17 17 17 60722 60345 5 891941 40876 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_80 : entry false policyextraL636k17h17 17 17 60345 60074 5 888195 40876 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_81 : entry false policyextraL636k17h17 17 17 60074 59838 5 885491 40876 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_83 : entry false policyextraL636k17h17 17 17 59838 58161 5 883129 40876 61314 = true := by
  decide +kernel

private theorem partextraL636k17h17_84 : entry false policyextraL636k17h17 17 17 58161 56743 5 866139 40876 61314 = true := by
  decide +kernel

private theorem partextraL636k17h17_85 : entry false policyextraL636k17h17 17 17 56743 55629 5 851481 40876 61314 = true := by
  decide +kernel

private theorem partextraL636k17h17_86 : entry false policyextraL636k17h17 17 17 55629 54767 5 839765 40876 61314 = true := by
  decide +kernel

private theorem partextraL636k17h17_87 : entry false policyextraL636k17h17 17 17 54767 53428 4 830572 40876 61314 = true := by
  decide +kernel

private theorem partextraL636k17h17_88 : entry false policyextraL636k17h17 17 17 53428 50911 4 816064 40876 61314 = true := by
  decide +kernel

private theorem partextraL636k17h17_89 : entry false policyextraL636k17h17 17 17 50911 46133 4 787984 40876 61314 = true := by
  decide +kernel

private theorem partextraL636k17h17_90 : entry false policyextraL636k17h17 17 17 46133 36999 4 731330 40876 61314 = true := by
  decide +kernel

private theorem partextraL636k17h17_91 : entry false policyextraL636k17h17 17 17 36999 18927 4 606162 40876 61314 = true := by
  decide +kernel

private theorem chainextraL636k17h17_92 : ChainAt false policyextraL636k17h17 17 17 18927 40876 61314 :=
  ChainAt.close (by decide +kernel : min 61314 (Maple.exteriorCost 18927) < 40876)

private theorem partextraL636k17h17_93 : entry false policyextraL636k17h17 17 17 59838 57190 5 820045 61314 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_94 : entry false policyextraL636k17h17 17 17 57190 54809 5 788827 61314 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_95 : entry false policyextraL636k17h17 17 17 54809 52226 4 759446 61314 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_96 : entry false policyextraL636k17h17 17 17 52226 47233 4 725948 61314 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_97 : entry false policyextraL636k17h17 17 17 47233 37467 4 655218 61314 81753 = true := by
  decide +kernel

private theorem partextraL636k17h17_98 : entry false policyextraL636k17h17 17 17 37467 17192 4 477962 61314 81753 = true := by
  decide +kernel

private theorem chainextraL636k17h17_99 : ChainAt false policyextraL636k17h17 17 17 17192 61314 81753 :=
  ChainAt.close (by decide +kernel : min 81753 (Maple.exteriorCost 17192) < 61314)

private theorem chainextraL636k17h17_82 : ChainAt false policyextraL636k17h17 17 17 59838 40876 81753 :=
  ChainAt.split (mid:=61314) (ChainAt.cons partextraL636k17h17_83 (ChainAt.cons partextraL636k17h17_84 (ChainAt.cons partextraL636k17h17_85 (ChainAt.cons partextraL636k17h17_86 (ChainAt.cons partextraL636k17h17_87 (ChainAt.cons partextraL636k17h17_88 (ChainAt.cons partextraL636k17h17_89 (ChainAt.cons partextraL636k17h17_90 (ChainAt.cons partextraL636k17h17_91 (chainextraL636k17h17_92)))))))))) (ChainAt.cons partextraL636k17h17_93 (ChainAt.cons partextraL636k17h17_94 (ChainAt.cons partextraL636k17h17_95 (ChainAt.cons partextraL636k17h17_96 (ChainAt.cons partextraL636k17h17_97 (ChainAt.cons partextraL636k17h17_98 (chainextraL636k17h17_99)))))))

private theorem chainextraL636k17h17_81 : ChainAt false policyextraL636k17h17 17 17 60074 40876 81753 :=
  ChainAt.cons partextraL636k17h17_81 (chainextraL636k17h17_82)

private theorem chainextraL636k17h17_19 : ChainAt false policyextraL636k17h17 17 17 65886 0 81753 :=
  ChainAt.split (mid:=40876) (ChainAt.cons partextraL636k17h17_20 (ChainAt.cons partextraL636k17h17_21 (ChainAt.cons partextraL636k17h17_22 (ChainAt.cons partextraL636k17h17_23 (chainextraL636k17h17_24))))) (ChainAt.cons partextraL636k17h17_74 (ChainAt.cons partextraL636k17h17_75 (ChainAt.cons partextraL636k17h17_76 (ChainAt.cons partextraL636k17h17_77 (ChainAt.cons partextraL636k17h17_78 (ChainAt.cons partextraL636k17h17_79 (ChainAt.cons partextraL636k17h17_80 (chainextraL636k17h17_81))))))))

private theorem partextraL636k17h17_100 : entry false policyextraL636k17h17 17 17 75069 70973 4 924213 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_101 : entry false policyextraL636k17h17 17 17 70973 67974 4 879645 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_102 : entry false policyextraL636k17h17 17 17 67974 65595 5 845157 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_103 : entry false policyextraL636k17h17 17 17 65595 63302 5 816501 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_104 : entry false policyextraL636k17h17 17 17 63302 60669 5 787629 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_105 : entry false policyextraL636k17h17 17 17 60669 57905 5 752723 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_106 : entry false policyextraL636k17h17 17 17 57905 54861 5 713691 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_107 : entry false policyextraL636k17h17 17 17 54861 51185 4 667192 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_108 : entry false policyextraL636k17h17 17 17 51185 43316 4 604508 81753 1000000 = true := by
  decide +kernel

private theorem partextraL636k17h17_109 : entry false policyextraL636k17h17 17 17 43316 25613 4 423156 81753 1000000 = true := by
  decide +kernel

private theorem chainextraL636k17h17_110 : ChainAt false policyextraL636k17h17 17 17 25613 81753 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 25613) < 81753)

private theorem chainextraL636k17h17_13 : ChainAt false policyextraL636k17h17 17 17 75069 0 1000000 :=
  ChainAt.split (mid:=81753) (ChainAt.cons partextraL636k17h17_14 (ChainAt.cons partextraL636k17h17_15 (ChainAt.cons partextraL636k17h17_16 (ChainAt.cons partextraL636k17h17_17 (ChainAt.cons partextraL636k17h17_18 (chainextraL636k17h17_19)))))) (ChainAt.cons partextraL636k17h17_100 (ChainAt.cons partextraL636k17h17_101 (ChainAt.cons partextraL636k17h17_102 (ChainAt.cons partextraL636k17h17_103 (ChainAt.cons partextraL636k17h17_104 (ChainAt.cons partextraL636k17h17_105 (ChainAt.cons partextraL636k17h17_106 (ChainAt.cons partextraL636k17h17_107 (ChainAt.cons partextraL636k17h17_108 (ChainAt.cons partextraL636k17h17_109 (chainextraL636k17h17_110)))))))))))

private theorem coverextraL636k17h17 : Covers false policyextraL636k17h17 17 17 :=
  ChainAt.cons partextraL636k17h17_0 (ChainAt.cons partextraL636k17h17_1 (ChainAt.cons partextraL636k17h17_2 (ChainAt.cons partextraL636k17h17_3 (ChainAt.cons partextraL636k17h17_4 (ChainAt.cons partextraL636k17h17_5 (ChainAt.cons partextraL636k17h17_6 (ChainAt.cons partextraL636k17h17_7 (ChainAt.cons partextraL636k17h17_8 (ChainAt.cons partextraL636k17h17_9 (ChainAt.cons partextraL636k17h17_10 (ChainAt.cons partextraL636k17h17_11 (ChainAt.cons partextraL636k17h17_12 (chainextraL636k17h17_13)))))))))))))

theorem rangeextraL636k17h17 : Section 636 639 17 17 :=
  section_of (p:=9659) (u:=101333) (P:=40642) coverextraL636k17h17 tollextraL636k17h17 gainextraL636k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
