module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 587 to 589, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP587k17h17 : Mid.Policy := ⟨587, 589, 8, 5, 9908, 98750, false⟩

private theorem gainP587k17h17 : WorstPoint.Gram.checkGain false 17 35241 587 3 = true := by
  decide +kernel

private theorem tollP587k17h17 : WorstPoint.crestToll policyP587k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP587k17h17_0 : entry false policyP587k17h17 17 17 254000 161643 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_1 : entry false policyP587k17h17 17 17 161643 137241 4 1611707 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_2 : entry false policyP587k17h17 17 17 137241 124370 4 1485355 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_3 : entry false policyP587k17h17 17 17 124370 113123 4 1414157 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_4 : entry false policyP587k17h17 17 17 113123 103633 4 1348863 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_5 : entry false policyP587k17h17 17 17 103633 97208 4 1291195 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_6 : entry false policyP587k17h17 17 17 97208 93109 4 1250639 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_7 : entry false policyP587k17h17 17 17 93109 90361 4 1224063 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_8 : entry false policyP587k17h17 17 17 90361 88587 4 1205917 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_9 : entry false policyP587k17h17 17 17 88587 87503 4 1194055 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_10 : entry false policyP587k17h17 17 17 87503 86872 4 1186749 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_11 : entry false policyP587k17h17 17 17 86872 86399 4 1182475 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_12 : entry false policyP587k17h17 17 17 86399 86102 4 1179261 0 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_14 : entry false policyP587k17h17 17 17 86102 80814 4 1177237 0 95157 = true := by
  decide +kernel

private theorem partP587k17h17_15 : entry false policyP587k17h17 17 17 80814 77941 4 1140625 0 95157 = true := by
  decide +kernel

private theorem partP587k17h17_16 : entry false policyP587k17h17 17 17 77941 76518 4 1120229 0 95157 = true := by
  decide +kernel

private theorem partP587k17h17_17 : entry false policyP587k17h17 17 17 76518 75808 4 1109987 0 95157 = true := by
  decide +kernel

private theorem partP587k17h17_18 : entry false policyP587k17h17 17 17 75808 75373 4 1104843 0 95157 = true := by
  decide +kernel

private theorem partP587k17h17_20 : entry false policyP587k17h17 17 17 75373 72529 4 1101677 0 47578 = true := by
  decide +kernel

private theorem partP587k17h17_21 : entry false policyP587k17h17 17 17 72529 71053 4 1080761 0 47578 = true := by
  decide +kernel

private theorem partP587k17h17_22 : entry false policyP587k17h17 17 17 71053 70283 4 1069743 0 47578 = true := by
  decide +kernel

private theorem partP587k17h17_23 : entry false policyP587k17h17 17 17 70283 69885 4 1063949 0 47578 = true := by
  decide +kernel

private theorem partP587k17h17_25 : entry false policyP587k17h17 17 17 69885 68235 4 1060943 0 23789 = true := by
  decide +kernel

private theorem partP587k17h17_26 : entry false policyP587k17h17 17 17 68235 66666 4 794865843248 0 23789 = true := by
  decide +kernel

private theorem partP587k17h17_27 : entry false policyP587k17h17 17 17 66666 64324 4 801583837884 0 23789 = true := by
  decide +kernel

private theorem partP587k17h17_28 : entry false policyP587k17h17 17 17 64324 60809 4 811655829652 0 23789 = true := by
  decide +kernel

private theorem partP587k17h17_29 : entry false policyP587k17h17 17 17 60809 55459 4 826877816766 0 23789 = true := by
  decide +kernel

private theorem partP587k17h17_30 : entry false policyP587k17h17 17 17 55459 47421 4 850289795788 0 23789 = true := by
  decide +kernel

private theorem partP587k17h17_31 : entry false policyP587k17h17 17 17 47421 35117 4 886043760608 0 23789 = true := by
  decide +kernel

private theorem partP587k17h17_32 : entry false policyP587k17h17 17 17 35117 15986 4 942209695300 0 23789 = true := by
  decide +kernel

private theorem partP587k17h17_33 : entry false policyP587k17h17 17 17 15986 0 2 509254 0 23789 = true := by
  decide +kernel

private theorem chainP587k17h17_27 : ChainAt false policyP587k17h17 17 17 66666 0 23789 :=
  ChainAt.cons partP587k17h17_27 (ChainAt.cons partP587k17h17_28 (ChainAt.cons partP587k17h17_29 (ChainAt.cons partP587k17h17_30 (ChainAt.cons partP587k17h17_31 (ChainAt.cons partP587k17h17_32 (ChainAt.endAt partP587k17h17_33))))))

private theorem partP587k17h17_34 : entry false policyP587k17h17 17 17 69885 68669 4 1015513 23789 47578 = true := by
  decide +kernel

private theorem partP587k17h17_35 : entry false policyP587k17h17 17 17 68669 68009 4 1005373 23789 47578 = true := by
  decide +kernel

private theorem partP587k17h17_36 : entry false policyP587k17h17 17 17 68009 67658 4 999823 23789 47578 = true := by
  decide +kernel

private theorem partP587k17h17_38 : entry false policyP587k17h17 17 17 67658 64597 4 706157703014 23789 35683 = true := by
  decide +kernel

private theorem partP587k17h17_39 : entry false policyP587k17h17 17 17 64597 60025 4 719111689712 23789 35683 = true := by
  decide +kernel

private theorem partP587k17h17_40 : entry false policyP587k17h17 17 17 60025 53060 4 738623668546 23789 35683 = true := by
  decide +kernel

private theorem partP587k17h17_41 : entry false policyP587k17h17 17 17 53060 42421 4 768751632804 23789 35683 = true := by
  decide +kernel

private theorem partP587k17h17_42 : entry false policyP587k17h17 17 17 42421 25721 4 815747567326 23789 35683 = true := by
  decide +kernel

private theorem partP587k17h17_43 : entry false policyP587k17h17 17 17 25721 0 4 523834 23789 35683 = true := by
  decide +kernel

private theorem partP587k17h17_44 : entry false policyP587k17h17 17 17 67658 65520 4 660971631480 35683 47578 = true := by
  decide +kernel

private theorem partP587k17h17_45 : entry false policyP587k17h17 17 17 65520 62317 4 669943621146 35683 47578 = true := by
  decide +kernel

private theorem partP587k17h17_46 : entry false policyP587k17h17 17 17 62317 57500 4 683467604926 35683 47578 = true := by
  decide +kernel

private theorem partP587k17h17_47 : entry false policyP587k17h17 17 17 57500 50145 4 703989578634 35683 47578 = true := by
  decide +kernel

private theorem partP587k17h17_48 : entry false policyP587k17h17 17 17 50145 38830 4 735767533104 35683 47578 = true := by
  decide +kernel

private theorem partP587k17h17_49 : entry false policyP587k17h17 17 17 38830 20831 4 785757444508 35683 47578 = true := by
  decide +kernel

private theorem partP587k17h17_50 : entry false policyP587k17h17 17 17 20831 0 3 304932 35683 47578 = true := by
  decide +kernel

private theorem chainP587k17h17_37 : ChainAt false policyP587k17h17 17 17 67658 23789 47578 :=
  ChainAt.split (mid:=35683) (ChainAt.cons partP587k17h17_38 (ChainAt.cons partP587k17h17_39 (ChainAt.cons partP587k17h17_40 (ChainAt.cons partP587k17h17_41 (ChainAt.cons partP587k17h17_42 (ChainAt.endAt partP587k17h17_43)))))) (ChainAt.cons partP587k17h17_44 (ChainAt.cons partP587k17h17_45 (ChainAt.cons partP587k17h17_46 (ChainAt.cons partP587k17h17_47 (ChainAt.cons partP587k17h17_48 (ChainAt.cons partP587k17h17_49 (ChainAt.endAt partP587k17h17_50)))))))

private theorem chainP587k17h17_36 : ChainAt false policyP587k17h17 17 17 68009 23789 47578 :=
  ChainAt.cons partP587k17h17_36 (chainP587k17h17_37)

private theorem chainP587k17h17_24 : ChainAt false policyP587k17h17 17 17 69885 0 47578 :=
  ChainAt.split (mid:=23789) (ChainAt.cons partP587k17h17_25 (ChainAt.cons partP587k17h17_26 (chainP587k17h17_27))) (ChainAt.cons partP587k17h17_34 (ChainAt.cons partP587k17h17_35 (chainP587k17h17_36)))

private theorem partP587k17h17_51 : entry false policyP587k17h17 17 17 75373 73273 4 1012123 47578 95157 = true := by
  decide +kernel

private theorem partP587k17h17_52 : entry false policyP587k17h17 17 17 73273 72136 4 993541 47578 95157 = true := by
  decide +kernel

private theorem partP587k17h17_53 : entry false policyP587k17h17 17 17 72136 71536 4 983319 47578 95157 = true := by
  decide +kernel

private theorem partP587k17h17_54 : entry false policyP587k17h17 17 17 71536 71241 4 977875 47578 95157 = true := by
  decide +kernel

private theorem partP587k17h17_56 : entry false policyP587k17h17 17 17 71241 69633 4 975187 47578 71367 = true := by
  decide +kernel

private theorem partP587k17h17_57 : entry false policyP587k17h17 17 17 69633 68720 4 960387 47578 71367 = true := by
  decide +kernel

private theorem partP587k17h17_58 : entry false policyP587k17h17 17 17 68720 68228 4 951869 47578 71367 = true := by
  decide +kernel

private theorem partP587k17h17_59 : entry false policyP587k17h17 17 17 68228 67929 4 947243 47578 71367 = true := by
  decide +kernel

private theorem partP587k17h17_61 : entry false policyP587k17h17 17 17 67929 66819 4 614909559326 47578 59472 = true := by
  decide +kernel

private theorem partP587k17h17_62 : entry false policyP587k17h17 17 17 66819 65162 4 619529553380 47578 59472 = true := by
  decide +kernel

private theorem partP587k17h17_63 : entry false policyP587k17h17 17 17 65162 62639 4 626445544270 47578 59472 = true := by
  decide +kernel

private theorem partP587k17h17_64 : entry false policyP587k17h17 17 17 62639 58828 4 637023529826 47578 59472 = true := by
  decide +kernel

private theorem partP587k17h17_65 : entry false policyP587k17h17 17 17 58828 53039 4 653113506550 47578 59472 = true := by
  decide +kernel

private theorem partP587k17h17_66 : entry false policyP587k17h17 17 17 53039 44146 4 677821467178 47578 59472 = true := by
  decide +kernel

private theorem partP587k17h17_67 : entry false policyP587k17h17 17 17 44146 30161 4 716431393688 47578 59472 = true := by
  decide +kernel

private theorem partP587k17h17_68 : entry false policyP587k17h17 17 17 30161 5761 4 431844 47578 59472 = true := by
  decide +kernel

private theorem chainP587k17h17_69 : ChainAt false policyP587k17h17 17 17 5761 47578 59472 :=
  ChainAt.close (by decide +kernel : min 59472 (Maple.exteriorCost 5761) < 47578)

private theorem partP587k17h17_70 : entry false policyP587k17h17 17 17 67929 66801 5 913175 59472 71367 = true := by
  decide +kernel

private theorem partP587k17h17_71 : entry false policyP587k17h17 17 17 66801 65930 4 574903476580 59472 71367 = true := by
  decide +kernel

private theorem partP587k17h17_72 : entry false policyP587k17h17 17 17 65930 64585 4 578511471194 59472 71367 = true := by
  decide +kernel

private theorem partP587k17h17_73 : entry false policyP587k17h17 17 17 64585 62579 4 584095462678 59472 71367 = true := by
  decide +kernel

private theorem partP587k17h17_74 : entry false policyP587k17h17 17 17 62579 59516 4 592455449508 59472 71367 = true := by
  decide +kernel

private theorem partP587k17h17_75 : entry false policyP587k17h17 17 17 59516 54833 4 605289428192 59472 71367 = true := by
  decide +kernel

private theorem partP587k17h17_76 : entry false policyP587k17h17 17 17 54833 47608 4 625081392282 59472 71367 = true := by
  decide +kernel

private theorem partP587k17h17_77 : entry false policyP587k17h17 17 17 47608 36270 4 656031326298 59472 71367 = true := by
  decide +kernel

private theorem partP587k17h17_78 : entry false policyP587k17h17 17 17 36270 16950 4 466972 59472 71367 = true := by
  decide +kernel

private theorem chainP587k17h17_79 : ChainAt false policyP587k17h17 17 17 16950 59472 71367 :=
  ChainAt.close (by decide +kernel : min 71367 (Maple.exteriorCost 16950) < 59472)

private theorem chainP587k17h17_60 : ChainAt false policyP587k17h17 17 17 67929 47578 71367 :=
  ChainAt.split (mid:=59472) (ChainAt.cons partP587k17h17_61 (ChainAt.cons partP587k17h17_62 (ChainAt.cons partP587k17h17_63 (ChainAt.cons partP587k17h17_64 (ChainAt.cons partP587k17h17_65 (ChainAt.cons partP587k17h17_66 (ChainAt.cons partP587k17h17_67 (ChainAt.cons partP587k17h17_68 (chainP587k17h17_69))))))))) (ChainAt.cons partP587k17h17_70 (ChainAt.cons partP587k17h17_71 (ChainAt.cons partP587k17h17_72 (ChainAt.cons partP587k17h17_73 (ChainAt.cons partP587k17h17_74 (ChainAt.cons partP587k17h17_75 (ChainAt.cons partP587k17h17_76 (ChainAt.cons partP587k17h17_77 (ChainAt.cons partP587k17h17_78 (chainP587k17h17_79))))))))))

private theorem chainP587k17h17_58 : ChainAt false policyP587k17h17 17 17 68720 47578 71367 :=
  ChainAt.cons partP587k17h17_58 (ChainAt.cons partP587k17h17_59 (chainP587k17h17_60))

private theorem partP587k17h17_80 : entry false policyP587k17h17 17 17 71241 69482 4 913901 71367 95157 = true := by
  decide +kernel

private theorem partP587k17h17_81 : entry false policyP587k17h17 17 17 69482 68484 4 895345 71367 95157 = true := by
  decide +kernel

private theorem partP587k17h17_82 : entry false policyP587k17h17 17 17 68484 67880 4 884609 71367 95157 = true := by
  decide +kernel

private theorem partP587k17h17_83 : entry false policyP587k17h17 17 17 67880 67378 5 878037 71367 95157 = true := by
  decide +kernel

private theorem partP587k17h17_84 : entry false policyP587k17h17 17 17 67378 66964 5 872527 71367 95157 = true := by
  decide +kernel

private theorem partP587k17h17_85 : entry false policyP587k17h17 17 17 66964 66670 5 867953 71367 95157 = true := by
  decide +kernel

private theorem partP587k17h17_86 : entry false policyP587k17h17 17 17 66670 66427 5 864687 71367 95157 = true := by
  decide +kernel

private theorem partP587k17h17_87 : entry false policyP587k17h17 17 17 66427 66206 5 861975 71367 95157 = true := by
  decide +kernel

private theorem partP587k17h17_89 : entry false policyP587k17h17 17 17 66206 64871 5 859501 71367 83262 = true := by
  decide +kernel

private theorem partP587k17h17_90 : entry false policyP587k17h17 17 17 64871 63699 4 538397382762 71367 83262 = true := by
  decide +kernel

private theorem partP587k17h17_91 : entry false policyP587k17h17 17 17 63699 61912 4 543241374044 71367 83262 = true := by
  decide +kernel

private theorem partP587k17h17_92 : entry false policyP587k17h17 17 17 61912 59137 4 550649360240 71367 83262 = true := by
  decide +kernel

private theorem partP587k17h17_93 : entry false policyP587k17h17 17 17 59137 54889 4 562213337448 71367 83262 = true := by
  decide +kernel

private theorem partP587k17h17_94 : entry false policyP587k17h17 17 17 54889 48259 4 580049298710 71367 83262 = true := by
  decide +kernel

private theorem partP587k17h17_95 : entry false policyP587k17h17 17 17 48259 37658 4 608229225196 71367 83262 = true := by
  decide +kernel

private theorem partP587k17h17_96 : entry false policyP587k17h17 17 17 37658 17556 4 654193028396 71367 83262 = true := by
  decide +kernel

private theorem chainP587k17h17_97 : ChainAt false policyP587k17h17 17 17 17556 71367 83262 :=
  ChainAt.close (by decide +kernel : min 83262 (Maple.exteriorCost 17556) < 71367)

private theorem chainP587k17h17_96 : ChainAt false policyP587k17h17 17 17 37658 71367 83262 :=
  ChainAt.cons partP587k17h17_96 (chainP587k17h17_97)

private theorem partP587k17h17_98 : entry false policyP587k17h17 17 17 66206 64030 5 818827 83262 95157 = true := by
  decide +kernel

private theorem partP587k17h17_99 : entry false policyP587k17h17 17 17 64030 62114 5 791417 83262 95157 = true := by
  decide +kernel

private theorem partP587k17h17_100 : entry false policyP587k17h17 17 17 62114 59976 4 505473271710 83262 95157 = true := by
  decide +kernel

private theorem partP587k17h17_101 : entry false policyP587k17h17 17 17 59976 56652 4 514313251136 83262 95157 = true := by
  decide +kernel

private theorem partP587k17h17_102 : entry false policyP587k17h17 17 17 56652 51378 4 528139215924 83262 95157 = true := by
  decide +kernel

private theorem partP587k17h17_103 : entry false policyP587k17h17 17 17 51378 42891 4 550281148896 83262 95157 = true := by
  decide +kernel

private theorem partP587k17h17_104 : entry false policyP587k17h17 17 17 42891 26076 4 586468975342 83262 95157 = true := by
  decide +kernel

private theorem chainP587k17h17_105 : ChainAt false policyP587k17h17 17 17 26076 83262 95157 :=
  ChainAt.close (by decide +kernel : min 95157 (Maple.exteriorCost 26076) < 83262)

private theorem chainP587k17h17_88 : ChainAt false policyP587k17h17 17 17 66206 71367 95157 :=
  ChainAt.split (mid:=83262) (ChainAt.cons partP587k17h17_89 (ChainAt.cons partP587k17h17_90 (ChainAt.cons partP587k17h17_91 (ChainAt.cons partP587k17h17_92 (ChainAt.cons partP587k17h17_93 (ChainAt.cons partP587k17h17_94 (ChainAt.cons partP587k17h17_95 (chainP587k17h17_96)))))))) (ChainAt.cons partP587k17h17_98 (ChainAt.cons partP587k17h17_99 (ChainAt.cons partP587k17h17_100 (ChainAt.cons partP587k17h17_101 (ChainAt.cons partP587k17h17_102 (ChainAt.cons partP587k17h17_103 (ChainAt.cons partP587k17h17_104 (chainP587k17h17_105))))))))

private theorem chainP587k17h17_82 : ChainAt false policyP587k17h17 17 17 68484 71367 95157 :=
  ChainAt.cons partP587k17h17_82 (ChainAt.cons partP587k17h17_83 (ChainAt.cons partP587k17h17_84 (ChainAt.cons partP587k17h17_85 (ChainAt.cons partP587k17h17_86 (ChainAt.cons partP587k17h17_87 (chainP587k17h17_88))))))

private theorem chainP587k17h17_55 : ChainAt false policyP587k17h17 17 17 71241 47578 95157 :=
  ChainAt.split (mid:=71367) (ChainAt.cons partP587k17h17_56 (ChainAt.cons partP587k17h17_57 (chainP587k17h17_58))) (ChainAt.cons partP587k17h17_80 (ChainAt.cons partP587k17h17_81 (chainP587k17h17_82)))

private theorem chainP587k17h17_19 : ChainAt false policyP587k17h17 17 17 75373 0 95157 :=
  ChainAt.split (mid:=47578) (ChainAt.cons partP587k17h17_20 (ChainAt.cons partP587k17h17_21 (ChainAt.cons partP587k17h17_22 (ChainAt.cons partP587k17h17_23 (chainP587k17h17_24))))) (ChainAt.cons partP587k17h17_51 (ChainAt.cons partP587k17h17_52 (ChainAt.cons partP587k17h17_53 (ChainAt.cons partP587k17h17_54 (chainP587k17h17_55)))))

private theorem partP587k17h17_106 : entry false policyP587k17h17 17 17 86102 81985 4 1001659 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_107 : entry false policyP587k17h17 17 17 81985 78783 4 959805 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_108 : entry false policyP587k17h17 17 17 78783 76436 4 925599 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_109 : entry false policyP587k17h17 17 17 76436 74756 4 899475 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_110 : entry false policyP587k17h17 17 17 74756 73445 4 880163 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_111 : entry false policyP587k17h17 17 17 73445 72503 4 864709 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_112 : entry false policyP587k17h17 17 17 72503 71807 4 853379 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_113 : entry false policyP587k17h17 17 17 71807 71306 4 844883 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_114 : entry false policyP587k17h17 17 17 71306 70938 4 838697 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_115 : entry false policyP587k17h17 17 17 70938 70658 4 834117 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_116 : entry false policyP587k17h17 17 17 70658 70435 4 830609 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_117 : entry false policyP587k17h17 17 17 70435 69998 5 827801 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_118 : entry false policyP587k17h17 17 17 69998 69576 5 822261 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_119 : entry false policyP587k17h17 17 17 69576 69125 5 816867 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_120 : entry false policyP587k17h17 17 17 69125 68702 5 811049 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_121 : entry false policyP587k17h17 17 17 68702 68207 5 805541 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_122 : entry false policyP587k17h17 17 17 68207 67691 5 799033 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_123 : entry false policyP587k17h17 17 17 67691 67136 5 792173 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_124 : entry false policyP587k17h17 17 17 67136 66558 5 784707 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_125 : entry false policyP587k17h17 17 17 66558 65954 5 776829 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_126 : entry false policyP587k17h17 17 17 65954 65248 5 768481 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_127 : entry false policyP587k17h17 17 17 65248 64478 5 758567 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_128 : entry false policyP587k17h17 17 17 64478 63687 5 747551 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_129 : entry false policyP587k17h17 17 17 63687 62707 5 736003 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_130 : entry false policyP587k17h17 17 17 62707 61504 5 721345 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_131 : entry false policyP587k17h17 17 17 61504 60116 5 702773 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_132 : entry false policyP587k17h17 17 17 60116 58487 5 680467 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_133 : entry false policyP587k17h17 17 17 58487 56559 5 652907 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_134 : entry false policyP587k17h17 17 17 56559 53979 4 617980 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_135 : entry false policyP587k17h17 17 17 53979 48605 4 566152 95157 1000000 = true := by
  decide +kernel

private theorem partP587k17h17_136 : entry false policyP587k17h17 17 17 48605 35821 4 517562940828 95157 1000000 = true := by
  decide +kernel

private theorem chainP587k17h17_137 : ChainAt false policyP587k17h17 17 17 35821 95157 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 35821) < 95157)

private theorem chainP587k17h17_133 : ChainAt false policyP587k17h17 17 17 58487 95157 1000000 :=
  ChainAt.cons partP587k17h17_133 (ChainAt.cons partP587k17h17_134 (ChainAt.cons partP587k17h17_135 (ChainAt.cons partP587k17h17_136 (chainP587k17h17_137))))

private theorem chainP587k17h17_119 : ChainAt false policyP587k17h17 17 17 69576 95157 1000000 :=
  ChainAt.cons partP587k17h17_119 (ChainAt.cons partP587k17h17_120 (ChainAt.cons partP587k17h17_121 (ChainAt.cons partP587k17h17_122 (ChainAt.cons partP587k17h17_123 (ChainAt.cons partP587k17h17_124 (ChainAt.cons partP587k17h17_125 (ChainAt.cons partP587k17h17_126 (ChainAt.cons partP587k17h17_127 (ChainAt.cons partP587k17h17_128 (ChainAt.cons partP587k17h17_129 (ChainAt.cons partP587k17h17_130 (ChainAt.cons partP587k17h17_131 (ChainAt.cons partP587k17h17_132 (chainP587k17h17_133))))))))))))))

private theorem chainP587k17h17_13 : ChainAt false policyP587k17h17 17 17 86102 0 1000000 :=
  ChainAt.split (mid:=95157) (ChainAt.cons partP587k17h17_14 (ChainAt.cons partP587k17h17_15 (ChainAt.cons partP587k17h17_16 (ChainAt.cons partP587k17h17_17 (ChainAt.cons partP587k17h17_18 (chainP587k17h17_19)))))) (ChainAt.cons partP587k17h17_106 (ChainAt.cons partP587k17h17_107 (ChainAt.cons partP587k17h17_108 (ChainAt.cons partP587k17h17_109 (ChainAt.cons partP587k17h17_110 (ChainAt.cons partP587k17h17_111 (ChainAt.cons partP587k17h17_112 (ChainAt.cons partP587k17h17_113 (ChainAt.cons partP587k17h17_114 (ChainAt.cons partP587k17h17_115 (ChainAt.cons partP587k17h17_116 (ChainAt.cons partP587k17h17_117 (ChainAt.cons partP587k17h17_118 (chainP587k17h17_119))))))))))))))

private theorem coverP587k17h17 : Covers false policyP587k17h17 17 17 :=
  ChainAt.cons partP587k17h17_0 (ChainAt.cons partP587k17h17_1 (ChainAt.cons partP587k17h17_2 (ChainAt.cons partP587k17h17_3 (ChainAt.cons partP587k17h17_4 (ChainAt.cons partP587k17h17_5 (ChainAt.cons partP587k17h17_6 (ChainAt.cons partP587k17h17_7 (ChainAt.cons partP587k17h17_8 (ChainAt.cons partP587k17h17_9 (ChainAt.cons partP587k17h17_10 (ChainAt.cons partP587k17h17_11 (ChainAt.cons partP587k17h17_12 (chainP587k17h17_13)))))))))))))

theorem rangeP587k17h17 : Section false 587 589 17 17 :=
  section_of (p:=9908) (u:=98750) (P:=35241) coverP587k17h17 tollP587k17h17 gainP587k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
