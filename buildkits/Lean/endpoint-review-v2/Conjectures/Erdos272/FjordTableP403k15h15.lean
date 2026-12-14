module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordForceChain

/-! Refined column bounds for boards 403 to 403, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordForceCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyP403k15h15 : Mid.Policy := ⟨403, 403, 39, 15, 13313, 100533, false⟩

private theorem gainP403k15h15 : WorstPoint.Gram.checkGain false 15 28628 403 1 = true := by
  decide +kernel

private theorem tollP403k15h15 : WorstPoint.crestToll policyP403k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP403k15h15_2 : entry false policyP403k15h15 15 15 254000 238498 4 1999 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_3 : entry false policyP403k15h15 15 15 238498 229301 4 5651964103 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_4 : entry false policyP403k15h15 15 15 229301 222292 4 5651926067 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_5 : entry false policyP403k15h15 15 15 222292 215783 4 5651896567 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_6 : entry false policyP403k15h15 15 15 215783 212776 4 5653868751 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_7 : entry false policyP403k15h15 15 15 212776 210406 4 5451855557 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_8 : entry false policyP403k15h15 15 15 210406 208705 4 5451845253 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_10 : entry false policyP403k15h15 15 15 208705 197442 4 5251837621 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_11 : entry false policyP403k15h15 15 15 197442 190764 4 5051787429 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_12 : entry false policyP403k15h15 15 15 190764 186400 4 5051757113 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_13 : entry false policyP403k15h15 15 15 186400 183179 4 4851736815 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_14 : entry false policyP403k15h15 15 15 183179 179203 4 4851721829 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_15 : entry false policyP403k15h15 15 15 179203 176249 4 4851703147 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_16 : entry false policyP403k15h15 15 15 176249 175243 4 4851689133 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_17 : entry false policyP403k15h15 15 15 175243 173505 4 4851684333 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_18 : entry false policyP403k15h15 15 15 173505 172216 4 4851676009 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_20 : entry false policyP403k15h15 15 15 172216 160931 4 4651669609 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_21 : entry false policyP403k15h15 15 15 160931 151934 4 4451614101 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_22 : entry false policyP403k15h15 15 15 151934 144943 4 4451568601 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_23 : entry false policyP403k15h15 15 15 144943 139559 4 4451532307 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_24 : entry false policyP403k15h15 15 15 139559 134883 4 4451503755 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_25 : entry false policyP403k15h15 15 15 134883 130974 4 4451478509 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_26 : entry false policyP403k15h15 15 15 130974 128369 4 4453457067 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_27 : entry false policyP403k15h15 15 15 128369 126069 4 4453442599 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_28 : entry false policyP403k15h15 15 15 126069 124264 4 4453429701 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_29 : entry false policyP403k15h15 15 15 124264 121524 4 4473419517 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_30 : entry false policyP403k15h15 15 15 121524 117461 4 4473403885 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_31 : entry false policyP403k15h15 15 15 117461 113807 4 4473380377 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_32 : entry false policyP403k15h15 15 15 113807 110292 4 4473358885 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_33 : entry false policyP403k15h15 15 15 110292 107667 4 4473337883 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_34 : entry false policyP403k15h15 15 15 107667 105430 4 4473321979 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_35 : entry false policyP403k15h15 15 15 105430 103845 4 4473308273 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_36 : entry false policyP403k15h15 15 15 103845 102856 4 4473298473 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_38 : entry false policyP403k15h15 15 15 102856 96593 4 4273292121 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_39 : entry false policyP403k15h15 15 15 96593 91062 5 4273252451 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_40 : entry false policyP403k15h15 15 15 91062 87095 5 4273216333 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_41 : entry false policyP403k15h15 15 15 87095 83771 5 4273189749 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_42 : entry false policyP403k15h15 15 15 83771 80817 5 4295167025 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_43 : entry false policyP403k15h15 15 15 80817 78442 5 4295146429 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_44 : entry false policyP403k15h15 15 15 78442 76759 4 9008713675829966 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_45 : entry false policyP403k15h15 15 15 76759 74433 4 8794720089824512 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_46 : entry false policyP403k15h15 15 15 74433 71170 4 8500728997816794 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_47 : entry false policyP403k15h15 15 15 71170 66483 4 8084741567805592 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_48 : entry false policyP403k15h15 15 15 66483 59914 4 7488759787788670 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_49 : entry false policyP403k15h15 15 15 59914 50998 4 6652785657763098 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_50 : entry false policyP403k15h15 15 15 50998 38843 4 5512821413724210 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_51 : entry false policyP403k15h15 15 15 38843 21859 4 3936871405660814 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_52 : entry false policyP403k15h15 15 15 21859 0 3 970001940597362 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_41 : ChainAt false policyP403k15h15 15 15 87095 0 31250 :=
  ChainAt.cons partP403k15h15_41 (ChainAt.cons partP403k15h15_42 (ChainAt.cons partP403k15h15_43 (ChainAt.cons partP403k15h15_44 (ChainAt.cons partP403k15h15_45 (ChainAt.cons partP403k15h15_46 (ChainAt.cons partP403k15h15_47 (ChainAt.cons partP403k15h15_48 (ChainAt.cons partP403k15h15_49 (ChainAt.cons partP403k15h15_50 (ChainAt.cons partP403k15h15_51 (ChainAt.endAt partP403k15h15_52)))))))))))

private theorem partP403k15h15_53 : entry false policyP403k15h15 15 15 102856 97856 4 4473255021 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_54 : entry false policyP403k15h15 15 15 97856 94504 4 4475220715 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_55 : entry false policyP403k15h15 15 15 94504 92006 4 4475197129 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_56 : entry false policyP403k15h15 15 15 92006 90705 4 4475179225 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_57 : entry false policyP403k15h15 15 15 90705 89475 4 4475169785 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_58 : entry false policyP403k15h15 15 15 89475 87990 5 4475160785 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_59 : entry false policyP403k15h15 15 15 87990 86931 5 4475149819 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_61 : entry false policyP403k15h15 15 15 86931 82622 5 4495141951 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_62 : entry false policyP403k15h15 15 15 82622 78920 5 4495109231 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_63 : entry false policyP403k15h15 15 15 78920 76411 4 8384592805660200 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_64 : entry false policyP403k15h15 15 15 76411 72939 4 8058602179649792 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_65 : entry false policyP403k15h15 15 15 72939 67949 4 7606615231634776 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_66 : entry false policyP403k15h15 15 15 67949 60876 4 6952634153611810 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_67 : entry false policyP403k15h15 15 15 60876 50957 4 6020661329575992 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_68 : entry false policyP403k15h15 15 15 50957 36974 4 4696700153517422 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_69 : entry false policyP403k15h15 15 15 36974 17009 4 2782756385408888 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_70 : entry false policyP403k15h15 15 15 17009 0 2 228902 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_71 : entry false policyP403k15h15 15 15 86931 83966 5 4495115513 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_72 : entry false policyP403k15h15 15 15 83966 81515 5 4495091803 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_73 : entry false policyP403k15h15 15 15 81515 79692 5 4495071765 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_74 : entry false policyP403k15h15 15 15 79692 78017 5 4495056589 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_75 : entry false policyP403k15h15 15 15 78017 76728 5 4495042427 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_76 : entry false policyP403k15h15 15 15 76728 75374 4 7622541743561008 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_77 : entry false policyP403k15h15 15 15 75374 73447 4 7444546771554468 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_78 : entry false policyP403k15h15 15 15 73447 70672 4 7190553947544918 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_79 : entry false policyP403k15h15 15 15 70672 66869 4 6824564335530642 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_80 : entry false policyP403k15h15 15 15 66869 61575 4 6320578667509962 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_81 : entry false policyP403k15h15 15 15 61575 54149 4 5614598809478704 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_82 : entry false policyP403k15h15 15 15 54149 43832 4 4614627451428816 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_83 : entry false policyP403k15h15 15 15 43832 29227 4 3204668031342456 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_84 : entry false policyP403k15h15 15 15 29227 5358 4 932001864418150 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_85 : ChainAt false policyP403k15h15 15 15 5358 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 5358) < 46875)

private theorem chainP403k15h15_80 : ChainAt false policyP403k15h15 15 15 66869 46875 62500 :=
  ChainAt.cons partP403k15h15_80 (ChainAt.cons partP403k15h15_81 (ChainAt.cons partP403k15h15_82 (ChainAt.cons partP403k15h15_83 (ChainAt.cons partP403k15h15_84 (chainP403k15h15_85)))))

private theorem chainP403k15h15_60 : ChainAt false policyP403k15h15 15 15 86931 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP403k15h15_61 (ChainAt.cons partP403k15h15_62 (ChainAt.cons partP403k15h15_63 (ChainAt.cons partP403k15h15_64 (ChainAt.cons partP403k15h15_65 (ChainAt.cons partP403k15h15_66 (ChainAt.cons partP403k15h15_67 (ChainAt.cons partP403k15h15_68 (ChainAt.cons partP403k15h15_69 (ChainAt.endAt partP403k15h15_70)))))))))) (ChainAt.cons partP403k15h15_71 (ChainAt.cons partP403k15h15_72 (ChainAt.cons partP403k15h15_73 (ChainAt.cons partP403k15h15_74 (ChainAt.cons partP403k15h15_75 (ChainAt.cons partP403k15h15_76 (ChainAt.cons partP403k15h15_77 (ChainAt.cons partP403k15h15_78 (ChainAt.cons partP403k15h15_79 (chainP403k15h15_80))))))))))

private theorem chainP403k15h15_56 : ChainAt false policyP403k15h15 15 15 92006 31250 62500 :=
  ChainAt.cons partP403k15h15_56 (ChainAt.cons partP403k15h15_57 (ChainAt.cons partP403k15h15_58 (ChainAt.cons partP403k15h15_59 (chainP403k15h15_60))))

private theorem chainP403k15h15_37 : ChainAt false policyP403k15h15 15 15 102856 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP403k15h15_38 (ChainAt.cons partP403k15h15_39 (ChainAt.cons partP403k15h15_40 (chainP403k15h15_41)))) (ChainAt.cons partP403k15h15_53 (ChainAt.cons partP403k15h15_54 (ChainAt.cons partP403k15h15_55 (chainP403k15h15_56))))

private theorem chainP403k15h15_27 : ChainAt false policyP403k15h15 15 15 128369 0 62500 :=
  ChainAt.cons partP403k15h15_27 (ChainAt.cons partP403k15h15_28 (ChainAt.cons partP403k15h15_29 (ChainAt.cons partP403k15h15_30 (ChainAt.cons partP403k15h15_31 (ChainAt.cons partP403k15h15_32 (ChainAt.cons partP403k15h15_33 (ChainAt.cons partP403k15h15_34 (ChainAt.cons partP403k15h15_35 (ChainAt.cons partP403k15h15_36 (chainP403k15h15_37))))))))))

private theorem partP403k15h15_86 : entry false policyP403k15h15 15 15 172216 158540 4 4851641863 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_87 : entry false policyP403k15h15 15 15 158540 147575 4 4651567225 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_88 : entry false policyP403k15h15 15 15 147575 139078 4 4651504625 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_89 : entry false policyP403k15h15 15 15 139078 130889 4 4651454073 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_90 : entry false policyP403k15h15 15 15 130889 122143 4 4853403653 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_91 : entry false policyP403k15h15 15 15 122143 115859 4 4873347273 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_92 : entry false policyP403k15h15 15 15 115859 111055 4 4873305075 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_93 : entry false policyP403k15h15 15 15 111055 107187 4 4673271557 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_94 : entry false policyP403k15h15 15 15 107187 104241 4 4673244005 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_95 : entry false policyP403k15h15 15 15 104241 102170 4 4673222553 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_96 : entry false policyP403k15h15 15 15 102170 100654 4 4673207215 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_97 : entry false policyP403k15h15 15 15 100654 99668 4 4673195847 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_99 : entry false policyP403k15h15 15 15 99668 95517 4 4473188187 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_100 : entry false policyP403k15h15 15 15 95517 92310 5 4473156187 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_101 : entry false policyP403k15h15 15 15 92310 89723 5 4675130961 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_102 : entry false policyP403k15h15 15 15 89723 87249 5 4675109967 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_103 : entry false policyP403k15h15 15 15 87249 85285 5 4695089479 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_104 : entry false policyP403k15h15 15 15 85285 83895 5 4695072877 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_105 : entry false policyP403k15h15 15 15 83895 82616 5 4695060949 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_106 : entry false policyP403k15h15 15 15 82616 81498 5 4695049835 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_108 : entry false policyP403k15h15 15 15 81498 77808 5 4495039809 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_109 : entry false policyP403k15h15 15 15 77808 74765 5 4495006593 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_110 : entry false policyP403k15h15 15 15 74765 72732 5 4494978217 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_111 : entry false policyP403k15h15 15 15 72732 70500 4 6620497649445248 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_112 : entry false policyP403k15h15 15 15 70500 67455 4 6322505933431874 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_113 : entry false policyP403k15h15 15 15 67455 63182 4 5916517297412682 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_114 : entry false policyP403k15h15 15 15 63182 57126 4 5340533357383646 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_115 : entry false policyP403k15h15 15 15 57126 48721 4 4522556377337326 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_116 : entry false policyP403k15h15 15 15 48721 37058 4 3372588821258736 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_117 : entry false policyP403k15h15 15 15 37058 18817 4 1604003208461078 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_118 : ChainAt false policyP403k15h15 15 15 18817 62500 78125 :=
  ChainAt.close (by decide +kernel : min 78125 (Maple.exteriorCost 18817) < 62500)

private theorem partP403k15h15_119 : entry false policyP403k15h15 15 15 81498 77285 5 4695004625 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_120 : entry false policyP403k15h15 15 15 77285 74141 5 4694963425 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_121 : entry false policyP403k15h15 15 15 74141 71604 5 4694931237 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_122 : entry false policyP403k15h15 15 15 71604 69684 5 4694904241 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_123 : entry false policyP403k15h15 15 15 69684 68234 5 4694883133 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_124 : entry false policyP403k15h15 15 15 68234 66386 4 5544455667312200 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_125 : entry false policyP403k15h15 15 15 66386 63828 4 5296462527297886 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_126 : entry false policyP403k15h15 15 15 63828 60245 4 4950472061276946 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_127 : entry false policyP403k15h15 15 15 60245 55348 4 4464485499245056 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_128 : entry false policyP403k15h15 15 15 55348 48624 4 3796504031195322 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_129 : entry false policyP403k15h15 15 15 48624 39145 4 2870529793109360 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_130 : entry false policyP403k15h15 15 15 39145 18866 4 1628566918886960 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_131 : ChainAt false policyP403k15h15 15 15 18866 78125 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 18866) < 78125)

private theorem chainP403k15h15_107 : ChainAt false policyP403k15h15 15 15 81498 62500 93750 :=
  ChainAt.split (mid:=78125) (ChainAt.cons partP403k15h15_108 (ChainAt.cons partP403k15h15_109 (ChainAt.cons partP403k15h15_110 (ChainAt.cons partP403k15h15_111 (ChainAt.cons partP403k15h15_112 (ChainAt.cons partP403k15h15_113 (ChainAt.cons partP403k15h15_114 (ChainAt.cons partP403k15h15_115 (ChainAt.cons partP403k15h15_116 (ChainAt.cons partP403k15h15_117 (chainP403k15h15_118))))))))))) (ChainAt.cons partP403k15h15_119 (ChainAt.cons partP403k15h15_120 (ChainAt.cons partP403k15h15_121 (ChainAt.cons partP403k15h15_122 (ChainAt.cons partP403k15h15_123 (ChainAt.cons partP403k15h15_124 (ChainAt.cons partP403k15h15_125 (ChainAt.cons partP403k15h15_126 (ChainAt.cons partP403k15h15_127 (ChainAt.cons partP403k15h15_128 (ChainAt.cons partP403k15h15_129 (ChainAt.cons partP403k15h15_130 (chainP403k15h15_131)))))))))))))

private theorem partP403k15h15_132 : entry false policyP403k15h15 15 15 99668 94673 4 4673135175 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_133 : entry false policyP403k15h15 15 15 94673 90763 5 4675091561 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_134 : entry false policyP403k15h15 15 15 90763 87730 5 4875056075 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_135 : entry false policyP403k15h15 15 15 87730 84985 5 4675027137 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_136 : entry false policyP403k15h15 15 15 84985 82653 5 4695000263 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_137 : entry false policyP403k15h15 15 15 82653 80966 5 4694976685 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_138 : entry false policyP403k15h15 15 15 80966 79348 5 4694959175 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_139 : entry false policyP403k15h15 15 15 79348 78115 5 4694941995 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_140 : entry false policyP403k15h15 15 15 78115 76856 5 4894928831 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_142 : entry false policyP403k15h15 15 15 76856 72553 5 4694914729 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_143 : entry false policyP403k15h15 15 15 72553 69218 5 4694865031 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_144 : entry false policyP403k15h15 15 15 69218 66523 5 4694823809 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_145 : entry false policyP403k15h15 15 15 66523 64258 5 4694788401 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_146 : entry false policyP403k15h15 15 15 64258 61862 4 4536412021159704 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_147 : entry false policyP403k15h15 15 15 61862 58483 4 4210420909133554 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_148 : entry false policyP403k15h15 15 15 58483 53799 4 3748433519092254 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_149 : entry false policyP403k15h15 15 15 53799 47065 4 3106451149022564 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_150 : entry false policyP403k15h15 15 15 47065 32738 4 2256476962862646 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_151 : ChainAt false policyP403k15h15 15 15 32738 93750 109375 :=
  ChainAt.close (by decide +kernel : min 109375 (Maple.exteriorCost 32738) < 93750)

private theorem partP403k15h15_152 : entry false policyP403k15h15 15 15 76856 73079 5 4894863113 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_153 : entry false policyP403k15h15 15 15 73079 69990 5 4894813553 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_154 : entry false policyP403k15h15 15 15 69990 67531 5 4894769655 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_155 : entry false policyP403k15h15 15 15 67531 65295 5 4894731983 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_156 : entry false policyP403k15h15 15 15 65295 63270 5 4894695091 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_157 : entry false policyP403k15h15 15 15 63270 61385 5 4894658961 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_158 : entry false policyP403k15h15 15 15 61385 59134 4 3678364564978352 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_159 : entry false policyP403k15h15 15 15 59134 55757 4 3370372892938230 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_160 : entry false policyP403k15h15 15 15 55757 47996 4 2964385574861240 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_161 : ChainAt false policyP403k15h15 15 15 47996 109375 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 47996) < 109375)

private theorem chainP403k15h15_141 : ChainAt false policyP403k15h15 15 15 76856 93750 125000 :=
  ChainAt.split (mid:=109375) (ChainAt.cons partP403k15h15_142 (ChainAt.cons partP403k15h15_143 (ChainAt.cons partP403k15h15_144 (ChainAt.cons partP403k15h15_145 (ChainAt.cons partP403k15h15_146 (ChainAt.cons partP403k15h15_147 (ChainAt.cons partP403k15h15_148 (ChainAt.cons partP403k15h15_149 (ChainAt.cons partP403k15h15_150 (chainP403k15h15_151)))))))))) (ChainAt.cons partP403k15h15_152 (ChainAt.cons partP403k15h15_153 (ChainAt.cons partP403k15h15_154 (ChainAt.cons partP403k15h15_155 (ChainAt.cons partP403k15h15_156 (ChainAt.cons partP403k15h15_157 (ChainAt.cons partP403k15h15_158 (ChainAt.cons partP403k15h15_159 (ChainAt.cons partP403k15h15_160 (chainP403k15h15_161))))))))))

private theorem chainP403k15h15_140 : ChainAt false policyP403k15h15 15 15 78115 93750 125000 :=
  ChainAt.cons partP403k15h15_140 (chainP403k15h15_141)

private theorem chainP403k15h15_98 : ChainAt false policyP403k15h15 15 15 99668 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP403k15h15_99 (ChainAt.cons partP403k15h15_100 (ChainAt.cons partP403k15h15_101 (ChainAt.cons partP403k15h15_102 (ChainAt.cons partP403k15h15_103 (ChainAt.cons partP403k15h15_104 (ChainAt.cons partP403k15h15_105 (ChainAt.cons partP403k15h15_106 (chainP403k15h15_107))))))))) (ChainAt.cons partP403k15h15_132 (ChainAt.cons partP403k15h15_133 (ChainAt.cons partP403k15h15_134 (ChainAt.cons partP403k15h15_135 (ChainAt.cons partP403k15h15_136 (ChainAt.cons partP403k15h15_137 (ChainAt.cons partP403k15h15_138 (ChainAt.cons partP403k15h15_139 (chainP403k15h15_140)))))))))

private theorem chainP403k15h15_93 : ChainAt false policyP403k15h15 15 15 111055 62500 125000 :=
  ChainAt.cons partP403k15h15_93 (ChainAt.cons partP403k15h15_94 (ChainAt.cons partP403k15h15_95 (ChainAt.cons partP403k15h15_96 (ChainAt.cons partP403k15h15_97 (chainP403k15h15_98)))))

private theorem chainP403k15h15_19 : ChainAt false policyP403k15h15 15 15 172216 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP403k15h15_20 (ChainAt.cons partP403k15h15_21 (ChainAt.cons partP403k15h15_22 (ChainAt.cons partP403k15h15_23 (ChainAt.cons partP403k15h15_24 (ChainAt.cons partP403k15h15_25 (ChainAt.cons partP403k15h15_26 (chainP403k15h15_27)))))))) (ChainAt.cons partP403k15h15_86 (ChainAt.cons partP403k15h15_87 (ChainAt.cons partP403k15h15_88 (ChainAt.cons partP403k15h15_89 (ChainAt.cons partP403k15h15_90 (ChainAt.cons partP403k15h15_91 (ChainAt.cons partP403k15h15_92 (chainP403k15h15_93))))))))

private theorem chainP403k15h15_13 : ChainAt false policyP403k15h15 15 15 186400 0 125000 :=
  ChainAt.cons partP403k15h15_13 (ChainAt.cons partP403k15h15_14 (ChainAt.cons partP403k15h15_15 (ChainAt.cons partP403k15h15_16 (ChainAt.cons partP403k15h15_17 (ChainAt.cons partP403k15h15_18 (chainP403k15h15_19))))))

private theorem partP403k15h15_162 : entry false policyP403k15h15 15 15 208705 194289 4 5451810219 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_163 : entry false policyP403k15h15 15 15 194289 184154 4 5251733725 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_164 : entry false policyP403k15h15 15 15 184154 174596 4 5051677431 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_165 : entry false policyP403k15h15 15 15 174596 168155 4 5051622417 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_166 : entry false policyP403k15h15 15 15 168155 162361 4 4851583853 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_167 : entry false policyP403k15h15 15 15 162361 158112 4 4851548369 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_168 : entry false policyP403k15h15 15 15 158112 154242 4 4851521713 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_169 : entry false policyP403k15h15 15 15 154242 150884 4 4851496935 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_170 : entry false policyP403k15h15 15 15 150884 145401 4 4851475025 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_171 : entry false policyP403k15h15 15 15 145401 139187 4 4851438375 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_172 : entry false policyP403k15h15 15 15 139187 134001 4 4853395413 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_173 : entry false policyP403k15h15 15 15 134001 129857 4 4853358269 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_174 : entry false policyP403k15h15 15 15 129857 126379 4 5053327861 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_175 : entry false policyP403k15h15 15 15 126379 124039 4 5053301479 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_176 : entry false policyP403k15h15 15 15 124039 122080 4 5053283345 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_177 : entry false policyP403k15h15 15 15 122080 121060 4 5053267913 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_178 : entry false policyP403k15h15 15 15 121060 119972 4 5053259783 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_180 : entry false policyP403k15h15 15 15 119972 112807 4 4873250859 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_181 : entry false policyP403k15h15 15 15 112807 107055 4 4875191225 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_182 : entry false policyP403k15h15 15 15 107055 103273 4 4875140433 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_183 : entry false policyP403k15h15 15 15 103273 100272 4 4875105375 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_184 : entry false policyP403k15h15 15 15 100272 98191 4 4875076487 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_185 : entry false policyP403k15h15 15 15 98191 96805 4 4875055839 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_186 : entry false policyP403k15h15 15 15 96805 95704 4 4875041783 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_188 : entry false policyP403k15h15 15 15 95704 91483 5 4675030237 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_189 : entry false policyP403k15h15 15 15 91483 87713 5 4874985291 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_190 : entry false policyP403k15h15 15 15 87713 84096 5 4894942471 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_191 : entry false policyP403k15h15 15 15 84096 81050 5 4894898673 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_192 : entry false policyP403k15h15 15 15 81050 78337 5 4894859313 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_193 : entry false policyP403k15h15 15 15 78337 75460 5 4894821939 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_194 : entry false policyP403k15h15 15 15 75460 72854 5 4894779377 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_195 : entry false policyP403k15h15 15 15 72854 70399 5 4894737561 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_196 : entry false policyP403k15h15 15 15 70399 67711 5 4894694503 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_197 : entry false policyP403k15h15 15 15 67711 63962 5 4896641835 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_198 : entry false policyP403k15h15 15 15 63962 58929 5 4896552971 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_199 : entry false policyP403k15h15 15 15 58929 49061 4 3010316114641344 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_200 : ChainAt false policyP403k15h15 15 15 49061 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 49061) < 125000)

private theorem chainP403k15h15_193 : ChainAt false policyP403k15h15 15 15 78337 125000 156250 :=
  ChainAt.cons partP403k15h15_193 (ChainAt.cons partP403k15h15_194 (ChainAt.cons partP403k15h15_195 (ChainAt.cons partP403k15h15_196 (ChainAt.cons partP403k15h15_197 (ChainAt.cons partP403k15h15_198 (ChainAt.cons partP403k15h15_199 (chainP403k15h15_200)))))))

private theorem partP403k15h15_201 : entry false policyP403k15h15 15 15 95704 89391 5 4874937941 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_202 : entry false policyP403k15h15 15 15 89391 82843 5 4874849549 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_203 : entry false policyP403k15h15 15 15 82843 75930 5 5094738703 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_204 : entry false policyP403k15h15 15 15 75930 65187 5 5096572671 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_205 : ChainAt false policyP403k15h15 15 15 65187 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 65187) < 156250)

private theorem chainP403k15h15_187 : ChainAt false policyP403k15h15 15 15 95704 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP403k15h15_188 (ChainAt.cons partP403k15h15_189 (ChainAt.cons partP403k15h15_190 (ChainAt.cons partP403k15h15_191 (ChainAt.cons partP403k15h15_192 (chainP403k15h15_193)))))) (ChainAt.cons partP403k15h15_201 (ChainAt.cons partP403k15h15_202 (ChainAt.cons partP403k15h15_203 (ChainAt.cons partP403k15h15_204 (chainP403k15h15_205)))))

private theorem partP403k15h15_206 : entry false policyP403k15h15 15 15 119972 110383 4 5075133525 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_207 : entry false policyP403k15h15 15 15 110383 102787 4 5075022847 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_208 : entry false policyP403k15h15 15 15 102787 95420 4 5074919133 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_209 : entry false policyP403k15h15 15 15 95420 84304 5 5074794155 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_210 : ChainAt false policyP403k15h15 15 15 84304 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 84304) < 187500)

private theorem chainP403k15h15_179 : ChainAt false policyP403k15h15 15 15 119972 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP403k15h15_180 (ChainAt.cons partP403k15h15_181 (ChainAt.cons partP403k15h15_182 (ChainAt.cons partP403k15h15_183 (ChainAt.cons partP403k15h15_184 (ChainAt.cons partP403k15h15_185 (ChainAt.cons partP403k15h15_186 (chainP403k15h15_187)))))))) (ChainAt.cons partP403k15h15_206 (ChainAt.cons partP403k15h15_207 (ChainAt.cons partP403k15h15_208 (ChainAt.cons partP403k15h15_209 (chainP403k15h15_210)))))

private theorem chainP403k15h15_165 : ChainAt false policyP403k15h15 15 15 174596 125000 250000 :=
  ChainAt.cons partP403k15h15_165 (ChainAt.cons partP403k15h15_166 (ChainAt.cons partP403k15h15_167 (ChainAt.cons partP403k15h15_168 (ChainAt.cons partP403k15h15_169 (ChainAt.cons partP403k15h15_170 (ChainAt.cons partP403k15h15_171 (ChainAt.cons partP403k15h15_172 (ChainAt.cons partP403k15h15_173 (ChainAt.cons partP403k15h15_174 (ChainAt.cons partP403k15h15_175 (ChainAt.cons partP403k15h15_176 (ChainAt.cons partP403k15h15_177 (ChainAt.cons partP403k15h15_178 (chainP403k15h15_179))))))))))))))

private theorem chainP403k15h15_9 : ChainAt false policyP403k15h15 15 15 208705 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP403k15h15_10 (ChainAt.cons partP403k15h15_11 (ChainAt.cons partP403k15h15_12 (chainP403k15h15_13)))) (ChainAt.cons partP403k15h15_162 (ChainAt.cons partP403k15h15_163 (ChainAt.cons partP403k15h15_164 (chainP403k15h15_165))))

private theorem partP403k15h15_211 : entry false policyP403k15h15 15 15 254000 223794 4 1999 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_212 : entry false policyP403k15h15 15 15 223794 209340 4 5653863689 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_213 : entry false policyP403k15h15 15 15 209340 200809 4 5653775343 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_214 : entry false policyP403k15h15 15 15 200809 193752 4 5653720177 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_215 : entry false policyP403k15h15 15 15 193752 189684 4 5651672561 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_216 : entry false policyP403k15h15 15 15 189684 186799 4 5453644007 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_217 : entry false policyP403k15h15 15 15 186799 185395 4 5453623461 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_218 : entry false policyP403k15h15 15 15 185395 184237 4 5453613323 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_219 : entry false policyP403k15h15 15 15 184237 179170 4 5453604891 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_220 : entry false policyP403k15h15 15 15 179170 172274 4 5253567003 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_221 : entry false policyP403k15h15 15 15 172274 161460 4 5253513441 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_222 : entry false policyP403k15h15 15 15 161460 148855 4 5253423139 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_223 : entry false policyP403k15h15 15 15 148855 135484 4 5253305037 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_224 : entry false policyP403k15h15 15 15 135484 120590 4 5255156587 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_225 : entry false policyP403k15h15 15 15 120590 104056 4 5274933879 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_226 : ChainAt false policyP403k15h15 15 15 104056 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 104056) < 250000)

private theorem chainP403k15h15_222 : ChainAt false policyP403k15h15 15 15 161460 250000 500000 :=
  ChainAt.cons partP403k15h15_222 (ChainAt.cons partP403k15h15_223 (ChainAt.cons partP403k15h15_224 (ChainAt.cons partP403k15h15_225 (chainP403k15h15_226))))

private theorem chainP403k15h15_1 : ChainAt false policyP403k15h15 15 15 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP403k15h15_2 (ChainAt.cons partP403k15h15_3 (ChainAt.cons partP403k15h15_4 (ChainAt.cons partP403k15h15_5 (ChainAt.cons partP403k15h15_6 (ChainAt.cons partP403k15h15_7 (ChainAt.cons partP403k15h15_8 (chainP403k15h15_9)))))))) (ChainAt.cons partP403k15h15_211 (ChainAt.cons partP403k15h15_212 (ChainAt.cons partP403k15h15_213 (ChainAt.cons partP403k15h15_214 (ChainAt.cons partP403k15h15_215 (ChainAt.cons partP403k15h15_216 (ChainAt.cons partP403k15h15_217 (ChainAt.cons partP403k15h15_218 (ChainAt.cons partP403k15h15_219 (ChainAt.cons partP403k15h15_220 (ChainAt.cons partP403k15h15_221 (chainP403k15h15_222))))))))))))

private theorem partP403k15h15_227 : entry false policyP403k15h15 15 15 254000 228688 4 1999 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_228 : entry false policyP403k15h15 15 15 228688 197791 4 1816795 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP403k15h15_229 : entry false policyP403k15h15 15 15 197791 163865 4 1410781 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP403k15h15_230 : ChainAt false policyP403k15h15 15 15 163865 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 163865) < 500000)

private theorem chainP403k15h15_0 : ChainAt false policyP403k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainP403k15h15_1) (ChainAt.cons partP403k15h15_227 (ChainAt.cons partP403k15h15_228 (ChainAt.cons partP403k15h15_229 (chainP403k15h15_230))))

private theorem coverP403k15h15 : Covers false policyP403k15h15 15 15 :=
  chainP403k15h15_0

theorem rangeP403k15h15 : Section false 403 403 15 15 :=
  section_of (N:=403) (M:=403) (k:=15) (H:=15) (p:=13313) (u:=100533) (P:=28628) coverP403k15h15 tollP403k15h15 gainP403k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordForceCheck
