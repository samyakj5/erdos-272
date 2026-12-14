module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordForceChain

/-! Refined column bounds for boards 401 to 401, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordForceCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyP401k16h16 : Mid.Policy := ⟨401, 401, 39, 16, 13770, 101407, false⟩

private theorem gainP401k16h16 : WorstPoint.Gram.checkGain false 16 29913 401 1 = true := by
  decide +kernel

private theorem tollP401k16h16 : WorstPoint.crestToll policyP401k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP401k16h16_2 : entry false policyP401k16h16 16 16 254000 234566 4 6054006055 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_3 : entry false policyP401k16h16 16 16 234566 229249 4 6055948337 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_4 : entry false policyP401k16h16 16 16 229249 226246 4 5853926053 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_5 : entry false policyP401k16h16 16 16 226246 220898 4 6055913669 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_6 : entry false policyP401k16h16 16 16 220898 218734 4 5851890843 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_7 : entry false policyP401k16h16 16 16 218734 216516 4 5653881415 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_9 : entry false policyP401k16h16 16 16 216516 205822 4 5453871705 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_10 : entry false policyP401k16h16 16 16 205822 199363 4 5253824959 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_11 : entry false policyP401k16h16 16 16 199363 196128 4 5253796257 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_12 : entry false policyP401k16h16 16 16 196128 194023 4 5253781707 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_14 : entry false policyP401k16h16 16 16 194023 183202 4 5053771975 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_15 : entry false policyP401k16h16 16 16 183202 174025 4 4851721937 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_16 : entry false policyP401k16h16 16 16 174025 167910 4 4853678507 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_17 : entry false policyP401k16h16 16 16 167910 163645 4 4651648725 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_18 : entry false policyP401k16h16 16 16 163645 159873 4 4651627775 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_19 : entry false policyP401k16h16 16 16 159873 157188 4 4651609017 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_20 : entry false policyP401k16h16 16 16 157188 154863 4 4651595529 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_21 : entry false policyP401k16h16 16 16 154863 152701 4 4653583759 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_23 : entry false policyP401k16h16 16 16 152701 141983 4 4451572531 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_24 : entry false policyP401k16h16 16 16 141983 133813 4 4473516699 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_25 : entry false policyP401k16h16 16 16 133813 127903 5 4473472693 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_26 : entry false policyP401k16h16 16 16 127903 123115 5 4473440015 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_27 : entry false policyP401k16h16 16 16 123115 119218 5 4473412983 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_28 : entry false policyP401k16h16 16 16 119218 114814 5 4473390593 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_29 : entry false policyP401k16h16 16 16 114814 108827 4 12628571529919270 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_30 : entry false policyP401k16h16 16 16 108827 100846 4 11920592821905458 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_31 : entry false policyP401k16h16 16 16 100846 89690 4 10978621599885872 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_32 : entry false policyP401k16h16 16 16 89690 75219 4 9662662605855874 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_33 : entry false policyP401k16h16 16 16 75219 56262 4 7952717233811324 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_34 : entry false policyP401k16h16 16 16 56262 32909 4 5702791475739558 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_35 : entry false policyP401k16h16 16 16 32909 2874 4 2748005496733382 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_36 : entry false policyP401k16h16 16 16 2874 0 2 219440 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_27 : ChainAt false policyP401k16h16 16 16 123115 0 31250 :=
  ChainAt.cons partP401k16h16_27 (ChainAt.cons partP401k16h16_28 (ChainAt.cons partP401k16h16_29 (ChainAt.cons partP401k16h16_30 (ChainAt.cons partP401k16h16_31 (ChainAt.cons partP401k16h16_32 (ChainAt.cons partP401k16h16_33 (ChainAt.cons partP401k16h16_34 (ChainAt.cons partP401k16h16_35 (ChainAt.endAt partP401k16h16_36)))))))))

private theorem partP401k16h16_37 : entry false policyP401k16h16 16 16 152701 144569 4 4653554423 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_38 : entry false policyP401k16h16 16 16 144569 139050 4 4653509865 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_39 : entry false policyP401k16h16 16 16 139050 134906 4 4673478839 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_40 : entry false policyP401k16h16 16 16 134906 132266 4 4673455071 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_41 : entry false policyP401k16h16 16 16 132266 129719 4 4673439713 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_42 : entry false policyP401k16h16 16 16 129719 127508 4 4675424733 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_43 : entry false policyP401k16h16 16 16 127508 126233 4 4675411591 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_44 : entry false policyP401k16h16 16 16 126233 123840 5 4673403953 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_45 : entry false policyP401k16h16 16 16 123840 122035 5 4675389501 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_46 : entry false policyP401k16h16 16 16 122035 120927 5 4675378493 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_48 : entry false policyP401k16h16 16 16 120927 116670 5 4675371691 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_49 : entry false policyP401k16h16 16 16 116670 111049 4 12258448571776852 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_50 : entry false policyP401k16h16 16 16 111049 103312 4 11586468155761280 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_51 : entry false policyP401k16h16 16 16 103312 93044 4 10664495455738418 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_52 : entry false policyP401k16h16 16 16 93044 79174 4 9438532315705102 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_53 : entry false policyP401k16h16 16 16 79174 61283 4 7770583297653320 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_54 : entry false policyP401k16h16 16 16 61283 38892 4 5586651237570142 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_55 : entry false policyP401k16h16 16 16 38892 9969 4 2758740057418132 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_56 : ChainAt false policyP401k16h16 16 16 9969 31250 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 9969) < 31250)

private theorem chainP401k16h16_55 : ChainAt false policyP401k16h16 16 16 38892 31250 46875 :=
  ChainAt.cons partP401k16h16_55 (chainP401k16h16_56)

private theorem partP401k16h16_57 : entry false policyP401k16h16 16 16 120927 116814 5 4675355873 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_58 : entry false policyP401k16h16 16 16 116814 113577 4 11854390169702958 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_59 : entry false policyP401k16h16 16 16 113577 108876 4 11466401331693198 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_60 : entry false policyP401k16h16 16 16 108876 102369 4 10904417661678454 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_61 : entry false policyP401k16h16 16 16 102369 93660 4 10122440495656816 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_62 : entry false policyP401k16h16 16 16 93660 82134 4 9072471497625294 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_63 : entry false policyP401k16h16 16 16 82134 66952 4 7674513331578026 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_64 : entry false policyP401k16h16 16 16 66952 47977 4 5812569927502520 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_65 : entry false policyP401k16h16 16 16 47977 23933 4 3430643237372134 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_66 : entry false policyP401k16h16 16 16 23933 0 3 202802787030630 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_64 : ChainAt false policyP401k16h16 16 16 66952 46875 62500 :=
  ChainAt.cons partP401k16h16_64 (ChainAt.cons partP401k16h16_65 (ChainAt.endAt partP401k16h16_66))

private theorem chainP401k16h16_47 : ChainAt false policyP401k16h16 16 16 120927 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP401k16h16_48 (ChainAt.cons partP401k16h16_49 (ChainAt.cons partP401k16h16_50 (ChainAt.cons partP401k16h16_51 (ChainAt.cons partP401k16h16_52 (ChainAt.cons partP401k16h16_53 (ChainAt.cons partP401k16h16_54 (chainP401k16h16_55)))))))) (ChainAt.cons partP401k16h16_57 (ChainAt.cons partP401k16h16_58 (ChainAt.cons partP401k16h16_59 (ChainAt.cons partP401k16h16_60 (ChainAt.cons partP401k16h16_61 (ChainAt.cons partP401k16h16_62 (ChainAt.cons partP401k16h16_63 (chainP401k16h16_64))))))))

private theorem chainP401k16h16_41 : ChainAt false policyP401k16h16 16 16 132266 31250 62500 :=
  ChainAt.cons partP401k16h16_41 (ChainAt.cons partP401k16h16_42 (ChainAt.cons partP401k16h16_43 (ChainAt.cons partP401k16h16_44 (ChainAt.cons partP401k16h16_45 (ChainAt.cons partP401k16h16_46 (chainP401k16h16_47))))))

private theorem chainP401k16h16_22 : ChainAt false policyP401k16h16 16 16 152701 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP401k16h16_23 (ChainAt.cons partP401k16h16_24 (ChainAt.cons partP401k16h16_25 (ChainAt.cons partP401k16h16_26 (chainP401k16h16_27))))) (ChainAt.cons partP401k16h16_37 (ChainAt.cons partP401k16h16_38 (ChainAt.cons partP401k16h16_39 (ChainAt.cons partP401k16h16_40 (chainP401k16h16_41)))))

private theorem partP401k16h16_67 : entry false policyP401k16h16 16 16 194023 181665 4 5253753893 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_68 : entry false policyP401k16h16 16 16 181665 172477 4 5053691417 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_69 : entry false policyP401k16h16 16 16 172477 164556 4 5053643449 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_70 : entry false policyP401k16h16 16 16 164556 158372 4 4851600635 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_71 : entry false policyP401k16h16 16 16 158372 154665 4 4853566489 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_72 : entry false policyP401k16h16 16 16 154665 150887 4 4853545621 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_73 : entry false policyP401k16h16 16 16 150887 147598 4 4853524033 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_74 : entry false policyP401k16h16 16 16 147598 145959 4 4853504961 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_75 : entry false policyP401k16h16 16 16 145959 144779 4 4853495357 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_77 : entry false policyP401k16h16 16 16 144779 138646 4 4853488401 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_78 : entry false policyP401k16h16 16 16 138646 133317 4 4873451673 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_79 : entry false policyP401k16h16 16 16 133317 128525 4 4673418689 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_80 : entry false policyP401k16h16 16 16 128525 124037 5 4673388479 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_81 : entry false policyP401k16h16 16 16 124037 120991 5 4673359507 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_82 : entry false policyP401k16h16 16 16 120991 118295 5 4673339449 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_83 : entry false policyP401k16h16 16 16 118295 116446 5 4875321613 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_84 : entry false policyP401k16h16 16 16 116446 115106 5 4875309083 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_85 : entry false policyP401k16h16 16 16 115106 113527 5 4875299917 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_86 : entry false policyP401k16h16 16 16 113527 112432 5 4875289023 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_87 : entry false policyP401k16h16 16 16 112432 111299 5 4875281409 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_88 : entry false policyP401k16h16 16 16 111299 110017 4 10472350939609066 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_89 : entry false policyP401k16h16 16 16 110017 108440 4 10318355363604602 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_90 : entry false policyP401k16h16 16 16 108440 106282 4 10130360821599022 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_91 : entry false policyP401k16h16 16 16 106282 103313 4 9872368313591228 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_92 : entry false policyP401k16h16 16 16 103313 99544 4 9516378671580188 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_93 : entry false policyP401k16h16 16 16 99544 94586 4 9066391905565612 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_94 : entry false policyP401k16h16 16 16 94586 88274 4 8470409449545376 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_95 : entry false policyP401k16h16 16 16 88274 80298 4 7710432027517650 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_96 : entry false policyP401k16h16 16 16 80298 70410 4 6750460963478860 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_97 : entry false policyP401k16h16 16 16 70410 58163 4 5550497471423286 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_98 : entry false policyP401k16h16 16 16 58163 43303 4 4054543739337692 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_99 : entry false policyP401k16h16 16 16 43303 22206 4 1894003788588484 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_100 : ChainAt false policyP401k16h16 16 16 22206 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 22206) < 62500)

private theorem chainP401k16h16_94 : ChainAt false policyP401k16h16 16 16 94586 62500 93750 :=
  ChainAt.cons partP401k16h16_94 (ChainAt.cons partP401k16h16_95 (ChainAt.cons partP401k16h16_96 (ChainAt.cons partP401k16h16_97 (ChainAt.cons partP401k16h16_98 (ChainAt.cons partP401k16h16_99 (chainP401k16h16_100))))))

private theorem chainP401k16h16_80 : ChainAt false policyP401k16h16 16 16 128525 62500 93750 :=
  ChainAt.cons partP401k16h16_80 (ChainAt.cons partP401k16h16_81 (ChainAt.cons partP401k16h16_82 (ChainAt.cons partP401k16h16_83 (ChainAt.cons partP401k16h16_84 (ChainAt.cons partP401k16h16_85 (ChainAt.cons partP401k16h16_86 (ChainAt.cons partP401k16h16_87 (ChainAt.cons partP401k16h16_88 (ChainAt.cons partP401k16h16_89 (ChainAt.cons partP401k16h16_90 (ChainAt.cons partP401k16h16_91 (ChainAt.cons partP401k16h16_92 (ChainAt.cons partP401k16h16_93 (chainP401k16h16_94))))))))))))))

private theorem partP401k16h16_101 : entry false policyP401k16h16 16 16 144779 136094 4 4873462925 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_102 : entry false policyP401k16h16 16 16 136094 129987 4 4873406779 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_103 : entry false policyP401k16h16 16 16 129987 124465 5 4873365683 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_104 : entry false policyP401k16h16 16 16 124465 120430 5 4875327241 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_105 : entry false policyP401k16h16 16 16 120430 116818 5 4875298301 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_106 : entry false policyP401k16h16 16 16 116818 114069 5 4875271733 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_107 : entry false policyP401k16h16 16 16 114069 111484 5 4875251065 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_108 : entry false policyP401k16h16 16 16 111484 109597 5 4875231253 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_109 : entry false policyP401k16h16 16 16 109597 108233 5 4875216547 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_110 : entry false policyP401k16h16 16 16 108233 106224 5 4875205783 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_111 : entry false policyP401k16h16 16 16 106224 104872 5 4875189717 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_113 : entry false policyP401k16h16 16 16 104872 100575 4 9156259173423898 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_114 : entry false policyP401k16h16 16 16 100575 94890 4 8630273977403552 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_115 : entry false policyP401k16h16 16 16 94890 87541 4 7932293741374632 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_116 : entry false policyP401k16h16 16 16 87541 78204 4 7024319593333206 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_117 : entry false policyP401k16h16 16 16 78204 66304 5 5514299841219234 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_118 : entry false policyP401k16h16 16 16 66304 50922 5 4148342329118916 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_119 : entry false policyP401k16h16 16 16 50922 30154 5 2366398712904930 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_120 : ChainAt false policyP401k16h16 16 16 30154 93750 109375 :=
  ChainAt.close (by decide +kernel : min 109375 (Maple.exteriorCost 30154) < 93750)

private theorem chainP401k16h16_118 : ChainAt false policyP401k16h16 16 16 66304 93750 109375 :=
  ChainAt.cons partP401k16h16_118 (ChainAt.cons partP401k16h16_119 (chainP401k16h16_120))

private theorem partP401k16h16_121 : entry false policyP401k16h16 16 16 104872 100923 5 4875151017 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_122 : entry false policyP401k16h16 16 16 100923 96420 4 8252215881318858 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_123 : entry false policyP401k16h16 16 16 96420 90374 5 7186179935242414 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_124 : entry false policyP401k16h16 16 16 90374 82728 5 6500200565204476 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_125 : entry false policyP401k16h16 16 16 82728 73014 5 5632226973149718 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_126 : entry false policyP401k16h16 16 16 73014 60786 5 4518261039064288 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_127 : entry false policyP401k16h16 16 16 60786 44408 5 3104304800906796 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_128 : ChainAt false policyP401k16h16 16 16 44408 109375 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 44408) < 109375)

private theorem chainP401k16h16_126 : ChainAt false policyP401k16h16 16 16 73014 109375 125000 :=
  ChainAt.cons partP401k16h16_126 (ChainAt.cons partP401k16h16_127 (chainP401k16h16_128))

private theorem chainP401k16h16_112 : ChainAt false policyP401k16h16 16 16 104872 93750 125000 :=
  ChainAt.split (mid:=109375) (ChainAt.cons partP401k16h16_113 (ChainAt.cons partP401k16h16_114 (ChainAt.cons partP401k16h16_115 (ChainAt.cons partP401k16h16_116 (ChainAt.cons partP401k16h16_117 (chainP401k16h16_118)))))) (ChainAt.cons partP401k16h16_121 (ChainAt.cons partP401k16h16_122 (ChainAt.cons partP401k16h16_123 (ChainAt.cons partP401k16h16_124 (ChainAt.cons partP401k16h16_125 (chainP401k16h16_126))))))

private theorem chainP401k16h16_104 : ChainAt false policyP401k16h16 16 16 124465 93750 125000 :=
  ChainAt.cons partP401k16h16_104 (ChainAt.cons partP401k16h16_105 (ChainAt.cons partP401k16h16_106 (ChainAt.cons partP401k16h16_107 (ChainAt.cons partP401k16h16_108 (ChainAt.cons partP401k16h16_109 (ChainAt.cons partP401k16h16_110 (ChainAt.cons partP401k16h16_111 (chainP401k16h16_112))))))))

private theorem chainP401k16h16_76 : ChainAt false policyP401k16h16 16 16 144779 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP401k16h16_77 (ChainAt.cons partP401k16h16_78 (ChainAt.cons partP401k16h16_79 (chainP401k16h16_80)))) (ChainAt.cons partP401k16h16_101 (ChainAt.cons partP401k16h16_102 (ChainAt.cons partP401k16h16_103 (chainP401k16h16_104))))

private theorem chainP401k16h16_13 : ChainAt false policyP401k16h16 16 16 194023 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP401k16h16_14 (ChainAt.cons partP401k16h16_15 (ChainAt.cons partP401k16h16_16 (ChainAt.cons partP401k16h16_17 (ChainAt.cons partP401k16h16_18 (ChainAt.cons partP401k16h16_19 (ChainAt.cons partP401k16h16_20 (ChainAt.cons partP401k16h16_21 (chainP401k16h16_22))))))))) (ChainAt.cons partP401k16h16_67 (ChainAt.cons partP401k16h16_68 (ChainAt.cons partP401k16h16_69 (ChainAt.cons partP401k16h16_70 (ChainAt.cons partP401k16h16_71 (ChainAt.cons partP401k16h16_72 (ChainAt.cons partP401k16h16_73 (ChainAt.cons partP401k16h16_74 (ChainAt.cons partP401k16h16_75 (chainP401k16h16_76))))))))))

private theorem partP401k16h16_129 : entry false policyP401k16h16 16 16 216516 202264 4 5655850233 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_130 : entry false policyP401k16h16 16 16 202264 194570 4 5453776609 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_131 : entry false policyP401k16h16 16 16 194570 188486 4 5453735453 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_132 : entry false policyP401k16h16 16 16 188486 183905 4 5253701877 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_133 : entry false policyP401k16h16 16 16 183905 179476 4 5253676227 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_134 : entry false policyP401k16h16 16 16 179476 176659 4 5253650979 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_135 : entry false policyP401k16h16 16 16 176659 174215 4 5253634679 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_136 : entry false policyP401k16h16 16 16 174215 172648 4 5053620179 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_137 : entry false policyP401k16h16 16 16 172648 171573 4 5253611131 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_138 : entry false policyP401k16h16 16 16 171573 169626 4 5053604549 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_139 : entry false policyP401k16h16 16 16 169626 168689 4 5053592915 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_141 : entry false policyP401k16h16 16 16 168689 160857 4 5053587279 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_142 : entry false policyP401k16h16 16 16 160857 154596 4 5053539199 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_143 : entry false policyP401k16h16 16 16 154596 150009 4 5053499423 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_144 : entry false policyP401k16h16 16 16 150009 143775 4 5053469453 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_145 : entry false policyP401k16h16 16 16 143775 138190 4 5053427487 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_146 : entry false policyP401k16h16 16 16 138190 134423 4 5073388587 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_147 : entry false policyP401k16h16 16 16 134423 131711 4 5075361561 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_148 : entry false policyP401k16h16 16 16 131711 129467 4 4873341483 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_149 : entry false policyP401k16h16 16 16 129467 128123 4 4873324755 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_150 : entry false policyP401k16h16 16 16 128123 127111 4 4873314609 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_152 : entry false policyP401k16h16 16 16 127111 122108 5 4873306905 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_153 : entry false policyP401k16h16 16 16 122108 118083 5 4875267957 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_154 : entry false policyP401k16h16 16 16 118083 114492 5 4875235493 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_155 : entry false policyP401k16h16 16 16 114492 111241 5 4875205589 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_156 : entry false policyP401k16h16 16 16 111241 108973 5 4875177675 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_157 : entry false policyP401k16h16 16 16 108973 107049 5 4875157689 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_158 : entry false policyP401k16h16 16 16 107049 105557 5 4875140379 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_159 : entry false policyP401k16h16 16 16 105557 104489 5 4875126717 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_161 : entry false policyP401k16h16 16 16 104489 101171 5 4875116803 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_162 : entry false policyP401k16h16 16 16 101171 97747 5 7330107695180736 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_163 : entry false policyP401k16h16 16 16 97747 93387 5 6942119181158726 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_164 : entry false policyP401k16h16 16 16 93387 87603 5 6448133903128572 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_165 : entry false policyP401k16h16 16 16 87603 80299 5 5790153601084096 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_166 : entry false policyP401k16h16 16 16 80299 71031 5 4954178759018114 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_167 : entry false policyP401k16h16 16 16 71031 58943 5 3890211160908360 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_168 : entry false policyP401k16h16 16 16 58943 35147 5 2612254500581642 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_169 : ChainAt false policyP401k16h16 16 16 35147 125000 140625 :=
  ChainAt.close (by decide +kernel : min 140625 (Maple.exteriorCost 35147) < 125000)

private theorem chainP401k16h16_161 : ChainAt false policyP401k16h16 16 16 104489 125000 140625 :=
  ChainAt.cons partP401k16h16_161 (ChainAt.cons partP401k16h16_162 (ChainAt.cons partP401k16h16_163 (ChainAt.cons partP401k16h16_164 (ChainAt.cons partP401k16h16_165 (ChainAt.cons partP401k16h16_166 (ChainAt.cons partP401k16h16_167 (ChainAt.cons partP401k16h16_168 (chainP401k16h16_169))))))))

private theorem partP401k16h16_170 : entry false policyP401k16h16 16 16 104489 100774 5 4875082281 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_171 : entry false policyP401k16h16 16 16 100774 97903 5 4895043799 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_172 : entry false policyP401k16h16 16 16 97903 94866 5 6568062735063908 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_173 : entry false policyP401k16h16 16 16 94866 90798 5 6222072905039924 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_174 : entry false policyP401k16h16 16 16 90798 85456 5 5758086611004966 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_175 : entry false policyP401k16h16 16 16 85456 78522 5 5148104754952776 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_176 : entry false policyP401k16h16 16 16 78522 69258 5 4354128560869210 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_177 : entry false policyP401k16h16 16 16 69258 54137 5 3348160946693308 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_178 : ChainAt false policyP401k16h16 16 16 54137 140625 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 54137) < 140625)

private theorem chainP401k16h16_170 : ChainAt false policyP401k16h16 16 16 104489 140625 156250 :=
  ChainAt.cons partP401k16h16_170 (ChainAt.cons partP401k16h16_171 (ChainAt.cons partP401k16h16_172 (ChainAt.cons partP401k16h16_173 (ChainAt.cons partP401k16h16_174 (ChainAt.cons partP401k16h16_175 (ChainAt.cons partP401k16h16_176 (ChainAt.cons partP401k16h16_177 (chainP401k16h16_178))))))))

private theorem chainP401k16h16_160 : ChainAt false policyP401k16h16 16 16 104489 125000 156250 :=
  ChainAt.split (mid:=140625) (chainP401k16h16_161) (chainP401k16h16_170)

private theorem partP401k16h16_179 : entry false policyP401k16h16 16 16 127111 121781 5 4875261223 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_180 : entry false policyP401k16h16 16 16 121781 117422 5 4875214649 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_181 : entry false policyP401k16h16 16 16 117422 113695 5 4875174671 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_182 : entry false policyP401k16h16 16 16 113695 110279 5 4875138939 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_183 : entry false policyP401k16h16 16 16 110279 107439 5 4875104757 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_184 : entry false policyP401k16h16 16 16 107439 105301 5 5075075357 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_185 : entry false policyP401k16h16 16 16 105301 103041 5 5075052283 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_186 : entry false policyP401k16h16 16 16 103041 101397 5 5075027071 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_187 : entry false policyP401k16h16 16 16 101397 100251 5 5075008147 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_188 : entry false policyP401k16h16 16 16 100251 99054 5 5094994661 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_190 : entry false policyP401k16h16 16 16 99054 96183 5 5094980259 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_191 : entry false policyP401k16h16 16 16 96183 92988 5 5978012848946130 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_192 : entry false policyP401k16h16 16 16 92988 88647 5 5612023510914592 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_193 : entry false policyP401k16h16 16 16 88647 82760 5 5116038092866236 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_194 : entry false policyP401k16h16 16 16 82760 74817 5 4442058040785606 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_195 : entry false policyP401k16h16 16 16 74817 60081 5 3620085460610832 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_196 : ChainAt false policyP401k16h16 16 16 60081 156250 171875 :=
  ChainAt.close (by decide +kernel : min 171875 (Maple.exteriorCost 60081) < 156250)

private theorem partP401k16h16_197 : entry false policyP401k16h16 16 16 99054 94932 5 5094926583 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_198 : entry false policyP401k16h16 16 16 94932 91490 5 5436010872866120 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_199 : entry false policyP401k16h16 16 16 91490 86600 5 5044010088808772 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_200 : entry false policyP401k16h16 16 16 86600 79487 5 4486008972712074 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_201 : entry false policyP401k16h16 16 16 79487 63605 5 3804013806481048 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_202 : ChainAt false policyP401k16h16 16 16 63605 171875 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 63605) < 171875)

private theorem chainP401k16h16_189 : ChainAt false policyP401k16h16 16 16 99054 156250 187500 :=
  ChainAt.split (mid:=171875) (ChainAt.cons partP401k16h16_190 (ChainAt.cons partP401k16h16_191 (ChainAt.cons partP401k16h16_192 (ChainAt.cons partP401k16h16_193 (ChainAt.cons partP401k16h16_194 (ChainAt.cons partP401k16h16_195 (chainP401k16h16_196))))))) (ChainAt.cons partP401k16h16_197 (ChainAt.cons partP401k16h16_198 (ChainAt.cons partP401k16h16_199 (ChainAt.cons partP401k16h16_200 (ChainAt.cons partP401k16h16_201 (chainP401k16h16_202))))))

private theorem chainP401k16h16_188 : ChainAt false policyP401k16h16 16 16 100251 156250 187500 :=
  ChainAt.cons partP401k16h16_188 (chainP401k16h16_189)

private theorem chainP401k16h16_151 : ChainAt false policyP401k16h16 16 16 127111 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP401k16h16_152 (ChainAt.cons partP401k16h16_153 (ChainAt.cons partP401k16h16_154 (ChainAt.cons partP401k16h16_155 (ChainAt.cons partP401k16h16_156 (ChainAt.cons partP401k16h16_157 (ChainAt.cons partP401k16h16_158 (ChainAt.cons partP401k16h16_159 (chainP401k16h16_160))))))))) (ChainAt.cons partP401k16h16_179 (ChainAt.cons partP401k16h16_180 (ChainAt.cons partP401k16h16_181 (ChainAt.cons partP401k16h16_182 (ChainAt.cons partP401k16h16_183 (ChainAt.cons partP401k16h16_184 (ChainAt.cons partP401k16h16_185 (ChainAt.cons partP401k16h16_186 (ChainAt.cons partP401k16h16_187 (chainP401k16h16_188))))))))))

private theorem chainP401k16h16_147 : ChainAt false policyP401k16h16 16 16 134423 125000 187500 :=
  ChainAt.cons partP401k16h16_147 (ChainAt.cons partP401k16h16_148 (ChainAt.cons partP401k16h16_149 (ChainAt.cons partP401k16h16_150 (chainP401k16h16_151))))

private theorem partP401k16h16_203 : entry false policyP401k16h16 16 16 168689 158535 4 5053542487 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_204 : entry false policyP401k16h16 16 16 158535 147938 4 5053470035 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_205 : entry false policyP401k16h16 16 16 147938 139831 4 5053388863 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_206 : entry false policyP401k16h16 16 16 139831 133757 4 5073322049 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_207 : entry false policyP401k16h16 16 16 133757 129168 4 5075268669 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_208 : entry false policyP401k16h16 16 16 129168 125830 5 5075226095 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_209 : entry false policyP401k16h16 16 16 125830 122560 5 5075193719 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_210 : entry false policyP401k16h16 16 16 122560 120051 5 5075160695 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_211 : entry false policyP401k16h16 16 16 120051 117643 5 5075134369 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_212 : entry false policyP401k16h16 16 16 117643 115662 5 5075108203 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_213 : entry false policyP401k16h16 16 16 115662 113159 5 5075085945 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_214 : entry false policyP401k16h16 16 16 113159 111285 5 5275056967 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_215 : entry false policyP401k16h16 16 16 111285 109809 5 5275034263 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_216 : entry false policyP401k16h16 16 16 109809 108746 5 5075015607 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_217 : entry false policyP401k16h16 16 16 108746 107083 5 5275002173 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_218 : entry false policyP401k16h16 16 16 107083 105536 5 5274980215 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_219 : entry false policyP401k16h16 16 16 105536 104018 5 5274959037 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_220 : entry false policyP401k16h16 16 16 104018 101327 5 5274937465 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_221 : entry false policyP401k16h16 16 16 101327 98419 5 5274896995 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_222 : entry false policyP401k16h16 16 16 98419 94783 5 5294849331 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_223 : entry false policyP401k16h16 16 16 94783 90666 5 5296781723 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_224 : entry false policyP401k16h16 16 16 90666 83739 5 4566009132686694 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_225 : ChainAt false policyP401k16h16 16 16 83739 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 83739) < 187500)

private theorem chainP401k16h16_223 : ChainAt false policyP401k16h16 16 16 94783 187500 250000 :=
  ChainAt.cons partP401k16h16_223 (ChainAt.cons partP401k16h16_224 (chainP401k16h16_225))

private theorem chainP401k16h16_209 : ChainAt false policyP401k16h16 16 16 125830 187500 250000 :=
  ChainAt.cons partP401k16h16_209 (ChainAt.cons partP401k16h16_210 (ChainAt.cons partP401k16h16_211 (ChainAt.cons partP401k16h16_212 (ChainAt.cons partP401k16h16_213 (ChainAt.cons partP401k16h16_214 (ChainAt.cons partP401k16h16_215 (ChainAt.cons partP401k16h16_216 (ChainAt.cons partP401k16h16_217 (ChainAt.cons partP401k16h16_218 (ChainAt.cons partP401k16h16_219 (ChainAt.cons partP401k16h16_220 (ChainAt.cons partP401k16h16_221 (ChainAt.cons partP401k16h16_222 (chainP401k16h16_223))))))))))))))

private theorem chainP401k16h16_140 : ChainAt false policyP401k16h16 16 16 168689 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP401k16h16_141 (ChainAt.cons partP401k16h16_142 (ChainAt.cons partP401k16h16_143 (ChainAt.cons partP401k16h16_144 (ChainAt.cons partP401k16h16_145 (ChainAt.cons partP401k16h16_146 (chainP401k16h16_147))))))) (ChainAt.cons partP401k16h16_203 (ChainAt.cons partP401k16h16_204 (ChainAt.cons partP401k16h16_205 (ChainAt.cons partP401k16h16_206 (ChainAt.cons partP401k16h16_207 (ChainAt.cons partP401k16h16_208 (chainP401k16h16_209)))))))

private theorem chainP401k16h16_133 : ChainAt false policyP401k16h16 16 16 183905 125000 250000 :=
  ChainAt.cons partP401k16h16_133 (ChainAt.cons partP401k16h16_134 (ChainAt.cons partP401k16h16_135 (ChainAt.cons partP401k16h16_136 (ChainAt.cons partP401k16h16_137 (ChainAt.cons partP401k16h16_138 (ChainAt.cons partP401k16h16_139 (chainP401k16h16_140)))))))

private theorem chainP401k16h16_8 : ChainAt false policyP401k16h16 16 16 216516 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP401k16h16_9 (ChainAt.cons partP401k16h16_10 (ChainAt.cons partP401k16h16_11 (ChainAt.cons partP401k16h16_12 (chainP401k16h16_13))))) (ChainAt.cons partP401k16h16_129 (ChainAt.cons partP401k16h16_130 (ChainAt.cons partP401k16h16_131 (ChainAt.cons partP401k16h16_132 (chainP401k16h16_133)))))

private theorem partP401k16h16_226 : entry false policyP401k16h16 16 16 254000 227455 4 1999 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_227 : entry false policyP401k16h16 16 16 227455 209407 4 6053885565 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_228 : entry false policyP401k16h16 16 16 209407 203551 4 5855775969 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_229 : entry false policyP401k16h16 16 16 203551 198454 4 5855738381 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_230 : entry false policyP401k16h16 16 16 198454 195674 4 5853704699 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_231 : entry false policyP401k16h16 16 16 195674 194656 4 5853685921 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_233 : entry false policyP401k16h16 16 16 194656 184293 5 5451678569 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_234 : entry false policyP401k16h16 16 16 184293 174774 4 5253605101 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_235 : entry false policyP401k16h16 16 16 174774 164372 4 5255533185 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_236 : entry false policyP401k16h16 16 16 164372 154817 4 5255448313 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_237 : entry false policyP401k16h16 16 16 154817 147242 4 5255362941 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_238 : entry false policyP401k16h16 16 16 147242 141074 4 5255288633 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_239 : entry false policyP401k16h16 16 16 141074 134441 4 5255222425 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_240 : entry false policyP401k16h16 16 16 134441 126573 5 5275143565 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_241 : entry false policyP401k16h16 16 16 126573 116847 5 5275034841 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_242 : entry false policyP401k16h16 16 16 116847 103723 5 5474856239 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_243 : ChainAt false policyP401k16h16 16 16 103723 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 103723) < 250000)

private theorem chainP401k16h16_237 : ChainAt false policyP401k16h16 16 16 154817 250000 375000 :=
  ChainAt.cons partP401k16h16_237 (ChainAt.cons partP401k16h16_238 (ChainAt.cons partP401k16h16_239 (ChainAt.cons partP401k16h16_240 (ChainAt.cons partP401k16h16_241 (ChainAt.cons partP401k16h16_242 (chainP401k16h16_243))))))

private theorem partP401k16h16_244 : entry false policyP401k16h16 16 16 194656 179778 5 1577799 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_245 : entry false policyP401k16h16 16 16 179778 159130 4 5255422787 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_246 : entry false policyP401k16h16 16 16 159130 140308 5 1084517 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_247 : ChainAt false policyP401k16h16 16 16 140308 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 140308) < 375000)

private theorem chainP401k16h16_232 : ChainAt false policyP401k16h16 16 16 194656 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP401k16h16_233 (ChainAt.cons partP401k16h16_234 (ChainAt.cons partP401k16h16_235 (ChainAt.cons partP401k16h16_236 (chainP401k16h16_237))))) (ChainAt.cons partP401k16h16_244 (ChainAt.cons partP401k16h16_245 (ChainAt.cons partP401k16h16_246 (chainP401k16h16_247))))

private theorem chainP401k16h16_1 : ChainAt false policyP401k16h16 16 16 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP401k16h16_2 (ChainAt.cons partP401k16h16_3 (ChainAt.cons partP401k16h16_4 (ChainAt.cons partP401k16h16_5 (ChainAt.cons partP401k16h16_6 (ChainAt.cons partP401k16h16_7 (chainP401k16h16_8))))))) (ChainAt.cons partP401k16h16_226 (ChainAt.cons partP401k16h16_227 (ChainAt.cons partP401k16h16_228 (ChainAt.cons partP401k16h16_229 (ChainAt.cons partP401k16h16_230 (ChainAt.cons partP401k16h16_231 (chainP401k16h16_232)))))))

private theorem partP401k16h16_248 : entry false policyP401k16h16 16 16 254000 231699 4 1999 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_249 : entry false policyP401k16h16 16 16 231699 203558 5 1845945 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k16h16_250 : entry false policyP401k16h16 16 16 203558 173803 5 1511883 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k16h16_251 : ChainAt false policyP401k16h16 16 16 173803 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 173803) < 500000)

private theorem chainP401k16h16_0 : ChainAt false policyP401k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainP401k16h16_1) (ChainAt.cons partP401k16h16_248 (ChainAt.cons partP401k16h16_249 (ChainAt.cons partP401k16h16_250 (chainP401k16h16_251))))

private theorem coverP401k16h16 : Covers false policyP401k16h16 16 16 :=
  chainP401k16h16_0

theorem rangeP401k16h16 : Section false 401 401 16 16 :=
  section_of (N:=401) (M:=401) (k:=16) (H:=16) (p:=13770) (u:=101407) (P:=29913) coverP401k16h16 tollP401k16h16 gainP401k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordForceCheck
