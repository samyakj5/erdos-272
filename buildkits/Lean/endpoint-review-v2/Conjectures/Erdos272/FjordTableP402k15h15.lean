module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordForceChain

/-! Refined column bounds for boards 402 to 402, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordForceCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyP402k15h15 : Mid.Policy := ⟨402, 402, 39, 15, 13355, 101057, false⟩

private theorem gainP402k15h15 : WorstPoint.Gram.checkGain false 15 29413 402 1 = true := by
  decide +kernel

private theorem tollP402k15h15 : WorstPoint.crestToll policyP402k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP402k15h15_2 : entry false policyP402k15h15 15 15 254000 238039 4 1999 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_3 : entry false policyP402k15h15 15 15 238039 227905 4 5651962221 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_4 : entry false policyP402k15h15 15 15 227905 220678 4 5651920227 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_5 : entry false policyP402k15h15 15 15 220678 214981 4 5651889707 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_6 : entry false policyP402k15h15 15 15 214981 210832 4 5451865093 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_7 : entry false policyP402k15h15 15 15 210832 209454 4 5451847109 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_8 : entry false policyP402k15h15 15 15 209454 207999 4 5451841097 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_10 : entry false policyP402k15h15 15 15 207999 196901 4 5251834529 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_11 : entry false policyP402k15h15 15 15 196901 189560 4 5051784993 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_12 : entry false policyP402k15h15 15 15 189560 185402 4 4851751391 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_13 : entry false policyP402k15h15 15 15 185402 182502 4 4851732185 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_14 : entry false policyP402k15h15 15 15 182502 178622 4 4851718663 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_15 : entry false policyP402k15h15 15 15 178622 175722 4 4851700399 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_16 : entry false policyP402k15h15 15 15 175722 174607 4 4851686621 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_17 : entry false policyP402k15h15 15 15 174607 172837 4 4851681293 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_18 : entry false policyP402k15h15 15 15 172837 171447 4 4851672799 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_19 : entry false policyP402k15h15 15 15 171447 170308 4 4651665899 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_21 : entry false policyP402k15h15 15 15 170308 159226 4 4651660387 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_22 : entry false policyP402k15h15 15 15 159226 149071 4 4451605577 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_23 : entry false policyP402k15h15 15 15 149071 141571 4 4451553841 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_24 : entry false policyP402k15h15 15 15 141571 135801 4 4451514489 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_25 : entry false policyP402k15h15 15 15 135801 131093 4 4451483499 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_26 : entry false policyP402k15h15 15 15 131093 128115 4 4453457725 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_27 : entry false policyP402k15h15 15 15 128115 125650 4 4453441181 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_28 : entry false policyP402k15h15 15 15 125650 123753 4 4453427339 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_29 : entry false policyP402k15h15 15 15 123753 120641 4 4473416615 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_30 : entry false policyP402k15h15 15 15 120641 116604 4 4473398811 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_31 : entry false policyP402k15h15 15 15 116604 112778 4 4473375367 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_32 : entry false policyP402k15h15 15 15 112778 109519 4 4473352771 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_33 : entry false policyP402k15h15 15 15 109519 107146 4 4473333221 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_34 : entry false policyP402k15h15 15 15 107146 105088 4 4473318801 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_35 : entry false policyP402k15h15 15 15 105088 103483 4 4473306165 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_37 : entry false policyP402k15h15 15 15 103483 96825 4 4273296025 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_38 : entry false policyP402k15h15 15 15 96825 91140 5 4273253943 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_39 : entry false policyP402k15h15 15 15 91140 87032 5 4273216851 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_40 : entry false policyP402k15h15 15 15 87032 83649 5 4273189321 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_41 : entry false policyP402k15h15 15 15 83649 80686 5 4295166181 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_42 : entry false policyP402k15h15 15 15 80686 78244 5 4295145507 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_43 : entry false policyP402k15h15 15 15 78244 75936 4 8972713725828638 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_44 : entry false policyP402k15h15 15 15 75936 72844 4 8680722531821110 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_45 : entry false policyP402k15h15 15 15 72844 68552 4 8286734395810694 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_46 : entry false policyP402k15h15 15 15 68552 62391 4 7742751005795560 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_47 : entry false policyP402k15h15 15 15 62391 53803 4 6958775131772300 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_48 : entry false policyP402k15h15 15 15 53803 42192 4 5862809343736300 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_49 : entry false policyP402k15h15 15 15 42192 26101 4 4366856729678990 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_50 : entry false policyP402k15h15 15 15 26101 360 4 1786003572653020 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_51 : entry false policyP402k15h15 15 15 360 0 2 80896 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_41 : ChainAt false policyP402k15h15 15 15 83649 0 31250 :=
  ChainAt.cons partP402k15h15_41 (ChainAt.cons partP402k15h15_42 (ChainAt.cons partP402k15h15_43 (ChainAt.cons partP402k15h15_44 (ChainAt.cons partP402k15h15_45 (ChainAt.cons partP402k15h15_46 (ChainAt.cons partP402k15h15_47 (ChainAt.cons partP402k15h15_48 (ChainAt.cons partP402k15h15_49 (ChainAt.cons partP402k15h15_50 (ChainAt.endAt partP402k15h15_51))))))))))

private theorem partP402k15h15_52 : entry false policyP402k15h15 15 15 103483 98253 4 4473259255 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_53 : entry false policyP402k15h15 15 15 98253 94613 4 4475223477 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_54 : entry false policyP402k15h15 15 15 94613 91986 4 4475197905 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_55 : entry false policyP402k15h15 15 15 91986 90578 4 4475179081 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_57 : entry false policyP402k15h15 15 15 90578 85893 5 4475168859 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_58 : entry false policyP402k15h15 15 15 85893 81783 5 4495134161 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_59 : entry false policyP402k15h15 15 15 81783 78304 5 4495102741 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_60 : entry false policyP402k15h15 15 15 78304 75055 4 8294594413656998 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_61 : entry false policyP402k15h15 15 15 75055 70348 4 7872606571643330 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_62 : entry false policyP402k15h15 15 15 70348 63850 4 7256624327622374 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_63 : entry false policyP402k15h15 15 15 63850 54702 4 6404649143590868 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_64 : entry false policyP402k15h15 15 15 54702 41797 4 5190684673540166 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_65 : entry false policyP402k15h15 15 15 41797 23528 4 3442736045450224 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_66 : entry false policyP402k15h15 15 15 23528 0 3 410000820428958 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_67 : entry false policyP402k15h15 15 15 90578 86643 5 4475143917 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_68 : entry false policyP402k15h15 15 15 86643 83719 5 4495113235 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_69 : entry false policyP402k15h15 15 15 83719 81208 5 4495089803 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_70 : entry false policyP402k15h15 15 15 81208 79342 5 4495069225 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_71 : entry false policyP402k15h15 15 15 79342 77710 5 4495053647 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_72 : entry false policyP402k15h15 15 15 77710 76207 4 7740537419564992 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_73 : entry false policyP402k15h15 15 15 76207 74201 4 7542542985557828 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_74 : entry false policyP402k15h15 15 15 74201 71208 4 7280550447548010 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_75 : entry false policyP402k15h15 15 15 71208 67102 4 6884561627532764 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_76 : entry false policyP402k15h15 15 15 67102 61409 4 6340577083510576 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_77 : entry false policyP402k15h15 15 15 61409 53483 4 5582598737476974 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_78 : entry false policyP402k15h15 15 15 53483 42500 4 4516629327423216 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_79 : entry false policyP402k15h15 15 15 42500 26853 4 3012672607328514 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_80 : entry false policyP402k15h15 15 15 26853 0 4 722001444351340 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_56 : ChainAt false policyP402k15h15 15 15 90578 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP402k15h15_57 (ChainAt.cons partP402k15h15_58 (ChainAt.cons partP402k15h15_59 (ChainAt.cons partP402k15h15_60 (ChainAt.cons partP402k15h15_61 (ChainAt.cons partP402k15h15_62 (ChainAt.cons partP402k15h15_63 (ChainAt.cons partP402k15h15_64 (ChainAt.cons partP402k15h15_65 (ChainAt.endAt partP402k15h15_66)))))))))) (ChainAt.cons partP402k15h15_67 (ChainAt.cons partP402k15h15_68 (ChainAt.cons partP402k15h15_69 (ChainAt.cons partP402k15h15_70 (ChainAt.cons partP402k15h15_71 (ChainAt.cons partP402k15h15_72 (ChainAt.cons partP402k15h15_73 (ChainAt.cons partP402k15h15_74 (ChainAt.cons partP402k15h15_75 (ChainAt.cons partP402k15h15_76 (ChainAt.cons partP402k15h15_77 (ChainAt.cons partP402k15h15_78 (ChainAt.cons partP402k15h15_79 (ChainAt.endAt partP402k15h15_80))))))))))))))

private theorem chainP402k15h15_36 : ChainAt false policyP402k15h15 15 15 103483 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP402k15h15_37 (ChainAt.cons partP402k15h15_38 (ChainAt.cons partP402k15h15_39 (ChainAt.cons partP402k15h15_40 (chainP402k15h15_41))))) (ChainAt.cons partP402k15h15_52 (ChainAt.cons partP402k15h15_53 (ChainAt.cons partP402k15h15_54 (ChainAt.cons partP402k15h15_55 (chainP402k15h15_56)))))

private theorem chainP402k15h15_27 : ChainAt false policyP402k15h15 15 15 128115 0 62500 :=
  ChainAt.cons partP402k15h15_27 (ChainAt.cons partP402k15h15_28 (ChainAt.cons partP402k15h15_29 (ChainAt.cons partP402k15h15_30 (ChainAt.cons partP402k15h15_31 (ChainAt.cons partP402k15h15_32 (ChainAt.cons partP402k15h15_33 (ChainAt.cons partP402k15h15_34 (ChainAt.cons partP402k15h15_35 (chainP402k15h15_36)))))))))

private theorem partP402k15h15_81 : entry false policyP402k15h15 15 15 170308 157362 4 4851631699 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_82 : entry false policyP402k15h15 15 15 157362 146312 4 4651560631 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_83 : entry false policyP402k15h15 15 15 146312 138021 4 4651497229 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_84 : entry false policyP402k15h15 15 15 138021 129664 4 4651447649 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_85 : entry false policyP402k15h15 15 15 129664 121234 4 4853395905 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_86 : entry false policyP402k15h15 15 15 121234 115226 4 4873341261 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_87 : entry false policyP402k15h15 15 15 115226 110647 4 4873300739 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_88 : entry false policyP402k15h15 15 15 110647 106689 4 4673268683 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_89 : entry false policyP402k15h15 15 15 106689 103587 4 4673240409 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_90 : entry false policyP402k15h15 15 15 103587 101718 4 4673217733 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_91 : entry false policyP402k15h15 15 15 101718 100323 4 4673203839 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_93 : entry false policyP402k15h15 15 15 100323 95755 4 4473193149 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_94 : entry false policyP402k15h15 15 15 95755 92309 5 4473158049 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_95 : entry false policyP402k15h15 15 15 92309 89849 5 4675130953 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_96 : entry false policyP402k15h15 15 15 89849 87912 5 4675111001 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_97 : entry false policyP402k15h15 15 15 87912 85817 5 4675094997 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_98 : entry false policyP402k15h15 15 15 85817 84216 5 4695077403 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_99 : entry false policyP402k15h15 15 15 84216 83082 5 4695063717 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_100 : entry false policyP402k15h15 15 15 83082 81956 5 4695053901 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_101 : entry false policyP402k15h15 15 15 81956 80932 5 4695044047 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_103 : entry false policyP402k15h15 15 15 80932 77335 5 4495034795 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_104 : entry false policyP402k15h15 15 15 77335 74334 5 4495002243 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_105 : entry false policyP402k15h15 15 15 74334 72320 4 6822491041453844 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_106 : entry false policyP402k15h15 15 15 72320 69485 4 6554498487442144 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_107 : entry false policyP402k15h15 15 15 69485 65495 4 6176509019424920 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_108 : entry false policyP402k15h15 15 15 65495 59950 4 5642523949399004 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_109 : entry false policyP402k15h15 15 15 59950 52249 4 4896544905359084 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_110 : entry false policyP402k15h15 15 15 52249 41545 4 3850574421293538 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_111 : entry false policyP402k15h15 15 15 41545 26395 4 2366004732557038 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_112 : ChainAt false policyP402k15h15 15 15 26395 62500 78125 :=
  ChainAt.close (by decide +kernel : min 78125 (Maple.exteriorCost 26395) < 62500)

private theorem partP402k15h15_113 : entry false policyP402k15h15 15 15 80932 76792 5 4694999209 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_114 : entry false policyP402k15h15 15 15 76792 73367 5 4694958465 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_115 : entry false policyP402k15h15 15 15 73367 70936 5 4694923103 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_116 : entry false policyP402k15h15 15 15 70936 69063 5 4694896965 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_117 : entry false policyP402k15h15 15 15 69063 67071 4 5646451915317746 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_118 : entry false policyP402k15h15 15 15 67071 64395 4 5378459293302588 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_119 : entry false policyP402k15h15 15 15 64395 60551 4 5018469253281026 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_120 : entry false policyP402k15h15 15 15 60551 55346 4 4496483651247224 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_121 : entry false policyP402k15h15 15 15 55346 48197 4 3786503335194606 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_122 : entry false policyP402k15h15 15 15 48197 38114 4 2804530731102174 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_123 : entry false policyP402k15h15 15 15 38114 15686 4 1486570280826160 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_124 : ChainAt false policyP402k15h15 15 15 15686 78125 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 15686) < 78125)

private theorem chainP402k15h15_102 : ChainAt false policyP402k15h15 15 15 80932 62500 93750 :=
  ChainAt.split (mid:=78125) (ChainAt.cons partP402k15h15_103 (ChainAt.cons partP402k15h15_104 (ChainAt.cons partP402k15h15_105 (ChainAt.cons partP402k15h15_106 (ChainAt.cons partP402k15h15_107 (ChainAt.cons partP402k15h15_108 (ChainAt.cons partP402k15h15_109 (ChainAt.cons partP402k15h15_110 (ChainAt.cons partP402k15h15_111 (chainP402k15h15_112)))))))))) (ChainAt.cons partP402k15h15_113 (ChainAt.cons partP402k15h15_114 (ChainAt.cons partP402k15h15_115 (ChainAt.cons partP402k15h15_116 (ChainAt.cons partP402k15h15_117 (ChainAt.cons partP402k15h15_118 (ChainAt.cons partP402k15h15_119 (ChainAt.cons partP402k15h15_120 (ChainAt.cons partP402k15h15_121 (ChainAt.cons partP402k15h15_122 (ChainAt.cons partP402k15h15_123 (chainP402k15h15_124))))))))))))

private theorem chainP402k15h15_101 : ChainAt false policyP402k15h15 15 15 81956 62500 93750 :=
  ChainAt.cons partP402k15h15_101 (chainP402k15h15_102)

private theorem partP402k15h15_125 : entry false policyP402k15h15 15 15 100323 95045 4 4673140743 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_126 : entry false policyP402k15h15 15 15 95045 90895 5 4675094883 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_127 : entry false policyP402k15h15 15 15 90895 87620 5 4675057105 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_128 : entry false policyP402k15h15 15 15 87620 84734 5 4675026077 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_129 : entry false policyP402k15h15 15 15 84734 82306 5 4694997759 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_130 : entry false policyP402k15h15 15 15 82306 80517 5 4694973117 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_131 : entry false policyP402k15h15 15 15 80517 78818 5 4694954447 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_132 : entry false policyP402k15h15 15 15 78818 77324 5 4894936479 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_133 : entry false policyP402k15h15 15 15 77324 76139 5 4894920127 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_134 : entry false policyP402k15h15 15 15 76139 75074 5 4894906889 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_136 : entry false policyP402k15h15 15 15 75074 70942 5 4694894577 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_137 : entry false policyP402k15h15 15 15 70942 67664 5 4694845447 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_138 : entry false policyP402k15h15 15 15 67664 65012 5 4694803645 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_139 : entry false policyP402k15h15 15 15 65012 62439 4 4630408549166812 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_140 : entry false policyP402k15h15 15 15 62439 58821 4 4280418079139384 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_141 : entry false policyP402k15h15 15 15 58821 53810 4 3788431567095980 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_142 : entry false policyP402k15h15 15 15 53810 46618 4 3100450411022062 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_143 : entry false policyP402k15h15 15 15 46618 31145 4 2194477986844486 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_144 : ChainAt false policyP402k15h15 15 15 31145 93750 109375 :=
  ChainAt.close (by decide +kernel : min 109375 (Maple.exteriorCost 31145) < 93750)

private theorem partP402k15h15_145 : entry false policyP402k15h15 15 15 75074 71566 5 4694840031 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_146 : entry false policyP402k15h15 15 15 71566 68683 5 4694792279 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_147 : entry false policyP402k15h15 15 15 68683 66221 5 4894749971 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_148 : entry false policyP402k15h15 15 15 66221 63975 5 4894710711 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_149 : entry false policyP402k15h15 15 15 63975 61992 5 4894671875 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_150 : entry false policyP402k15h15 15 15 61992 59603 4 3752361640987500 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_151 : entry false policyP402k15h15 15 15 59603 56082 4 3426370468946460 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_152 : entry false policyP402k15h15 15 15 56082 48378 4 2996383662869302 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_153 : ChainAt false policyP402k15h15 15 15 48378 109375 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 48378) < 109375)

private theorem chainP402k15h15_135 : ChainAt false policyP402k15h15 15 15 75074 93750 125000 :=
  ChainAt.split (mid:=109375) (ChainAt.cons partP402k15h15_136 (ChainAt.cons partP402k15h15_137 (ChainAt.cons partP402k15h15_138 (ChainAt.cons partP402k15h15_139 (ChainAt.cons partP402k15h15_140 (ChainAt.cons partP402k15h15_141 (ChainAt.cons partP402k15h15_142 (ChainAt.cons partP402k15h15_143 (chainP402k15h15_144))))))))) (ChainAt.cons partP402k15h15_145 (ChainAt.cons partP402k15h15_146 (ChainAt.cons partP402k15h15_147 (ChainAt.cons partP402k15h15_148 (ChainAt.cons partP402k15h15_149 (ChainAt.cons partP402k15h15_150 (ChainAt.cons partP402k15h15_151 (ChainAt.cons partP402k15h15_152 (chainP402k15h15_153)))))))))

private theorem chainP402k15h15_133 : ChainAt false policyP402k15h15 15 15 77324 93750 125000 :=
  ChainAt.cons partP402k15h15_133 (ChainAt.cons partP402k15h15_134 (chainP402k15h15_135))

private theorem chainP402k15h15_92 : ChainAt false policyP402k15h15 15 15 100323 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP402k15h15_93 (ChainAt.cons partP402k15h15_94 (ChainAt.cons partP402k15h15_95 (ChainAt.cons partP402k15h15_96 (ChainAt.cons partP402k15h15_97 (ChainAt.cons partP402k15h15_98 (ChainAt.cons partP402k15h15_99 (ChainAt.cons partP402k15h15_100 (chainP402k15h15_101))))))))) (ChainAt.cons partP402k15h15_125 (ChainAt.cons partP402k15h15_126 (ChainAt.cons partP402k15h15_127 (ChainAt.cons partP402k15h15_128 (ChainAt.cons partP402k15h15_129 (ChainAt.cons partP402k15h15_130 (ChainAt.cons partP402k15h15_131 (ChainAt.cons partP402k15h15_132 (chainP402k15h15_133)))))))))

private theorem chainP402k15h15_87 : ChainAt false policyP402k15h15 15 15 115226 62500 125000 :=
  ChainAt.cons partP402k15h15_87 (ChainAt.cons partP402k15h15_88 (ChainAt.cons partP402k15h15_89 (ChainAt.cons partP402k15h15_90 (ChainAt.cons partP402k15h15_91 (chainP402k15h15_92)))))

private theorem chainP402k15h15_20 : ChainAt false policyP402k15h15 15 15 170308 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP402k15h15_21 (ChainAt.cons partP402k15h15_22 (ChainAt.cons partP402k15h15_23 (ChainAt.cons partP402k15h15_24 (ChainAt.cons partP402k15h15_25 (ChainAt.cons partP402k15h15_26 (chainP402k15h15_27))))))) (ChainAt.cons partP402k15h15_81 (ChainAt.cons partP402k15h15_82 (ChainAt.cons partP402k15h15_83 (ChainAt.cons partP402k15h15_84 (ChainAt.cons partP402k15h15_85 (ChainAt.cons partP402k15h15_86 (chainP402k15h15_87)))))))

private theorem chainP402k15h15_13 : ChainAt false policyP402k15h15 15 15 185402 0 125000 :=
  ChainAt.cons partP402k15h15_13 (ChainAt.cons partP402k15h15_14 (ChainAt.cons partP402k15h15_15 (ChainAt.cons partP402k15h15_16 (ChainAt.cons partP402k15h15_17 (ChainAt.cons partP402k15h15_18 (ChainAt.cons partP402k15h15_19 (chainP402k15h15_20)))))))

private theorem partP402k15h15_154 : entry false policyP402k15h15 15 15 207999 193713 4 5451806571 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_155 : entry false policyP402k15h15 15 15 193713 183576 4 5251730595 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_156 : entry false policyP402k15h15 15 15 183576 173911 4 5051674165 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_157 : entry false policyP402k15h15 15 15 173911 167515 4 4851618187 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_158 : entry false policyP402k15h15 15 15 167515 161559 4 4851579981 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_159 : entry false policyP402k15h15 15 15 161559 157022 4 4851543379 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_160 : entry false policyP402k15h15 15 15 157022 153443 4 4851514783 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_161 : entry false policyP402k15h15 15 15 153443 148661 4 4851491757 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_162 : entry false policyP402k15h15 15 15 148661 142209 4 4851460301 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_163 : entry false policyP402k15h15 15 15 142209 136193 4 4851416505 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_164 : entry false policyP402k15h15 15 15 136193 131561 4 4853374119 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_165 : entry false policyP402k15h15 15 15 131561 127769 4 5053340553 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_166 : entry false policyP402k15h15 15 15 127769 124961 4 5053312101 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_167 : entry false policyP402k15h15 15 15 124961 123185 4 5053290527 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_168 : entry false policyP402k15h15 15 15 123185 121481 4 5053276647 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_169 : entry false policyP402k15h15 15 15 121481 120340 4 5053263147 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_171 : entry false policyP402k15h15 15 15 120340 112863 4 4873253825 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_172 : entry false policyP402k15h15 15 15 112863 106971 4 4875191707 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_173 : entry false policyP402k15h15 15 15 106971 102779 4 4875139669 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_174 : entry false policyP402k15h15 15 15 102779 99832 4 4875100687 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_175 : entry false policyP402k15h15 15 15 99832 97838 4 4875072165 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_176 : entry false policyP402k15h15 15 15 97838 96504 4 4875052283 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_177 : entry false policyP402k15h15 15 15 96504 95362 4 4875038699 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_179 : entry false policyP402k15h15 15 15 95362 91106 5 4675026677 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_180 : entry false policyP402k15h15 15 15 91106 87325 5 4874981123 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_181 : entry false policyP402k15h15 15 15 87325 83735 5 4894937907 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_182 : entry false policyP402k15h15 15 15 83735 80657 5 4894894135 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_183 : entry false policyP402k15h15 15 15 80657 77914 5 4894854045 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_184 : entry false policyP402k15h15 15 15 77914 75039 5 4894815885 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_185 : entry false policyP402k15h15 15 15 75039 72356 5 4894772853 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_186 : entry false policyP402k15h15 15 15 72356 69809 5 4894729147 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_187 : entry false policyP402k15h15 15 15 69809 66991 5 4896683507 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_188 : entry false policyP402k15h15 15 15 66991 62959 5 4896626445 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_189 : entry false policyP402k15h15 15 15 62959 56973 5 4896524179 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_190 : ChainAt false policyP402k15h15 15 15 56973 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 56973) < 125000)

private theorem chainP402k15h15_185 : ChainAt false policyP402k15h15 15 15 75039 125000 156250 :=
  ChainAt.cons partP402k15h15_185 (ChainAt.cons partP402k15h15_186 (ChainAt.cons partP402k15h15_187 (ChainAt.cons partP402k15h15_188 (ChainAt.cons partP402k15h15_189 (chainP402k15h15_190)))))

private theorem partP402k15h15_191 : entry false policyP402k15h15 15 15 95362 88997 5 4874933481 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_192 : entry false policyP402k15h15 15 15 88997 82382 5 4874843537 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_193 : entry false policyP402k15h15 15 15 82382 75255 5 5094729743 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_194 : entry false policyP402k15h15 15 15 75255 63813 5 5096550055 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_195 : ChainAt false policyP402k15h15 15 15 63813 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 63813) < 156250)

private theorem chainP402k15h15_178 : ChainAt false policyP402k15h15 15 15 95362 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP402k15h15_179 (ChainAt.cons partP402k15h15_180 (ChainAt.cons partP402k15h15_181 (ChainAt.cons partP402k15h15_182 (ChainAt.cons partP402k15h15_183 (ChainAt.cons partP402k15h15_184 (chainP402k15h15_185))))))) (ChainAt.cons partP402k15h15_191 (ChainAt.cons partP402k15h15_192 (ChainAt.cons partP402k15h15_193 (ChainAt.cons partP402k15h15_194 (chainP402k15h15_195)))))

private theorem chainP402k15h15_171 : ChainAt false policyP402k15h15 15 15 120340 125000 187500 :=
  ChainAt.cons partP402k15h15_171 (ChainAt.cons partP402k15h15_172 (ChainAt.cons partP402k15h15_173 (ChainAt.cons partP402k15h15_174 (ChainAt.cons partP402k15h15_175 (ChainAt.cons partP402k15h15_176 (ChainAt.cons partP402k15h15_177 (chainP402k15h15_178)))))))

private theorem partP402k15h15_196 : entry false policyP402k15h15 15 15 120340 110430 4 5075137449 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_197 : entry false policyP402k15h15 15 15 110430 102663 4 5075023437 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_198 : entry false policyP402k15h15 15 15 102663 95145 4 5074917273 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_199 : entry false policyP402k15h15 15 15 95145 83782 5 5074788741 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_200 : ChainAt false policyP402k15h15 15 15 83782 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 83782) < 187500)

private theorem chainP402k15h15_196 : ChainAt false policyP402k15h15 15 15 120340 187500 250000 :=
  ChainAt.cons partP402k15h15_196 (ChainAt.cons partP402k15h15_197 (ChainAt.cons partP402k15h15_198 (ChainAt.cons partP402k15h15_199 (chainP402k15h15_200))))

private theorem chainP402k15h15_170 : ChainAt false policyP402k15h15 15 15 120340 125000 250000 :=
  ChainAt.split (mid:=187500) (chainP402k15h15_171) (chainP402k15h15_196)

private theorem chainP402k15h15_157 : ChainAt false policyP402k15h15 15 15 173911 125000 250000 :=
  ChainAt.cons partP402k15h15_157 (ChainAt.cons partP402k15h15_158 (ChainAt.cons partP402k15h15_159 (ChainAt.cons partP402k15h15_160 (ChainAt.cons partP402k15h15_161 (ChainAt.cons partP402k15h15_162 (ChainAt.cons partP402k15h15_163 (ChainAt.cons partP402k15h15_164 (ChainAt.cons partP402k15h15_165 (ChainAt.cons partP402k15h15_166 (ChainAt.cons partP402k15h15_167 (ChainAt.cons partP402k15h15_168 (ChainAt.cons partP402k15h15_169 (chainP402k15h15_170)))))))))))))

private theorem chainP402k15h15_9 : ChainAt false policyP402k15h15 15 15 207999 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP402k15h15_10 (ChainAt.cons partP402k15h15_11 (ChainAt.cons partP402k15h15_12 (chainP402k15h15_13)))) (ChainAt.cons partP402k15h15_154 (ChainAt.cons partP402k15h15_155 (ChainAt.cons partP402k15h15_156 (chainP402k15h15_157))))

private theorem partP402k15h15_201 : entry false policyP402k15h15 15 15 254000 223303 4 1999 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_202 : entry false policyP402k15h15 15 15 223303 207895 4 5653860783 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_203 : entry false policyP402k15h15 15 15 207895 197369 4 5653766169 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_204 : entry false policyP402k15h15 15 15 197369 190786 4 5651697203 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_205 : entry false policyP402k15h15 15 15 190786 187321 4 5451651757 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_206 : entry false policyP402k15h15 15 15 187321 185084 4 5453627207 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_207 : entry false policyP402k15h15 15 15 185084 183428 4 5453611065 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_208 : entry false policyP402k15h15 15 15 183428 178073 4 5453598961 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_209 : entry false policyP402k15h15 15 15 178073 169578 4 5253558667 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_210 : entry false policyP402k15h15 15 15 169578 157497 4 5253491705 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_211 : entry false policyP402k15h15 15 15 157497 144127 4 5053387523 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_212 : entry false policyP402k15h15 15 15 144127 130405 4 5253255929 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_213 : entry false policyP402k15h15 15 15 130405 114576 4 5275090345 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_214 : entry false policyP402k15h15 15 15 114576 94957 5 5074798547 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_215 : ChainAt false policyP402k15h15 15 15 94957 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 94957) < 250000)

private theorem chainP402k15h15_212 : ChainAt false policyP402k15h15 15 15 144127 250000 500000 :=
  ChainAt.cons partP402k15h15_212 (ChainAt.cons partP402k15h15_213 (ChainAt.cons partP402k15h15_214 (chainP402k15h15_215)))

private theorem chainP402k15h15_1 : ChainAt false policyP402k15h15 15 15 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP402k15h15_2 (ChainAt.cons partP402k15h15_3 (ChainAt.cons partP402k15h15_4 (ChainAt.cons partP402k15h15_5 (ChainAt.cons partP402k15h15_6 (ChainAt.cons partP402k15h15_7 (ChainAt.cons partP402k15h15_8 (chainP402k15h15_9)))))))) (ChainAt.cons partP402k15h15_201 (ChainAt.cons partP402k15h15_202 (ChainAt.cons partP402k15h15_203 (ChainAt.cons partP402k15h15_204 (ChainAt.cons partP402k15h15_205 (ChainAt.cons partP402k15h15_206 (ChainAt.cons partP402k15h15_207 (ChainAt.cons partP402k15h15_208 (ChainAt.cons partP402k15h15_209 (ChainAt.cons partP402k15h15_210 (ChainAt.cons partP402k15h15_211 (chainP402k15h15_212))))))))))))

private theorem partP402k15h15_216 : entry false policyP402k15h15 15 15 254000 228069 4 1999 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_217 : entry false policyP402k15h15 15 15 228069 196874 4 1810671 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP402k15h15_218 : entry false policyP402k15h15 15 15 196874 162336 4 1392279 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP402k15h15_219 : ChainAt false policyP402k15h15 15 15 162336 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 162336) < 500000)

private theorem chainP402k15h15_0 : ChainAt false policyP402k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainP402k15h15_1) (ChainAt.cons partP402k15h15_216 (ChainAt.cons partP402k15h15_217 (ChainAt.cons partP402k15h15_218 (chainP402k15h15_219))))

private theorem coverP402k15h15 : Covers false policyP402k15h15 15 15 :=
  chainP402k15h15_0

theorem rangeP402k15h15 : Section false 402 402 15 15 :=
  section_of (N:=402) (M:=402) (k:=15) (H:=15) (p:=13355) (u:=101057) (P:=29413) coverP402k15h15 tollP402k15h15 gainP402k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordForceCheck
