module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 457 to 462, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW457k13h13 : Mid.Policy := ⟨457, 462, 36, 13, 10715, 96616, false⟩

private theorem gainW457k13h13 : WorstPoint.Gram.checkGain false 13 24820 457 6 = true := by
  decide +kernel

private theorem tollW457k13h13 : WorstPoint.crestToll policyW457k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW457k13h13_1 : entry false policyW457k13h13 13 13 254000 239512 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW457k13h13_2 : entry false policyW457k13h13 13 13 239512 235726 2 1962601 0 500000 = true := by
  decide +kernel

private theorem partW457k13h13_3 : entry false policyW457k13h13 13 13 235726 234084 2 1947067 0 500000 = true := by
  decide +kernel

private theorem partW457k13h13_5 : entry false policyW457k13h13 13 13 234084 222375 2 1940291 0 250000 = true := by
  decide +kernel

private theorem partW457k13h13_6 : entry false policyW457k13h13 13 13 222375 211157 2 5049896317 0 250000 = true := by
  decide +kernel

private theorem partW457k13h13_7 : entry false policyW457k13h13 13 13 211157 203901 2 5049848123 0 250000 = true := by
  decide +kernel

private theorem partW457k13h13_8 : entry false policyW457k13h13 13 13 203901 197840 2 5049816265 0 250000 = true := by
  decide +kernel

private theorem partW457k13h13_9 : entry false policyW457k13h13 13 13 197840 194785 2 5049789219 0 250000 = true := by
  decide +kernel

private theorem partW457k13h13_10 : entry false policyW457k13h13 13 13 194785 193157 2 5049775429 0 250000 = true := by
  decide +kernel

private theorem partW457k13h13_12 : entry false policyW457k13h13 13 13 193157 179238 3 4649767635 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_13 : entry false policyW457k13h13 13 13 179238 166891 3 4449702911 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_14 : entry false policyW457k13h13 13 13 166891 156359 3 4249643341 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_15 : entry false policyW457k13h13 13 13 156359 147575 3 4249590941 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_16 : entry false policyW457k13h13 13 13 147575 140039 3 4049545669 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_17 : entry false policyW457k13h13 13 13 140039 133679 3 4049505921 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_18 : entry false policyW457k13h13 13 13 133679 127751 3 4049471535 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_19 : entry false policyW457k13h13 13 13 127751 122836 3 4049438741 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_20 : entry false policyW457k13h13 13 13 122836 114464 3 4049410969 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_21 : entry false policyW457k13h13 13 13 114464 104847 3 4049362351 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_22 : entry false policyW457k13h13 13 13 104847 96598 3 4251304455 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_23 : entry false policyW457k13h13 13 13 96598 89661 3 4051252261 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_24 : entry false policyW457k13h13 13 13 89661 85101 3 4051206789 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_25 : entry false policyW457k13h13 13 13 85101 82176 3 4051175935 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_26 : entry false policyW457k13h13 13 13 82176 80228 4 4051155707 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_27 : entry false policyW457k13h13 13 13 80228 79007 4 4271142253 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_28 : entry false policyW457k13h13 13 13 79007 77742 4 4271133599 0 125000 = true := by
  decide +kernel

private theorem partW457k13h13_30 : entry false policyW457k13h13 13 13 77742 68684 4 4071124363 0 62500 = true := by
  decide +kernel

private theorem partW457k13h13_31 : entry false policyW457k13h13 13 13 68684 61389 4 4071057377 0 62500 = true := by
  decide +kernel

private theorem partW457k13h13_32 : entry false policyW457k13h13 13 13 61389 55969 4 4071000145 0 62500 = true := by
  decide +kernel

private theorem partW457k13h13_33 : entry false policyW457k13h13 13 13 55969 51893 4 4072955385 0 62500 = true := by
  decide +kernel

private theorem partW457k13h13_34 : entry false policyW457k13h13 13 13 51893 48895 4 4072920275 0 62500 = true := by
  decide +kernel

private theorem partW457k13h13_35 : entry false policyW457k13h13 13 13 48895 46492 4 4072893563 0 62500 = true := by
  decide +kernel

private theorem partW457k13h13_36 : entry false policyW457k13h13 13 13 46492 44640 4 4072871555 0 62500 = true := by
  decide +kernel

private theorem partW457k13h13_37 : entry false policyW457k13h13 13 13 44640 43245 4 4072854201 0 62500 = true := by
  decide +kernel

private theorem partW457k13h13_39 : entry false policyW457k13h13 13 13 43245 38557 4 3892840711 0 31250 = true := by
  decide +kernel

private theorem partW457k13h13_40 : entry false policyW457k13h13 13 13 38557 35046 4 3892794331 0 31250 = true := by
  decide +kernel

private theorem partW457k13h13_41 : entry false policyW457k13h13 13 13 35046 32604 4 3892757717 0 31250 = true := by
  decide +kernel

private theorem partW457k13h13_42 : entry false policyW457k13h13 13 13 32604 31014 4 3892731157 0 31250 = true := by
  decide +kernel

private theorem partW457k13h13_44 : entry false policyW457k13h13 13 13 31014 28182 4 3692713125 0 15625 = true := by
  decide +kernel

private theorem partW457k13h13_45 : entry false policyW457k13h13 13 13 28182 26402 4 3692680193 0 15625 = true := by
  decide +kernel

private theorem partW457k13h13_47 : entry false policyW457k13h13 13 13 26402 24227 4 967855622802 0 7812 = true := by
  decide +kernel

private theorem partW457k13h13_48 : entry false policyW457k13h13 13 13 24227 19576 4 978127605728 0 7812 = true := by
  decide +kernel

private theorem partW457k13h13_49 : entry false policyW457k13h13 13 13 19576 9716 3 1052571617228 0 7812 = true := by
  decide +kernel

private theorem partW457k13h13_50 : entry false policyW457k13h13 13 13 9716 0 2 399280 0 7812 = true := by
  decide +kernel

private theorem partW457k13h13_51 : entry false policyW457k13h13 13 13 26402 23404 4 936875557650 7812 15625 = true := by
  decide +kernel

private theorem partW457k13h13_52 : entry false policyW457k13h13 13 13 23404 16805 4 950967530350 7812 15625 = true := by
  decide +kernel

private theorem partW457k13h13_53 : entry false policyW457k13h13 13 13 16805 1547 3 1034763509950 7812 15625 = true := by
  decide +kernel

private theorem chainW457k13h13_54 : ChainAt false policyW457k13h13 13 13 1547 7812 15625 :=
  ChainAt.close (by decide +kernel : min 15625 (Maple.exteriorCost 1547) < 7812)

private theorem chainW457k13h13_46 : ChainAt false policyW457k13h13 13 13 26402 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partW457k13h13_47 (ChainAt.cons partW457k13h13_48 (ChainAt.cons partW457k13h13_49 (ChainAt.endAt partW457k13h13_50)))) (ChainAt.cons partW457k13h13_51 (ChainAt.cons partW457k13h13_52 (ChainAt.cons partW457k13h13_53 (chainW457k13h13_54))))

private theorem partW457k13h13_55 : entry false policyW457k13h13 13 13 31014 28363 4 3892650227 15625 31250 = true := by
  decide +kernel

private theorem partW457k13h13_56 : entry false policyW457k13h13 13 13 28363 26513 4 3692614213 15625 31250 = true := by
  decide +kernel

private theorem partW457k13h13_57 : entry false policyW457k13h13 13 13 26513 24888 4 3692587835 15625 31250 = true := by
  decide +kernel

private theorem partW457k13h13_58 : entry false policyW457k13h13 13 13 24888 21884 4 913091472968 15625 31250 = true := by
  decide +kernel

private theorem partW457k13h13_59 : entry false policyW457k13h13 13 13 21884 15373 4 927187438958 15625 31250 = true := by
  decide +kernel

private theorem partW457k13h13_60 : entry false policyW457k13h13 13 13 15373 0 3 385456 15625 31250 = true := by
  decide +kernel

private theorem chainW457k13h13_43 : ChainAt false policyW457k13h13 13 13 31014 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partW457k13h13_44 (ChainAt.cons partW457k13h13_45 (chainW457k13h13_46))) (ChainAt.cons partW457k13h13_55 (ChainAt.cons partW457k13h13_56 (ChainAt.cons partW457k13h13_57 (ChainAt.cons partW457k13h13_58 (ChainAt.cons partW457k13h13_59 (ChainAt.endAt partW457k13h13_60))))))

private theorem chainW457k13h13_41 : ChainAt false policyW457k13h13 13 13 35046 0 31250 :=
  ChainAt.cons partW457k13h13_41 (ChainAt.cons partW457k13h13_42 (chainW457k13h13_43))

private theorem partW457k13h13_61 : entry false policyW457k13h13 13 13 43245 37611 4 4092739297 31250 62500 = true := by
  decide +kernel

private theorem partW457k13h13_62 : entry false policyW457k13h13 13 13 37611 33071 4 4092667985 31250 62500 = true := by
  decide +kernel

private theorem partW457k13h13_63 : entry false policyW457k13h13 13 13 33071 29894 4 4092603611 31250 62500 = true := by
  decide +kernel

private theorem partW457k13h13_64 : entry false policyW457k13h13 13 13 29894 27627 4 4092553475 31250 62500 = true := by
  decide +kernel

private theorem partW457k13h13_65 : entry false policyW457k13h13 13 13 27627 25172 4 3892514043 31250 62500 = true := by
  decide +kernel

private theorem partW457k13h13_66 : entry false policyW457k13h13 13 13 25172 19902 4 463302 31250 62500 = true := by
  decide +kernel

private theorem partW457k13h13_67 : entry false policyW457k13h13 13 13 19902 4099 3 336458 31250 62500 = true := by
  decide +kernel

private theorem chainW457k13h13_68 : ChainAt false policyW457k13h13 13 13 4099 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 4099) < 31250)

private theorem chainW457k13h13_63 : ChainAt false policyW457k13h13 13 13 33071 31250 62500 :=
  ChainAt.cons partW457k13h13_63 (ChainAt.cons partW457k13h13_64 (ChainAt.cons partW457k13h13_65 (ChainAt.cons partW457k13h13_66 (ChainAt.cons partW457k13h13_67 (chainW457k13h13_68)))))

private theorem chainW457k13h13_38 : ChainAt false policyW457k13h13 13 13 43245 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partW457k13h13_39 (ChainAt.cons partW457k13h13_40 (chainW457k13h13_41))) (ChainAt.cons partW457k13h13_61 (ChainAt.cons partW457k13h13_62 (chainW457k13h13_63)))

private theorem partW457k13h13_69 : entry false policyW457k13h13 13 13 77742 66498 4 4473005965 62500 125000 = true := by
  decide +kernel

private theorem partW457k13h13_70 : entry false policyW457k13h13 13 13 66498 57273 4 4472895785 62500 125000 = true := by
  decide +kernel

private theorem partW457k13h13_71 : entry false policyW457k13h13 13 13 57273 50248 4 4472791735 62500 125000 = true := by
  decide +kernel

private theorem partW457k13h13_72 : entry false policyW457k13h13 13 13 50248 42241 4 4472699799 62500 125000 = true := by
  decide +kernel

private theorem partW457k13h13_73 : entry false policyW457k13h13 13 13 42241 33471 4 4294571881 62500 125000 = true := by
  decide +kernel

private theorem partW457k13h13_74 : entry false policyW457k13h13 13 13 33471 22671 4 4094360283 62500 125000 = true := by
  decide +kernel

private theorem chainW457k13h13_75 : ChainAt false policyW457k13h13 13 13 22671 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 22671) < 62500)

private theorem chainW457k13h13_29 : ChainAt false policyW457k13h13 13 13 77742 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW457k13h13_30 (ChainAt.cons partW457k13h13_31 (ChainAt.cons partW457k13h13_32 (ChainAt.cons partW457k13h13_33 (ChainAt.cons partW457k13h13_34 (ChainAt.cons partW457k13h13_35 (ChainAt.cons partW457k13h13_36 (ChainAt.cons partW457k13h13_37 (chainW457k13h13_38))))))))) (ChainAt.cons partW457k13h13_69 (ChainAt.cons partW457k13h13_70 (ChainAt.cons partW457k13h13_71 (ChainAt.cons partW457k13h13_72 (ChainAt.cons partW457k13h13_73 (ChainAt.cons partW457k13h13_74 (chainW457k13h13_75)))))))

private theorem chainW457k13h13_27 : ChainAt false policyW457k13h13 13 13 80228 0 125000 :=
  ChainAt.cons partW457k13h13_27 (ChainAt.cons partW457k13h13_28 (chainW457k13h13_29))

private theorem chainW457k13h13_13 : ChainAt false policyW457k13h13 13 13 179238 0 125000 :=
  ChainAt.cons partW457k13h13_13 (ChainAt.cons partW457k13h13_14 (ChainAt.cons partW457k13h13_15 (ChainAt.cons partW457k13h13_16 (ChainAt.cons partW457k13h13_17 (ChainAt.cons partW457k13h13_18 (ChainAt.cons partW457k13h13_19 (ChainAt.cons partW457k13h13_20 (ChainAt.cons partW457k13h13_21 (ChainAt.cons partW457k13h13_22 (ChainAt.cons partW457k13h13_23 (ChainAt.cons partW457k13h13_24 (ChainAt.cons partW457k13h13_25 (ChainAt.cons partW457k13h13_26 (chainW457k13h13_27))))))))))))))

private theorem partW457k13h13_76 : entry false policyW457k13h13 13 13 193157 175119 3 4849727165 125000 250000 = true := by
  decide +kernel

private theorem partW457k13h13_77 : entry false policyW457k13h13 13 13 175119 158381 3 4649625081 125000 250000 = true := by
  decide +kernel

private theorem partW457k13h13_78 : entry false policyW457k13h13 13 13 158381 143989 3 4449523015 125000 250000 = true := by
  decide +kernel

private theorem partW457k13h13_79 : entry false policyW457k13h13 13 13 143989 124883 3 4451428351 125000 250000 = true := by
  decide +kernel

private theorem partW457k13h13_80 : entry false policyW457k13h13 13 13 124883 107704 3 4451289319 125000 250000 = true := by
  decide +kernel

private theorem partW457k13h13_81 : entry false policyW457k13h13 13 13 107704 95014 3 4451145885 125000 250000 = true := by
  decide +kernel

private theorem partW457k13h13_82 : entry false policyW457k13h13 13 13 95014 82334 4 4451022815 125000 250000 = true := by
  decide +kernel

private theorem partW457k13h13_83 : entry false policyW457k13h13 13 13 82334 67010 4 4672875989 125000 250000 = true := by
  decide +kernel

private theorem partW457k13h13_84 : entry false policyW457k13h13 13 13 67010 47808 4 4674626637 125000 250000 = true := by
  decide +kernel

private theorem chainW457k13h13_85 : ChainAt false policyW457k13h13 13 13 47808 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 47808) < 125000)

private theorem chainW457k13h13_77 : ChainAt false policyW457k13h13 13 13 175119 125000 250000 :=
  ChainAt.cons partW457k13h13_77 (ChainAt.cons partW457k13h13_78 (ChainAt.cons partW457k13h13_79 (ChainAt.cons partW457k13h13_80 (ChainAt.cons partW457k13h13_81 (ChainAt.cons partW457k13h13_82 (ChainAt.cons partW457k13h13_83 (ChainAt.cons partW457k13h13_84 (chainW457k13h13_85))))))))

private theorem chainW457k13h13_11 : ChainAt false policyW457k13h13 13 13 193157 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW457k13h13_12 (chainW457k13h13_13)) (ChainAt.cons partW457k13h13_76 (chainW457k13h13_77))

private theorem partW457k13h13_86 : entry false policyW457k13h13 13 13 234084 208234 3 1917569 250000 500000 = true := by
  decide +kernel

private theorem partW457k13h13_87 : entry false policyW457k13h13 13 13 208234 197505 3 1762677 250000 500000 = true := by
  decide +kernel

private theorem partW457k13h13_88 : entry false policyW457k13h13 13 13 197505 187515 3 5049697517 250000 500000 = true := by
  decide +kernel

private theorem partW457k13h13_89 : entry false policyW457k13h13 13 13 187515 178880 3 5049628191 250000 500000 = true := by
  decide +kernel

private theorem partW457k13h13_90 : entry false policyW457k13h13 13 13 178880 163292 3 4851564405 250000 500000 = true := by
  decide +kernel

private theorem partW457k13h13_91 : entry false policyW457k13h13 13 13 163292 148543 3 1433803 250000 500000 = true := by
  decide +kernel

private theorem partW457k13h13_92 : entry false policyW457k13h13 13 13 148543 131372 3 1296639 250000 500000 = true := by
  decide +kernel

private theorem partW457k13h13_93 : entry false policyW457k13h13 13 13 131372 112499 3 1098257 250000 500000 = true := by
  decide +kernel

private theorem partW457k13h13_94 : entry false policyW457k13h13 13 13 112499 82973 4 728573 250000 500000 = true := by
  decide +kernel

private theorem chainW457k13h13_95 : ChainAt false policyW457k13h13 13 13 82973 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 82973) < 250000)

private theorem chainW457k13h13_94 : ChainAt false policyW457k13h13 13 13 112499 250000 500000 :=
  ChainAt.cons partW457k13h13_94 (chainW457k13h13_95)

private theorem chainW457k13h13_4 : ChainAt false policyW457k13h13 13 13 234084 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW457k13h13_5 (ChainAt.cons partW457k13h13_6 (ChainAt.cons partW457k13h13_7 (ChainAt.cons partW457k13h13_8 (ChainAt.cons partW457k13h13_9 (ChainAt.cons partW457k13h13_10 (chainW457k13h13_11))))))) (ChainAt.cons partW457k13h13_86 (ChainAt.cons partW457k13h13_87 (ChainAt.cons partW457k13h13_88 (ChainAt.cons partW457k13h13_89 (ChainAt.cons partW457k13h13_90 (ChainAt.cons partW457k13h13_91 (ChainAt.cons partW457k13h13_92 (ChainAt.cons partW457k13h13_93 (chainW457k13h13_94)))))))))

private theorem partW457k13h13_96 : entry false policyW457k13h13 13 13 254000 221227 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW457k13h13_97 : entry false policyW457k13h13 13 13 221227 183071 3 1739599 500000 1000000 = true := by
  decide +kernel

private theorem chainW457k13h13_98 : ChainAt false policyW457k13h13 13 13 183071 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 183071) < 500000)

private theorem chainW457k13h13_0 : ChainAt false policyW457k13h13 13 13 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW457k13h13_1 (ChainAt.cons partW457k13h13_2 (ChainAt.cons partW457k13h13_3 (chainW457k13h13_4)))) (ChainAt.cons partW457k13h13_96 (ChainAt.cons partW457k13h13_97 (chainW457k13h13_98)))

private theorem coverW457k13h13 : Covers false policyW457k13h13 13 13 :=
  chainW457k13h13_0

theorem rangeW457k13h13 : Section false 457 462 13 13 :=
  section_of (N:=457) (M:=462) (k:=13) (H:=13) (p:=10715) (u:=96616) (P:=24820) coverW457k13h13 tollW457k13h13 gainW457k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
