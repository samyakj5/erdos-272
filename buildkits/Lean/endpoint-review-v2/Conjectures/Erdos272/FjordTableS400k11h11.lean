module

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 400 to 424, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS400k11h11 : Mid.Policy := ⟨400, 424, 39, 11, 11758, 96864, false⟩

private theorem gainS400k11h11 : WorstPoint.Gram.checkGain true 11 23627 400 25 = true := by
  decide +kernel

private theorem tollS400k11h11 : WorstPoint.crestToll policyS400k11h11 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS400k11h11_1 : entry true policyS400k11h11 11 11 254000 244831 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS400k11h11_2 : entry true policyS400k11h11 11 11 244831 243812 2 1984219 0 500000 = true := by
  decide +kernel

private theorem partS400k11h11_4 : entry true policyS400k11h11 11 11 243812 230574 2 1980095 0 250000 = true := by
  decide +kernel

private theorem partS400k11h11_5 : entry true policyS400k11h11 11 11 230574 224833 2 1925727 0 250000 = true := by
  decide +kernel

private theorem partS400k11h11_6 : entry true policyS400k11h11 11 11 224833 222538 2 1901665 0 250000 = true := by
  decide +kernel

private theorem partS400k11h11_7 : entry true policyS400k11h11 11 11 222538 220964 2 1891959 0 250000 = true := by
  decide +kernel

private theorem partS400k11h11_9 : entry true policyS400k11h11 11 11 220964 212189 2 1885275 0 125000 = true := by
  decide +kernel

private theorem partS400k11h11_10 : entry true policyS400k11h11 11 11 212189 207824 2 1847561 0 125000 = true := by
  decide +kernel

private theorem partS400k11h11_11 : entry true policyS400k11h11 11 11 207824 205557 2 1828511 0 125000 = true := by
  decide +kernel

private theorem partS400k11h11_12 : entry true policyS400k11h11 11 11 205557 203772 2 1818537 0 125000 = true := by
  decide +kernel

private theorem partS400k11h11_14 : entry true policyS400k11h11 11 11 203772 187652 2 4449815095 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_15 : entry true policyS400k11h11 11 11 187652 169505 2 4449742203 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_16 : entry true policyS400k11h11 11 11 169505 150812 2 4449656289 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_17 : entry true policyS400k11h11 11 11 150812 135746 2 4049562431 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_18 : entry true policyS400k11h11 11 11 135746 125320 3 4049482799 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_19 : entry true policyS400k11h11 11 11 125320 115991 3 4049425073 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_20 : entry true policyS400k11h11 11 11 115991 102095 3 4049371349 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_21 : entry true policyS400k11h11 11 11 102095 89534 3 4051287145 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_22 : entry true policyS400k11h11 11 11 89534 79095 3 4051205941 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_23 : entry true policyS400k11h11 11 11 79095 70181 3 4071134025 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_24 : entry true policyS400k11h11 11 11 70181 64362 3 4071068739 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_25 : entry true policyS400k11h11 11 11 64362 60298 3 3871023659 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_26 : entry true policyS400k11h11 11 11 60298 57330 4 3870991099 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_27 : entry true policyS400k11h11 11 11 57330 54979 4 3870966619 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_28 : entry true policyS400k11h11 11 11 54979 52909 4 3870946777 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_29 : entry true policyS400k11h11 11 11 52909 51314 4 3870928951 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_30 : entry true policyS400k11h11 11 11 51314 49863 4 4072915177 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_31 : entry true policyS400k11h11 11 11 49863 48751 4 4072902275 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_32 : entry true policyS400k11h11 11 11 48751 47747 4 4072892259 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_33 : entry true policyS400k11h11 11 11 47747 46742 4 4072883117 0 62500 = true := by
  decide +kernel

private theorem partS400k11h11_35 : entry true policyS400k11h11 11 11 46742 39666 4 3872873669 0 31250 = true := by
  decide +kernel

private theorem partS400k11h11_36 : entry true policyS400k11h11 11 11 39666 33946 4 4092805747 0 31250 = true := by
  decide +kernel

private theorem partS400k11h11_37 : entry true policyS400k11h11 11 11 33946 28703 4 4092746071 0 31250 = true := by
  decide +kernel

private theorem partS400k11h11_38 : entry true policyS400k11h11 11 11 28703 23781 4 3892686573 0 31250 = true := by
  decide +kernel

private theorem partS400k11h11_39 : entry true policyS400k11h11 11 11 23781 19644 4 3892625737 0 31250 = true := by
  decide +kernel

private theorem partS400k11h11_40 : entry true policyS400k11h11 11 11 19644 16555 4 3892569523 0 31250 = true := by
  decide +kernel

private theorem partS400k11h11_41 : entry true policyS400k11h11 11 11 16555 14173 4 3892523559 0 31250 = true := by
  decide +kernel

private theorem partS400k11h11_42 : entry true policyS400k11h11 11 11 14173 10051 3 934001868482136 0 31250 = true := by
  decide +kernel

private theorem partS400k11h11_43 : entry true policyS400k11h11 11 11 10051 0 3 196000392406216 0 31250 = true := by
  decide +kernel

private theorem chainS400k11h11_41 : ChainAt true policyS400k11h11 11 11 16555 0 31250 :=
  ChainAt.cons partS400k11h11_41 (ChainAt.cons partS400k11h11_42 (ChainAt.endAt partS400k11h11_43))

private theorem partS400k11h11_44 : entry true policyS400k11h11 11 11 46742 40137 4 4272780137 31250 62500 = true := by
  decide +kernel

private theorem partS400k11h11_45 : entry true policyS400k11h11 11 11 40137 33790 4 4292701157 31250 62500 = true := by
  decide +kernel

private theorem partS400k11h11_46 : entry true policyS400k11h11 11 11 33790 28255 4 4292614515 31250 62500 = true := by
  decide +kernel

private theorem partS400k11h11_47 : entry true policyS400k11h11 11 11 28255 23092 4 4294525653 31250 62500 = true := by
  decide +kernel

private theorem partS400k11h11_48 : entry true policyS400k11h11 11 11 23092 15490 4 4094422849 31250 62500 = true := by
  decide +kernel

private theorem partS400k11h11_49 : entry true policyS400k11h11 11 11 15490 0 3 932059041348 31250 62500 = true := by
  decide +kernel

private theorem chainS400k11h11_34 : ChainAt true policyS400k11h11 11 11 46742 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS400k11h11_35 (ChainAt.cons partS400k11h11_36 (ChainAt.cons partS400k11h11_37 (ChainAt.cons partS400k11h11_38 (ChainAt.cons partS400k11h11_39 (ChainAt.cons partS400k11h11_40 (chainS400k11h11_41))))))) (ChainAt.cons partS400k11h11_44 (ChainAt.cons partS400k11h11_45 (ChainAt.cons partS400k11h11_46 (ChainAt.cons partS400k11h11_47 (ChainAt.cons partS400k11h11_48 (ChainAt.endAt partS400k11h11_49))))))

private theorem chainS400k11h11_27 : ChainAt true policyS400k11h11 11 11 57330 0 62500 :=
  ChainAt.cons partS400k11h11_27 (ChainAt.cons partS400k11h11_28 (ChainAt.cons partS400k11h11_29 (ChainAt.cons partS400k11h11_30 (ChainAt.cons partS400k11h11_31 (ChainAt.cons partS400k11h11_32 (ChainAt.cons partS400k11h11_33 (chainS400k11h11_34)))))))

private theorem partS400k11h11_50 : entry true policyS400k11h11 11 11 203772 191389 2 4449800577 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_51 : entry true policyS400k11h11 11 11 191389 177828 2 4449740019 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_52 : entry true policyS400k11h11 11 11 177828 162092 2 4449670963 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_53 : entry true policyS400k11h11 11 11 162092 146718 2 4449586723 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_54 : entry true policyS400k11h11 11 11 146718 133854 3 4249499209 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_55 : entry true policyS400k11h11 11 11 133854 116816 3 4249421607 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_56 : entry true policyS400k11h11 11 11 116816 100926 3 4451311177 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_57 : entry true policyS400k11h11 11 11 100926 87522 3 4451197673 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_58 : entry true policyS400k11h11 11 11 87522 76423 3 4451091519 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_59 : entry true policyS400k11h11 11 11 76423 68318 3 4472993771 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_60 : entry true policyS400k11h11 11 11 68318 63206 3 4472914675 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_61 : entry true policyS400k11h11 11 11 63206 58480 4 4472860367 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_62 : entry true policyS400k11h11 11 11 58480 54097 4 4472806267 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_63 : entry true policyS400k11h11 11 11 54097 48693 4 4472751869 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_64 : entry true policyS400k11h11 11 11 48693 41019 4 4472677349 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_65 : entry true policyS400k11h11 11 11 41019 31194 4 4492549137 62500 125000 = true := by
  decide +kernel

private theorem partS400k11h11_66 : entry true policyS400k11h11 11 11 31194 14578 4 4294255659 62500 125000 = true := by
  decide +kernel

private theorem chainS400k11h11_67 : ChainAt true policyS400k11h11 11 11 14578 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 14578) < 62500)

private theorem chainS400k11h11_63 : ChainAt true policyS400k11h11 11 11 54097 62500 125000 :=
  ChainAt.cons partS400k11h11_63 (ChainAt.cons partS400k11h11_64 (ChainAt.cons partS400k11h11_65 (ChainAt.cons partS400k11h11_66 (chainS400k11h11_67))))

private theorem chainS400k11h11_13 : ChainAt true policyS400k11h11 11 11 203772 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS400k11h11_14 (ChainAt.cons partS400k11h11_15 (ChainAt.cons partS400k11h11_16 (ChainAt.cons partS400k11h11_17 (ChainAt.cons partS400k11h11_18 (ChainAt.cons partS400k11h11_19 (ChainAt.cons partS400k11h11_20 (ChainAt.cons partS400k11h11_21 (ChainAt.cons partS400k11h11_22 (ChainAt.cons partS400k11h11_23 (ChainAt.cons partS400k11h11_24 (ChainAt.cons partS400k11h11_25 (ChainAt.cons partS400k11h11_26 (chainS400k11h11_27)))))))))))))) (ChainAt.cons partS400k11h11_50 (ChainAt.cons partS400k11h11_51 (ChainAt.cons partS400k11h11_52 (ChainAt.cons partS400k11h11_53 (ChainAt.cons partS400k11h11_54 (ChainAt.cons partS400k11h11_55 (ChainAt.cons partS400k11h11_56 (ChainAt.cons partS400k11h11_57 (ChainAt.cons partS400k11h11_58 (ChainAt.cons partS400k11h11_59 (ChainAt.cons partS400k11h11_60 (ChainAt.cons partS400k11h11_61 (ChainAt.cons partS400k11h11_62 (chainS400k11h11_63))))))))))))))

private theorem partS400k11h11_68 : entry true policyS400k11h11 11 11 220964 212147 2 1866809 125000 250000 = true := by
  decide +kernel

private theorem partS400k11h11_69 : entry true policyS400k11h11 11 11 212147 208176 2 1822437 125000 250000 = true := by
  decide +kernel

private theorem partS400k11h11_70 : entry true policyS400k11h11 11 11 208176 206244 2 1802037 125000 250000 = true := by
  decide +kernel

private theorem partS400k11h11_71 : entry true policyS400k11h11 11 11 206244 204783 2 1792013 125000 250000 = true := by
  decide +kernel

private theorem partS400k11h11_73 : entry true policyS400k11h11 11 11 204783 193732 2 4449788839 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_74 : entry true policyS400k11h11 11 11 193732 181251 2 4449729897 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_75 : entry true policyS400k11h11 11 11 181251 165681 2 4449660349 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_76 : entry true policyS400k11h11 11 11 165681 148881 2 4449568417 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_77 : entry true policyS400k11h11 11 11 148881 129673 3 4449461363 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_78 : entry true policyS400k11h11 11 11 129673 111051 3 4451325879 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_79 : entry true policyS400k11h11 11 11 111051 95636 3 4451175593 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_80 : entry true policyS400k11h11 11 11 95636 85451 3 4451029307 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_81 : entry true policyS400k11h11 11 11 85451 79337 3 4450914979 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_82 : entry true policyS400k11h11 11 11 79337 71606 3 4472835575 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_83 : entry true policyS400k11h11 11 11 71606 61220 4 4472715759 125000 187500 = true := by
  decide +kernel

private theorem partS400k11h11_84 : entry true policyS400k11h11 11 11 61220 45398 4 4474464463 125000 187500 = true := by
  decide +kernel

private theorem chainS400k11h11_85 : ChainAt true policyS400k11h11 11 11 45398 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 45398) < 125000)

private theorem partS400k11h11_86 : entry true policyS400k11h11 11 11 204783 195455 2 4449769063 187500 250000 = true := by
  decide +kernel

private theorem partS400k11h11_87 : entry true policyS400k11h11 11 11 195455 182819 2 4449714075 187500 250000 = true := by
  decide +kernel

private theorem partS400k11h11_88 : entry true policyS400k11h11 11 11 182819 167299 2 4449635741 187500 250000 = true := by
  decide +kernel

private theorem partS400k11h11_89 : entry true policyS400k11h11 11 11 167299 149334 2 4449532235 187500 250000 = true := by
  decide +kernel

private theorem partS400k11h11_90 : entry true policyS400k11h11 11 11 149334 127308 3 4449399323 187500 250000 = true := by
  decide +kernel

private theorem partS400k11h11_91 : entry true policyS400k11h11 11 11 127308 108742 3 4451207589 187500 250000 = true := by
  decide +kernel

private theorem partS400k11h11_92 : entry true policyS400k11h11 11 11 108742 95436 3 4451001297 187500 250000 = true := by
  decide +kernel

private theorem partS400k11h11_93 : entry true policyS400k11h11 11 11 95436 80075 3 4450793843 187500 250000 = true := by
  decide +kernel

private theorem chainS400k11h11_94 : ChainAt true policyS400k11h11 11 11 80075 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 80075) < 187500)

private theorem chainS400k11h11_72 : ChainAt true policyS400k11h11 11 11 204783 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partS400k11h11_73 (ChainAt.cons partS400k11h11_74 (ChainAt.cons partS400k11h11_75 (ChainAt.cons partS400k11h11_76 (ChainAt.cons partS400k11h11_77 (ChainAt.cons partS400k11h11_78 (ChainAt.cons partS400k11h11_79 (ChainAt.cons partS400k11h11_80 (ChainAt.cons partS400k11h11_81 (ChainAt.cons partS400k11h11_82 (ChainAt.cons partS400k11h11_83 (ChainAt.cons partS400k11h11_84 (chainS400k11h11_85))))))))))))) (ChainAt.cons partS400k11h11_86 (ChainAt.cons partS400k11h11_87 (ChainAt.cons partS400k11h11_88 (ChainAt.cons partS400k11h11_89 (ChainAt.cons partS400k11h11_90 (ChainAt.cons partS400k11h11_91 (ChainAt.cons partS400k11h11_92 (ChainAt.cons partS400k11h11_93 (chainS400k11h11_94)))))))))

private theorem chainS400k11h11_8 : ChainAt true policyS400k11h11 11 11 220964 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS400k11h11_9 (ChainAt.cons partS400k11h11_10 (ChainAt.cons partS400k11h11_11 (ChainAt.cons partS400k11h11_12 (chainS400k11h11_13))))) (ChainAt.cons partS400k11h11_68 (ChainAt.cons partS400k11h11_69 (ChainAt.cons partS400k11h11_70 (ChainAt.cons partS400k11h11_71 (chainS400k11h11_72)))))

private theorem partS400k11h11_95 : entry true policyS400k11h11 11 11 243812 218454 2 1971629 250000 500000 = true := by
  decide +kernel

private theorem partS400k11h11_96 : entry true policyS400k11h11 11 11 218454 213917 2 1826087 250000 500000 = true := by
  decide +kernel

private theorem partS400k11h11_98 : entry true policyS400k11h11 11 11 213917 203917 3 1798321 250000 375000 = true := by
  decide +kernel

private theorem partS400k11h11_99 : entry true policyS400k11h11 11 11 203917 199820 3 1734909 250000 375000 = true := by
  decide +kernel

private theorem partS400k11h11_100 : entry true policyS400k11h11 11 11 199820 197893 3 1707965 250000 375000 = true := by
  decide +kernel

private theorem partS400k11h11_101 : entry true policyS400k11h11 11 11 197893 196645 3 1695081 250000 375000 = true := by
  decide +kernel

private theorem partS400k11h11_103 : entry true policyS400k11h11 11 11 196645 184385 2 4449691109 250000 312500 = true := by
  decide +kernel

private theorem partS400k11h11_104 : entry true policyS400k11h11 11 11 184385 169973 2 4449604969 250000 312500 = true := by
  decide +kernel

private theorem partS400k11h11_105 : entry true policyS400k11h11 11 11 169973 148283 2 4449494117 250000 312500 = true := by
  decide +kernel

private theorem partS400k11h11_106 : entry true policyS400k11h11 11 11 148283 127032 3 4451298457 250000 312500 = true := by
  decide +kernel

private theorem partS400k11h11_107 : entry true policyS400k11h11 11 11 127032 107563 3 4451040971 250000 312500 = true := by
  decide +kernel

private theorem chainS400k11h11_108 : ChainAt true policyS400k11h11 11 11 107563 250000 312500 :=
  ChainAt.close (by decide +kernel : min 312500 (Maple.exteriorCost 107563) < 250000)

private theorem chainS400k11h11_104 : ChainAt true policyS400k11h11 11 11 184385 250000 312500 :=
  ChainAt.cons partS400k11h11_104 (ChainAt.cons partS400k11h11_105 (ChainAt.cons partS400k11h11_106 (ChainAt.cons partS400k11h11_107 (chainS400k11h11_108))))

private theorem partS400k11h11_109 : entry true policyS400k11h11 11 11 196645 182301 2 4449652755 312500 375000 = true := by
  decide +kernel

private theorem partS400k11h11_110 : entry true policyS400k11h11 11 11 182301 161134 2 4449533027 312500 375000 = true := by
  decide +kernel

private theorem partS400k11h11_111 : entry true policyS400k11h11 11 11 161134 136853 3 4449319117 312500 375000 = true := by
  decide +kernel

private theorem partS400k11h11_112 : entry true policyS400k11h11 11 11 136853 112169 3 913327 312500 375000 = true := by
  decide +kernel

private theorem chainS400k11h11_113 : ChainAt true policyS400k11h11 11 11 112169 312500 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 112169) < 312500)

private theorem chainS400k11h11_110 : ChainAt true policyS400k11h11 11 11 182301 312500 375000 :=
  ChainAt.cons partS400k11h11_110 (ChainAt.cons partS400k11h11_111 (ChainAt.cons partS400k11h11_112 (chainS400k11h11_113)))

private theorem chainS400k11h11_102 : ChainAt true policyS400k11h11 11 11 196645 250000 375000 :=
  ChainAt.split (mid:=312500) (ChainAt.cons partS400k11h11_103 (chainS400k11h11_104)) (ChainAt.cons partS400k11h11_109 (chainS400k11h11_110))

private theorem partS400k11h11_114 : entry true policyS400k11h11 11 11 213917 196918 3 1747561 375000 500000 = true := by
  decide +kernel

private theorem partS400k11h11_115 : entry true policyS400k11h11 11 11 196918 185018 3 1599507 375000 500000 = true := by
  decide +kernel

private theorem partS400k11h11_116 : entry true policyS400k11h11 11 11 185018 168520 2 4449482491 375000 500000 = true := by
  decide +kernel

private theorem partS400k11h11_117 : entry true policyS400k11h11 11 11 168520 147849 3 1263745 375000 500000 = true := by
  decide +kernel

private theorem chainS400k11h11_118 : ChainAt true policyS400k11h11 11 11 147849 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 147849) < 375000)

private theorem chainS400k11h11_97 : ChainAt true policyS400k11h11 11 11 213917 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS400k11h11_98 (ChainAt.cons partS400k11h11_99 (ChainAt.cons partS400k11h11_100 (ChainAt.cons partS400k11h11_101 (chainS400k11h11_102))))) (ChainAt.cons partS400k11h11_114 (ChainAt.cons partS400k11h11_115 (ChainAt.cons partS400k11h11_116 (ChainAt.cons partS400k11h11_117 (chainS400k11h11_118)))))

private theorem chainS400k11h11_3 : ChainAt true policyS400k11h11 11 11 243812 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS400k11h11_4 (ChainAt.cons partS400k11h11_5 (ChainAt.cons partS400k11h11_6 (ChainAt.cons partS400k11h11_7 (chainS400k11h11_8))))) (ChainAt.cons partS400k11h11_95 (ChainAt.cons partS400k11h11_96 (chainS400k11h11_97)))

private theorem partS400k11h11_119 : entry true policyS400k11h11 11 11 254000 224136 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS400k11h11_120 : entry true policyS400k11h11 11 11 224136 196931 3 1770623 500000 1000000 = true := by
  decide +kernel

private theorem partS400k11h11_121 : entry true policyS400k11h11 11 11 196931 164783 3 1393455 500000 1000000 = true := by
  decide +kernel

private theorem chainS400k11h11_122 : ChainAt true policyS400k11h11 11 11 164783 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 164783) < 500000)

private theorem chainS400k11h11_0 : ChainAt true policyS400k11h11 11 11 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS400k11h11_1 (ChainAt.cons partS400k11h11_2 (chainS400k11h11_3))) (ChainAt.cons partS400k11h11_119 (ChainAt.cons partS400k11h11_120 (ChainAt.cons partS400k11h11_121 (chainS400k11h11_122))))

private theorem coverS400k11h11 : Covers true policyS400k11h11 11 11 :=
  chainS400k11h11_0

theorem rangeS400k11h11 : Section true 400 424 11 11 :=
  section_of (N:=400) (M:=424) (k:=11) (H:=11) (p:=11758) (u:=96864) (P:=23627) coverS400k11h11 tollS400k11h11 gainS400k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
