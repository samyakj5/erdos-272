module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 463 to 474, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW463k13h13 : Mid.Policy := ⟨463, 474, 36, 13, 10704, 96486, false⟩

private theorem gainW463k13h13 : WorstPoint.Gram.checkGain false 13 25082 463 12 = true := by
  decide +kernel

private theorem tollW463k13h13 : WorstPoint.crestToll policyW463k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW463k13h13_1 : entry false policyW463k13h13 13 13 254000 237315 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW463k13h13_2 : entry false policyW463k13h13 13 13 237315 233300 2 1953601 0 500000 = true := by
  decide +kernel

private theorem partW463k13h13_3 : entry false policyW463k13h13 13 13 233300 231626 2 1937047 0 500000 = true := by
  decide +kernel

private theorem partW463k13h13_4 : entry false policyW463k13h13 13 13 231626 230201 2 1930103 0 500000 = true := by
  decide +kernel

private theorem partW463k13h13_6 : entry false policyW463k13h13 13 13 230201 218398 2 1924173 0 250000 = true := by
  decide +kernel

private theorem partW463k13h13_7 : entry false policyW463k13h13 13 13 218398 207441 2 5049879373 0 250000 = true := by
  decide +kernel

private theorem partW463k13h13_8 : entry false policyW463k13h13 13 13 207441 197631 2 5049831877 0 250000 = true := by
  decide +kernel

private theorem partW463k13h13_9 : entry false policyW463k13h13 13 13 197631 192884 2 5049788279 0 250000 = true := by
  decide +kernel

private theorem partW463k13h13_10 : entry false policyW463k13h13 13 13 192884 191096 2 5049766793 0 250000 = true := by
  decide +kernel

private theorem partW463k13h13_11 : entry false policyW463k13h13 13 13 191096 188924 2 4849758431 0 250000 = true := by
  decide +kernel

private theorem partW463k13h13_13 : entry false policyW463k13h13 13 13 188924 176580 2 4649748265 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_14 : entry false policyW463k13h13 13 13 176580 164153 3 4449690307 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_15 : entry false policyW463k13h13 13 13 164153 153626 3 4249629881 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_16 : entry false policyW463k13h13 13 13 153626 144873 3 4249577057 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_17 : entry false policyW463k13h13 13 13 144873 137595 3 4249531737 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_18 : entry false policyW463k13h13 13 13 137595 131217 3 4049492803 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_19 : entry false policyW463k13h13 13 13 131217 125297 3 4049458005 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_20 : entry false policyW463k13h13 13 13 125297 120221 3 4049424943 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_21 : entry false policyW463k13h13 13 13 120221 110698 3 4251396169 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_22 : entry false policyW463k13h13 13 13 110698 100774 3 4049339903 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_23 : entry false policyW463k13h13 13 13 100774 92392 3 4051278849 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_24 : entry false policyW463k13h13 13 13 92392 85848 3 4051224895 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_25 : entry false policyW463k13h13 13 13 85848 81687 3 4051181045 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_26 : entry false policyW463k13h13 13 13 81687 79114 4 4051152289 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_27 : entry false policyW463k13h13 13 13 79114 77019 4 4271134361 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_28 : entry false policyW463k13h13 13 13 77019 75152 4 4271119363 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_29 : entry false policyW463k13h13 13 13 75152 73926 4 4271105827 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_30 : entry false policyW463k13h13 13 13 73926 72638 4 4271096845 0 125000 = true := by
  decide +kernel

private theorem partW463k13h13_32 : entry false policyW463k13h13 13 13 72638 63847 4 4071087129 0 62500 = true := by
  decide +kernel

private theorem partW463k13h13_33 : entry false policyW463k13h13 13 13 63847 56959 4 4071019791 0 62500 = true := by
  decide +kernel

private theorem partW463k13h13_34 : entry false policyW463k13h13 13 13 56959 51482 4 4070963715 0 62500 = true := by
  decide +kernel

private theorem partW463k13h13_35 : entry false policyW463k13h13 13 13 51482 47473 4 4072916659 0 62500 = true := by
  decide +kernel

private theorem partW463k13h13_36 : entry false policyW463k13h13 13 13 47473 44419 4 4072880605 0 62500 = true := by
  decide +kernel

private theorem partW463k13h13_37 : entry false policyW463k13h13 13 13 44419 41950 4 4072852107 0 62500 = true := by
  decide +kernel

private theorem partW463k13h13_38 : entry false policyW463k13h13 13 13 41950 40132 4 4092828361 0 62500 = true := by
  decide +kernel

private theorem partW463k13h13_40 : entry false policyW463k13h13 13 13 40132 35178 4 3892810213 0 31250 = true := by
  decide +kernel

private theorem partW463k13h13_41 : entry false policyW463k13h13 13 13 35178 31751 4 3892759125 0 31250 = true := by
  decide +kernel

private theorem partW463k13h13_42 : entry false policyW463k13h13 13 13 31751 29386 4 3892721647 0 31250 = true := by
  decide +kernel

private theorem partW463k13h13_43 : entry false policyW463k13h13 13 13 29386 27936 4 3892694587 0 31250 = true := by
  decide +kernel

private theorem partW463k13h13_45 : entry false policyW463k13h13 13 13 27936 25165 4 3692677257 0 15625 = true := by
  decide +kernel

private theorem partW463k13h13_46 : entry false policyW463k13h13 13 13 25165 23410 4 3692643233 0 15625 = true := by
  decide +kernel

private theorem partW463k13h13_47 : entry false policyW463k13h13 13 13 23410 21616 4 982213599226 0 15625 = true := by
  decide +kernel

private theorem partW463k13h13_48 : entry false policyW463k13h13 13 13 21616 17830 4 990755583850 0 15625 = true := by
  decide +kernel

private theorem partW463k13h13_49 : entry false policyW463k13h13 13 13 17830 9450 4 1008925548042 0 15625 = true := by
  decide +kernel

private theorem partW463k13h13_50 : entry false policyW463k13h13 13 13 9450 0 2 393846 0 15625 = true := by
  decide +kernel

private theorem partW463k13h13_51 : entry false policyW463k13h13 13 13 27936 25067 4 3692608233 15625 31250 = true := by
  decide +kernel

private theorem partW463k13h13_52 : entry false policyW463k13h13 13 13 25067 22769 4 3692566299 15625 31250 = true := by
  decide +kernel

private theorem partW463k13h13_53 : entry false policyW463k13h13 13 13 22769 18547 4 923229449664 15625 31250 = true := by
  decide +kernel

private theorem partW463k13h13_54 : entry false policyW463k13h13 13 13 18547 8554 3 451858 15625 31250 = true := by
  decide +kernel

private theorem partW463k13h13_55 : entry false policyW463k13h13 13 13 8554 0 2 149568 15625 31250 = true := by
  decide +kernel

private theorem chainW463k13h13_44 : ChainAt false policyW463k13h13 13 13 27936 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partW463k13h13_45 (ChainAt.cons partW463k13h13_46 (ChainAt.cons partW463k13h13_47 (ChainAt.cons partW463k13h13_48 (ChainAt.cons partW463k13h13_49 (ChainAt.endAt partW463k13h13_50)))))) (ChainAt.cons partW463k13h13_51 (ChainAt.cons partW463k13h13_52 (ChainAt.cons partW463k13h13_53 (ChainAt.cons partW463k13h13_54 (ChainAt.endAt partW463k13h13_55)))))

private theorem chainW463k13h13_41 : ChainAt false policyW463k13h13 13 13 35178 0 31250 :=
  ChainAt.cons partW463k13h13_41 (ChainAt.cons partW463k13h13_42 (ChainAt.cons partW463k13h13_43 (chainW463k13h13_44)))

private theorem partW463k13h13_56 : entry false policyW463k13h13 13 13 40132 34200 4 4092700893 31250 62500 = true := by
  decide +kernel

private theorem partW463k13h13_57 : entry false policyW463k13h13 13 13 34200 29560 4 4092620325 31250 62500 = true := by
  decide +kernel

private theorem partW463k13h13_58 : entry false policyW463k13h13 13 13 29560 26204 4 4094547901 31250 62500 = true := by
  decide +kernel

private theorem partW463k13h13_59 : entry false policyW463k13h13 13 13 26204 22645 4 3892487531 31250 62500 = true := by
  decide +kernel

private theorem partW463k13h13_60 : entry false policyW463k13h13 13 13 22645 13812 4 408420 31250 62500 = true := by
  decide +kernel

private theorem chainW463k13h13_61 : ChainAt false policyW463k13h13 13 13 13812 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13812) < 31250)

private theorem chainW463k13h13_57 : ChainAt false policyW463k13h13 13 13 34200 31250 62500 :=
  ChainAt.cons partW463k13h13_57 (ChainAt.cons partW463k13h13_58 (ChainAt.cons partW463k13h13_59 (ChainAt.cons partW463k13h13_60 (chainW463k13h13_61))))

private theorem chainW463k13h13_39 : ChainAt false policyW463k13h13 13 13 40132 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partW463k13h13_40 (chainW463k13h13_41)) (ChainAt.cons partW463k13h13_56 (chainW463k13h13_57))

private theorem partW463k13h13_62 : entry false policyW463k13h13 13 13 72638 61332 4 4472957781 62500 125000 = true := by
  decide +kernel

private theorem partW463k13h13_63 : entry false policyW463k13h13 13 13 61332 52672 4 4672839611 62500 125000 = true := by
  decide +kernel

private theorem partW463k13h13_64 : entry false policyW463k13h13 13 13 52672 43868 4 4472733119 62500 125000 = true := by
  decide +kernel

private theorem partW463k13h13_65 : entry false policyW463k13h13 13 13 43868 34522 4 4494600879 62500 125000 = true := by
  decide +kernel

private theorem partW463k13h13_66 : entry false policyW463k13h13 13 13 34522 22646 4 4094394819 62500 125000 = true := by
  decide +kernel

private theorem chainW463k13h13_67 : ChainAt false policyW463k13h13 13 13 22646 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 22646) < 62500)

private theorem chainW463k13h13_31 : ChainAt false policyW463k13h13 13 13 72638 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW463k13h13_32 (ChainAt.cons partW463k13h13_33 (ChainAt.cons partW463k13h13_34 (ChainAt.cons partW463k13h13_35 (ChainAt.cons partW463k13h13_36 (ChainAt.cons partW463k13h13_37 (ChainAt.cons partW463k13h13_38 (chainW463k13h13_39)))))))) (ChainAt.cons partW463k13h13_62 (ChainAt.cons partW463k13h13_63 (ChainAt.cons partW463k13h13_64 (ChainAt.cons partW463k13h13_65 (ChainAt.cons partW463k13h13_66 (chainW463k13h13_67))))))

private theorem chainW463k13h13_27 : ChainAt false policyW463k13h13 13 13 79114 0 125000 :=
  ChainAt.cons partW463k13h13_27 (ChainAt.cons partW463k13h13_28 (ChainAt.cons partW463k13h13_29 (ChainAt.cons partW463k13h13_30 (chainW463k13h13_31))))

private theorem chainW463k13h13_13 : ChainAt false policyW463k13h13 13 13 188924 0 125000 :=
  ChainAt.cons partW463k13h13_13 (ChainAt.cons partW463k13h13_14 (ChainAt.cons partW463k13h13_15 (ChainAt.cons partW463k13h13_16 (ChainAt.cons partW463k13h13_17 (ChainAt.cons partW463k13h13_18 (ChainAt.cons partW463k13h13_19 (ChainAt.cons partW463k13h13_20 (ChainAt.cons partW463k13h13_21 (ChainAt.cons partW463k13h13_22 (ChainAt.cons partW463k13h13_23 (ChainAt.cons partW463k13h13_24 (ChainAt.cons partW463k13h13_25 (ChainAt.cons partW463k13h13_26 (chainW463k13h13_27))))))))))))))

private theorem partW463k13h13_68 : entry false policyW463k13h13 13 13 188924 170940 3 4649703701 125000 250000 = true := by
  decide +kernel

private theorem partW463k13h13_69 : entry false policyW463k13h13 13 13 170940 153873 3 4449600173 125000 250000 = true := by
  decide +kernel

private theorem partW463k13h13_70 : entry false policyW463k13h13 13 13 153873 137830 3 4449494143 125000 250000 = true := by
  decide +kernel

private theorem partW463k13h13_71 : entry false policyW463k13h13 13 13 137830 118605 3 4451385409 125000 250000 = true := by
  decide +kernel

private theorem partW463k13h13_72 : entry false policyW463k13h13 13 13 118605 102425 3 4451239339 125000 250000 = true := by
  decide +kernel

private theorem partW463k13h13_73 : entry false policyW463k13h13 13 13 102425 89117 3 4451096889 125000 250000 = true := by
  decide +kernel

private theorem partW463k13h13_74 : entry false policyW463k13h13 13 13 89117 74727 4 4652958491 125000 250000 = true := by
  decide +kernel

private theorem partW463k13h13_75 : entry false policyW463k13h13 13 13 74727 57005 4 4674767743 125000 250000 = true := by
  decide +kernel

private theorem chainW463k13h13_76 : ChainAt false policyW463k13h13 13 13 57005 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 57005) < 125000)

private theorem chainW463k13h13_68 : ChainAt false policyW463k13h13 13 13 188924 125000 250000 :=
  ChainAt.cons partW463k13h13_68 (ChainAt.cons partW463k13h13_69 (ChainAt.cons partW463k13h13_70 (ChainAt.cons partW463k13h13_71 (ChainAt.cons partW463k13h13_72 (ChainAt.cons partW463k13h13_73 (ChainAt.cons partW463k13h13_74 (ChainAt.cons partW463k13h13_75 (chainW463k13h13_76))))))))

private theorem chainW463k13h13_12 : ChainAt false policyW463k13h13 13 13 188924 0 250000 :=
  ChainAt.split (mid:=125000) (chainW463k13h13_13) (chainW463k13h13_68)

private theorem partW463k13h13_77 : entry false policyW463k13h13 13 13 230201 206834 3 1895403 250000 500000 = true := by
  decide +kernel

private theorem partW463k13h13_78 : entry false policyW463k13h13 13 13 206834 194363 3 5049758787 250000 500000 = true := by
  decide +kernel

private theorem partW463k13h13_79 : entry false policyW463k13h13 13 13 194363 182772 3 5049676159 250000 500000 = true := by
  decide +kernel

private theorem partW463k13h13_80 : entry false policyW463k13h13 13 13 182772 170062 3 5049593725 250000 500000 = true := by
  decide +kernel

private theorem partW463k13h13_81 : entry false policyW463k13h13 13 13 170062 147305 3 4651495041 250000 500000 = true := by
  decide +kernel

private theorem partW463k13h13_82 : entry false policyW463k13h13 13 13 147305 129507 3 1284027 250000 500000 = true := by
  decide +kernel

private theorem partW463k13h13_83 : entry false policyW463k13h13 13 13 129507 109901 3 1072551 250000 500000 = true := by
  decide +kernel

private theorem partW463k13h13_84 : entry false policyW463k13h13 13 13 109901 75547 4 596741 250000 500000 = true := by
  decide +kernel

private theorem chainW463k13h13_85 : ChainAt false policyW463k13h13 13 13 75547 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 75547) < 250000)

private theorem chainW463k13h13_84 : ChainAt false policyW463k13h13 13 13 109901 250000 500000 :=
  ChainAt.cons partW463k13h13_84 (chainW463k13h13_85)

private theorem chainW463k13h13_5 : ChainAt false policyW463k13h13 13 13 230201 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW463k13h13_6 (ChainAt.cons partW463k13h13_7 (ChainAt.cons partW463k13h13_8 (ChainAt.cons partW463k13h13_9 (ChainAt.cons partW463k13h13_10 (ChainAt.cons partW463k13h13_11 (chainW463k13h13_12))))))) (ChainAt.cons partW463k13h13_77 (ChainAt.cons partW463k13h13_78 (ChainAt.cons partW463k13h13_79 (ChainAt.cons partW463k13h13_80 (ChainAt.cons partW463k13h13_81 (ChainAt.cons partW463k13h13_82 (ChainAt.cons partW463k13h13_83 (chainW463k13h13_84))))))))

private theorem partW463k13h13_86 : entry false policyW463k13h13 13 13 254000 218646 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW463k13h13_87 : entry false policyW463k13h13 13 13 218646 180373 3 1710931 500000 1000000 = true := by
  decide +kernel

private theorem chainW463k13h13_88 : ChainAt false policyW463k13h13 13 13 180373 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 180373) < 500000)

private theorem chainW463k13h13_0 : ChainAt false policyW463k13h13 13 13 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW463k13h13_1 (ChainAt.cons partW463k13h13_2 (ChainAt.cons partW463k13h13_3 (ChainAt.cons partW463k13h13_4 (chainW463k13h13_5))))) (ChainAt.cons partW463k13h13_86 (ChainAt.cons partW463k13h13_87 (chainW463k13h13_88)))

private theorem coverW463k13h13 : Covers false policyW463k13h13 13 13 :=
  chainW463k13h13_0

theorem rangeW463k13h13 : Section false 463 474 13 13 :=
  section_of (N:=463) (M:=474) (k:=13) (H:=13) (p:=10704) (u:=96486) (P:=25082) coverW463k13h13 tollW463k13h13 gainW463k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
