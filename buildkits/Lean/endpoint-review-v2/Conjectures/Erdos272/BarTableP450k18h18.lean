module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 450 to 462, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP450k18h18 : Mid.Policy := ⟨450, 462, 36, 18, 13368, 101601, false⟩

private theorem gainP450k18h18 : WorstPoint.Gram.checkGain false 18 34031 450 13 = true := by
  decide +kernel

private theorem tollP450k18h18 : WorstPoint.crestToll policyP450k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP450k18h18_1 : entry false policyP450k18h18 18 18 254000 250717 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partP450k18h18_3 : entry false policyP450k18h18 18 18 250717 236117 5 6054006055 0 250000 = true := by
  decide +kernel

private theorem partP450k18h18_4 : entry false policyP450k18h18 18 18 236117 231412 5 5855954531 0 250000 = true := by
  decide +kernel

private theorem partP450k18h18_5 : entry false policyP450k18h18 18 18 231412 229667 5 5855935069 0 250000 = true := by
  decide +kernel

private theorem partP450k18h18_6 : entry false policyP450k18h18 18 18 229667 226212 4 5855927799 0 250000 = true := by
  decide +kernel

private theorem partP450k18h18_7 : entry false policyP450k18h18 18 18 226212 222337 5 5855913325 0 250000 = true := by
  decide +kernel

private theorem partP450k18h18_8 : entry false policyP450k18h18 18 18 222337 220199 5 5853896959 0 250000 = true := by
  decide +kernel

private theorem partP450k18h18_10 : entry false policyP450k18h18 18 18 220199 210571 5 5653887669 0 125000 = true := by
  decide +kernel

private theorem partP450k18h18_11 : entry false policyP450k18h18 18 18 210571 205609 5 5453845975 0 125000 = true := by
  decide +kernel

private theorem partP450k18h18_12 : entry false policyP450k18h18 18 18 205609 202162 5 5453824219 0 125000 = true := by
  decide +kernel

private theorem partP450k18h18_13 : entry false policyP450k18h18 18 18 202162 200390 5 5453808951 0 125000 = true := by
  decide +kernel

private theorem partP450k18h18_15 : entry false policyP450k18h18 18 18 200390 191073 5 5253800851 0 62500 = true := by
  decide +kernel

private theorem partP450k18h18_16 : entry false policyP450k18h18 18 18 191073 184774 5 5253758729 0 62500 = true := by
  decide +kernel

private theorem partP450k18h18_17 : entry false policyP450k18h18 18 18 184774 178099 5 5253729667 0 62500 = true := by
  decide +kernel

private theorem partP450k18h18_18 : entry false policyP450k18h18 18 18 178099 173023 5 5053698125 0 62500 = true := by
  decide +kernel

private theorem partP450k18h18_19 : entry false policyP450k18h18 18 18 173023 168535 5 5053673895 0 62500 = true := by
  decide +kernel

private theorem partP450k18h18_20 : entry false policyP450k18h18 18 18 168535 165803 5 5053652175 0 62500 = true := by
  decide +kernel

private theorem partP450k18h18_21 : entry false policyP450k18h18 18 18 165803 162918 5 5053638811 0 62500 = true := by
  decide +kernel

private theorem partP450k18h18_22 : entry false policyP450k18h18 18 18 162918 160904 5 5053624579 0 62500 = true := by
  decide +kernel

private theorem partP450k18h18_24 : entry false policyP450k18h18 18 18 160904 154555 5 5053614567 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_25 : entry false policyP450k18h18 18 18 154555 149524 5 5053582593 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_26 : entry false policyP450k18h18 18 18 149524 145179 5 5053556787 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_27 : entry false policyP450k18h18 18 18 145179 140256 5 392887921982 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_28 : entry false policyP450k18h18 18 18 140256 133513 5 410275913306 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_29 : entry false policyP450k18h18 18 18 133513 123709 5 434309900886 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_30 : entry false policyP450k18h18 18 18 123709 110383 5 469725881616 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_31 : entry false policyP450k18h18 18 18 110383 91663 5 518799852756 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_32 : entry false policyP450k18h18 18 18 91663 67643 4 641839857874 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_33 : entry false policyP450k18h18 18 18 67643 38156 4 739075784406 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_34 : entry false policyP450k18h18 18 18 38156 2238 4 865607651950 0 31250 = true := by
  decide +kernel

private theorem partP450k18h18_35 : entry false policyP450k18h18 18 18 2238 0 2 194232 0 31250 = true := by
  decide +kernel

private theorem chainP450k18h18_27 : ChainAt false policyP450k18h18 18 18 145179 0 31250 :=
  ChainAt.cons partP450k18h18_27 (ChainAt.cons partP450k18h18_28 (ChainAt.cons partP450k18h18_29 (ChainAt.cons partP450k18h18_30 (ChainAt.cons partP450k18h18_31 (ChainAt.cons partP450k18h18_32 (ChainAt.cons partP450k18h18_33 (ChainAt.cons partP450k18h18_34 (ChainAt.endAt partP450k18h18_35))))))))

private theorem partP450k18h18_36 : entry false policyP450k18h18 18 18 160904 152044 5 5053598453 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_37 : entry false policyP450k18h18 18 18 152044 145474 5 5053551273 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_38 : entry false policyP450k18h18 18 18 145474 140118 5 278663788900 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_39 : entry false policyP450k18h18 18 18 140118 133161 5 297331777556 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_40 : entry false policyP450k18h18 18 18 133161 124109 5 321807762072 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_41 : entry false policyP450k18h18 18 18 124109 110362 5 354059740518 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_42 : entry false policyP450k18h18 18 18 110362 91941 5 403949704210 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_43 : entry false policyP450k18h18 18 18 91941 68280 5 472651646932 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_44 : entry false policyP450k18h18 18 18 68280 39831 5 564323551816 31250 62500 = true := by
  decide +kernel

private theorem partP450k18h18_45 : entry false policyP450k18h18 18 18 39831 6777 4 692962 31250 62500 = true := by
  decide +kernel

private theorem chainP450k18h18_46 : ChainAt false policyP450k18h18 18 18 6777 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 6777) < 31250)

private theorem chainP450k18h18_39 : ChainAt false policyP450k18h18 18 18 140118 31250 62500 :=
  ChainAt.cons partP450k18h18_39 (ChainAt.cons partP450k18h18_40 (ChainAt.cons partP450k18h18_41 (ChainAt.cons partP450k18h18_42 (ChainAt.cons partP450k18h18_43 (ChainAt.cons partP450k18h18_44 (ChainAt.cons partP450k18h18_45 (chainP450k18h18_46)))))))

private theorem chainP450k18h18_23 : ChainAt false policyP450k18h18 18 18 160904 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP450k18h18_24 (ChainAt.cons partP450k18h18_25 (ChainAt.cons partP450k18h18_26 (chainP450k18h18_27)))) (ChainAt.cons partP450k18h18_36 (ChainAt.cons partP450k18h18_37 (ChainAt.cons partP450k18h18_38 (chainP450k18h18_39))))

private theorem partP450k18h18_47 : entry false policyP450k18h18 18 18 200390 188512 5 5453785261 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_48 : entry false policyP450k18h18 18 18 188512 178088 5 5253726423 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_49 : entry false policyP450k18h18 18 18 178088 170264 5 5253673121 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_50 : entry false policyP450k18h18 18 18 170264 163329 5 5053631667 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_51 : entry false policyP450k18h18 18 18 163329 157921 5 5053594125 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_52 : entry false policyP450k18h18 18 18 157921 154279 5 5053564165 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_53 : entry false policyP450k18h18 18 18 154279 151444 5 5053543631 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_54 : entry false policyP450k18h18 18 18 151444 149319 5 5053527437 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_55 : entry false policyP450k18h18 18 18 149319 147235 5 5053515173 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_56 : entry false policyP450k18h18 18 18 147235 145606 5 5055503041 62500 125000 = true := by
  decide +kernel

private theorem partP450k18h18_58 : entry false policyP450k18h18 18 18 145606 138768 5 5075493501 62500 93750 = true := by
  decide +kernel

private theorem partP450k18h18_59 : entry false policyP450k18h18 18 18 138768 130438 5 189895637436 62500 93750 = true := by
  decide +kernel

private theorem partP450k18h18_60 : entry false policyP450k18h18 18 18 130438 118832 5 218925614876 62500 93750 = true := by
  decide +kernel

private theorem partP450k18h18_61 : entry false policyP450k18h18 18 18 118832 103211 5 259997580348 62500 93750 = true := by
  decide +kernel

private theorem partP450k18h18_62 : entry false policyP450k18h18 18 18 103211 83243 5 316499526778 62500 93750 = true := by
  decide +kernel

private theorem partP450k18h18_63 : entry false policyP450k18h18 18 18 83243 59110 5 390927441532 62500 93750 = true := by
  decide +kernel

private theorem partP450k18h18_64 : entry false policyP450k18h18 18 18 59110 30835 5 484545293798 62500 93750 = true := by
  decide +kernel

private theorem partP450k18h18_65 : entry false policyP450k18h18 18 18 30835 0 3 716216941006 62500 93750 = true := by
  decide +kernel

private theorem chainP450k18h18_59 : ChainAt false policyP450k18h18 18 18 138768 62500 93750 :=
  ChainAt.cons partP450k18h18_59 (ChainAt.cons partP450k18h18_60 (ChainAt.cons partP450k18h18_61 (ChainAt.cons partP450k18h18_62 (ChainAt.cons partP450k18h18_63 (ChainAt.cons partP450k18h18_64 (ChainAt.endAt partP450k18h18_65))))))

private theorem partP450k18h18_66 : entry false policyP450k18h18 18 18 145606 136249 5 5075468345 93750 125000 = true := by
  decide +kernel

private theorem partP450k18h18_67 : entry false policyP450k18h18 18 18 136249 126529 5 87649490578 93750 125000 = true := by
  decide +kernel

private theorem partP450k18h18_68 : entry false policyP450k18h18 18 18 126529 114040 5 121279458166 93750 125000 = true := by
  decide +kernel

private theorem partP450k18h18_69 : entry false policyP450k18h18 18 18 114040 97700 5 165227411196 93750 125000 = true := by
  decide +kernel

private theorem partP450k18h18_70 : entry false policyP450k18h18 18 18 97700 77340 5 224057337620 93750 125000 = true := by
  decide +kernel

private theorem partP450k18h18_71 : entry false policyP450k18h18 18 18 77340 53294 5 299645215054 93750 125000 = true := by
  decide +kernel

private theorem partP450k18h18_72 : entry false policyP450k18h18 18 18 53294 21313 5 563796 93750 125000 = true := by
  decide +kernel

private theorem chainP450k18h18_73 : ChainAt false policyP450k18h18 18 18 21313 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 21313) < 93750)

private theorem chainP450k18h18_67 : ChainAt false policyP450k18h18 18 18 136249 93750 125000 :=
  ChainAt.cons partP450k18h18_67 (ChainAt.cons partP450k18h18_68 (ChainAt.cons partP450k18h18_69 (ChainAt.cons partP450k18h18_70 (ChainAt.cons partP450k18h18_71 (ChainAt.cons partP450k18h18_72 (chainP450k18h18_73))))))

private theorem chainP450k18h18_57 : ChainAt false policyP450k18h18 18 18 145606 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP450k18h18_58 (chainP450k18h18_59)) (ChainAt.cons partP450k18h18_66 (chainP450k18h18_67))

private theorem chainP450k18h18_14 : ChainAt false policyP450k18h18 18 18 200390 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP450k18h18_15 (ChainAt.cons partP450k18h18_16 (ChainAt.cons partP450k18h18_17 (ChainAt.cons partP450k18h18_18 (ChainAt.cons partP450k18h18_19 (ChainAt.cons partP450k18h18_20 (ChainAt.cons partP450k18h18_21 (ChainAt.cons partP450k18h18_22 (chainP450k18h18_23))))))))) (ChainAt.cons partP450k18h18_47 (ChainAt.cons partP450k18h18_48 (ChainAt.cons partP450k18h18_49 (ChainAt.cons partP450k18h18_50 (ChainAt.cons partP450k18h18_51 (ChainAt.cons partP450k18h18_52 (ChainAt.cons partP450k18h18_53 (ChainAt.cons partP450k18h18_54 (ChainAt.cons partP450k18h18_55 (ChainAt.cons partP450k18h18_56 (chainP450k18h18_57)))))))))))

private theorem chainP450k18h18_13 : ChainAt false policyP450k18h18 18 18 202162 0 125000 :=
  ChainAt.cons partP450k18h18_13 (chainP450k18h18_14)

private theorem partP450k18h18_74 : entry false policyP450k18h18 18 18 220199 206158 5 5655868663 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_75 : entry false policyP450k18h18 18 18 206158 199773 5 5453797017 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_76 : entry false policyP450k18h18 18 18 199773 195039 4 5453763407 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_77 : entry false policyP450k18h18 18 18 195039 188158 5 5453737993 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_78 : entry false policyP450k18h18 18 18 188158 184404 5 5453700255 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_79 : entry false policyP450k18h18 18 18 184404 179892 5 5453679243 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_80 : entry false policyP450k18h18 18 18 179892 177198 5 5453653569 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_81 : entry false policyP450k18h18 18 18 177198 174851 5 5253637813 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_82 : entry false policyP450k18h18 18 18 174851 172808 5 5255624117 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_83 : entry false policyP450k18h18 18 18 172808 171237 5 5255612079 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_84 : entry false policyP450k18h18 18 18 171237 169782 5 5255602751 125000 250000 = true := by
  decide +kernel

private theorem partP450k18h18_86 : entry false policyP450k18h18 18 18 169782 161553 5 5255594053 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_87 : entry false policyP450k18h18 18 18 161553 155696 5 5255543747 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_88 : entry false policyP450k18h18 18 18 155696 150570 5 5255506705 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_89 : entry false policyP450k18h18 18 18 150570 144877 5 5255473359 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_90 : entry false policyP450k18h18 18 18 144877 139070 5 5275435237 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_91 : entry false policyP450k18h18 18 18 139070 134420 5 5275395009 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_92 : entry false policyP450k18h18 18 18 134420 130271 5 1356464 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_93 : entry false policyP450k18h18 18 18 130271 124975 5 1325906 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_94 : entry false policyP450k18h18 18 18 124975 118102 5 16517302100 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_95 : entry false policyP450k18h18 18 18 118102 109587 5 40373271146 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_96 : entry false policyP450k18h18 18 18 109587 99131 5 70275228542 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_97 : entry false policyP450k18h18 18 18 99131 86439 5 107545167900 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_98 : entry false policyP450k18h18 18 18 86439 70129 5 922476 125000 187500 = true := by
  decide +kernel

private theorem partP450k18h18_99 : entry false policyP450k18h18 18 18 70129 44647 5 214346898956 125000 187500 = true := by
  decide +kernel

private theorem chainP450k18h18_100 : ChainAt false policyP450k18h18 18 18 44647 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 44647) < 125000)

private theorem chainP450k18h18_91 : ChainAt false policyP450k18h18 18 18 139070 125000 187500 :=
  ChainAt.cons partP450k18h18_91 (ChainAt.cons partP450k18h18_92 (ChainAt.cons partP450k18h18_93 (ChainAt.cons partP450k18h18_94 (ChainAt.cons partP450k18h18_95 (ChainAt.cons partP450k18h18_96 (ChainAt.cons partP450k18h18_97 (ChainAt.cons partP450k18h18_98 (ChainAt.cons partP450k18h18_99 (chainP450k18h18_100)))))))))

private theorem partP450k18h18_101 : entry false policyP450k18h18 18 18 169782 159421 5 5255550219 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_102 : entry false policyP450k18h18 18 18 159421 148595 5 5255476751 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_103 : entry false policyP450k18h18 18 18 148595 139574 5 5255394287 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_104 : entry false policyP450k18h18 18 18 139574 132504 5 5275320053 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_105 : entry false policyP450k18h18 18 18 132504 126839 5 5275257451 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_106 : entry false policyP450k18h18 18 18 126839 120492 5 1198566 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_107 : entry false policyP450k18h18 18 18 120492 112877 5 1133988 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_108 : entry false policyP450k18h18 18 18 112877 102896 5 1048326 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_109 : entry false policyP450k18h18 18 18 102896 87624 5 915688 187500 250000 = true := by
  decide +kernel

private theorem partP450k18h18_110 : entry false policyP450k18h18 18 18 87624 59216 5 586420 187500 250000 = true := by
  decide +kernel

private theorem chainP450k18h18_111 : ChainAt false policyP450k18h18 18 18 59216 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 59216) < 187500)

private theorem chainP450k18h18_106 : ChainAt false policyP450k18h18 18 18 126839 187500 250000 :=
  ChainAt.cons partP450k18h18_106 (ChainAt.cons partP450k18h18_107 (ChainAt.cons partP450k18h18_108 (ChainAt.cons partP450k18h18_109 (ChainAt.cons partP450k18h18_110 (chainP450k18h18_111)))))

private theorem chainP450k18h18_85 : ChainAt false policyP450k18h18 18 18 169782 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP450k18h18_86 (ChainAt.cons partP450k18h18_87 (ChainAt.cons partP450k18h18_88 (ChainAt.cons partP450k18h18_89 (ChainAt.cons partP450k18h18_90 (chainP450k18h18_91)))))) (ChainAt.cons partP450k18h18_101 (ChainAt.cons partP450k18h18_102 (ChainAt.cons partP450k18h18_103 (ChainAt.cons partP450k18h18_104 (ChainAt.cons partP450k18h18_105 (chainP450k18h18_106))))))

private theorem chainP450k18h18_77 : ChainAt false policyP450k18h18 18 18 195039 125000 250000 :=
  ChainAt.cons partP450k18h18_77 (ChainAt.cons partP450k18h18_78 (ChainAt.cons partP450k18h18_79 (ChainAt.cons partP450k18h18_80 (ChainAt.cons partP450k18h18_81 (ChainAt.cons partP450k18h18_82 (ChainAt.cons partP450k18h18_83 (ChainAt.cons partP450k18h18_84 (chainP450k18h18_85))))))))

private theorem chainP450k18h18_9 : ChainAt false policyP450k18h18 18 18 220199 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP450k18h18_10 (ChainAt.cons partP450k18h18_11 (ChainAt.cons partP450k18h18_12 (chainP450k18h18_13)))) (ChainAt.cons partP450k18h18_74 (ChainAt.cons partP450k18h18_75 (ChainAt.cons partP450k18h18_76 (chainP450k18h18_77))))

private theorem partP450k18h18_112 : entry false policyP450k18h18 18 18 250717 226555 5 1999 250000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_113 : entry false policyP450k18h18 18 18 226555 211508 5 6055880319 250000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_114 : entry false policyP450k18h18 18 18 211508 205623 4 5855789187 250000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_115 : entry false policyP450k18h18 18 18 205623 203148 4 5855751811 250000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_116 : entry false policyP450k18h18 18 18 203148 197080 5 5855735751 250000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_117 : entry false policyP450k18h18 18 18 197080 194691 5 5855695457 250000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_118 : entry false policyP450k18h18 18 18 194691 192896 5 5653679011 250000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_120 : entry false policyP450k18h18 18 18 192896 182435 5 5453666455 250000 375000 = true := by
  decide +kernel

private theorem partP450k18h18_121 : entry false policyP450k18h18 18 18 182435 173626 5 5455591641 250000 375000 = true := by
  decide +kernel

private theorem partP450k18h18_122 : entry false policyP450k18h18 18 18 173626 161845 5 5455524367 250000 375000 = true := by
  decide +kernel

private theorem partP450k18h18_123 : entry false policyP450k18h18 18 18 161845 151885 5 5455426709 250000 375000 = true := by
  decide +kernel

private theorem partP450k18h18_124 : entry false policyP450k18h18 18 18 151885 143761 5 5455335175 250000 375000 = true := by
  decide +kernel

private theorem partP450k18h18_125 : entry false policyP450k18h18 18 18 143761 135366 5 5455252195 250000 375000 = true := by
  decide +kernel

private theorem partP450k18h18_126 : entry false policyP450k18h18 18 18 135366 126153 5 5475155345 250000 375000 = true := by
  decide +kernel

private theorem partP450k18h18_127 : entry false policyP450k18h18 18 18 126153 115293 5 1023120 250000 375000 = true := by
  decide +kernel

private theorem partP450k18h18_128 : entry false policyP450k18h18 18 18 115293 94926 5 812716 250000 375000 = true := by
  decide +kernel

private theorem chainP450k18h18_129 : ChainAt false policyP450k18h18 18 18 94926 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 94926) < 250000)

private theorem chainP450k18h18_122 : ChainAt false policyP450k18h18 18 18 173626 250000 375000 :=
  ChainAt.cons partP450k18h18_122 (ChainAt.cons partP450k18h18_123 (ChainAt.cons partP450k18h18_124 (ChainAt.cons partP450k18h18_125 (ChainAt.cons partP450k18h18_126 (ChainAt.cons partP450k18h18_127 (ChainAt.cons partP450k18h18_128 (chainP450k18h18_129)))))))

private theorem partP450k18h18_130 : entry false policyP450k18h18 18 18 192896 175694 5 1560505 375000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_131 : entry false policyP450k18h18 18 18 175694 157828 5 1366233 375000 500000 = true := by
  decide +kernel

private theorem partP450k18h18_132 : entry false policyP450k18h18 18 18 157828 133484 5 1051225 375000 500000 = true := by
  decide +kernel

private theorem chainP450k18h18_133 : ChainAt false policyP450k18h18 18 18 133484 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 133484) < 375000)

private theorem chainP450k18h18_132 : ChainAt false policyP450k18h18 18 18 157828 375000 500000 :=
  ChainAt.cons partP450k18h18_132 (chainP450k18h18_133)

private theorem chainP450k18h18_119 : ChainAt false policyP450k18h18 18 18 192896 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP450k18h18_120 (ChainAt.cons partP450k18h18_121 (chainP450k18h18_122))) (ChainAt.cons partP450k18h18_130 (ChainAt.cons partP450k18h18_131 (chainP450k18h18_132)))

private theorem chainP450k18h18_2 : ChainAt false policyP450k18h18 18 18 250717 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP450k18h18_3 (ChainAt.cons partP450k18h18_4 (ChainAt.cons partP450k18h18_5 (ChainAt.cons partP450k18h18_6 (ChainAt.cons partP450k18h18_7 (ChainAt.cons partP450k18h18_8 (chainP450k18h18_9))))))) (ChainAt.cons partP450k18h18_112 (ChainAt.cons partP450k18h18_113 (ChainAt.cons partP450k18h18_114 (ChainAt.cons partP450k18h18_115 (ChainAt.cons partP450k18h18_116 (ChainAt.cons partP450k18h18_117 (ChainAt.cons partP450k18h18_118 (chainP450k18h18_119))))))))

private theorem partP450k18h18_134 : entry false policyP450k18h18 18 18 254000 231353 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP450k18h18_135 : entry false policyP450k18h18 18 18 231353 203800 5 1842647 500000 1000000 = true := by
  decide +kernel

private theorem partP450k18h18_136 : entry false policyP450k18h18 18 18 203800 171548 5 1515687 500000 1000000 = true := by
  decide +kernel

private theorem chainP450k18h18_137 : ChainAt false policyP450k18h18 18 18 171548 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 171548) < 500000)

private theorem chainP450k18h18_0 : ChainAt false policyP450k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP450k18h18_1 (chainP450k18h18_2)) (ChainAt.cons partP450k18h18_134 (ChainAt.cons partP450k18h18_135 (ChainAt.cons partP450k18h18_136 (chainP450k18h18_137))))

private theorem coverP450k18h18 : Covers false policyP450k18h18 18 18 :=
  chainP450k18h18_0

theorem rangeP450k18h18 : Section false 450 462 18 18 :=
  section_of (N:=450) (M:=462) (k:=18) (H:=18) (p:=13368) (u:=101601) (P:=34031) coverP450k18h18 tollP450k18h18 gainP450k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
