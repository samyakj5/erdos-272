module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k20h20 : Mid.Policy := ⟨632, 689, 8, 5, 11474, 102656, false⟩

private theorem gainS632k20h20 : WorstPoint.Gram.checkGain true 20 51104 632 58 = true := by
  decide +kernel

private theorem tollS632k20h20 : WorstPoint.hitToll policyS632k20h20 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k20h20_0 : entry true policyS632k20h20 20 20 254000 173372 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_1 : entry true policyS632k20h20 20 20 173372 163326 5 1668721 0 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_2 : entry true policyS632k20h20 20 20 163326 158620 5 1619747 0 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_3 : entry true policyS632k20h20 20 20 158620 156572 5 1596287 0 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_4 : entry true policyS632k20h20 20 20 156572 155510 5 1585969 0 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_5 : entry true policyS632k20h20 20 20 155510 155036 5 1580593 0 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_7 : entry true policyS632k20h20 20 20 155036 145000 5 1578187 0 191838 = true := by
  decide +kernel

private theorem partS632k20h20_8 : entry true policyS632k20h20 20 20 145000 141467 5 1526357 0 191838 = true := by
  decide +kernel

private theorem partS632k20h20_9 : entry true policyS632k20h20 20 20 141467 139992 5 1507685 0 191838 = true := by
  decide +kernel

private theorem partS632k20h20_10 : entry true policyS632k20h20 20 20 139992 139508 5 1499823 0 191838 = true := by
  decide +kernel

private theorem partS632k20h20_12 : entry true policyS632k20h20 20 20 139508 132378 5 1497233 0 95919 = true := by
  decide +kernel

private theorem partS632k20h20_13 : entry true policyS632k20h20 20 20 132378 129553 5 1458553 0 95919 = true := by
  decide +kernel

private theorem partS632k20h20_14 : entry true policyS632k20h20 20 20 129553 128433 5 1442941 0 95919 = true := by
  decide +kernel

private theorem partS632k20h20_15 : entry true policyS632k20h20 20 20 128433 127974 5 1436705 0 95919 = true := by
  decide +kernel

private theorem partS632k20h20_17 : entry true policyS632k20h20 20 20 127974 122705 5 1434141 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_18 : entry true policyS632k20h20 20 20 122705 117396 5 1404372 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_19 : entry true policyS632k20h20 20 20 117396 109728 5 1373724 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_20 : entry true policyS632k20h20 20 20 109728 99186 5 1328210 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_21 : entry true policyS632k20h20 20 20 99186 85367 5 1262954 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_22 : entry true policyS632k20h20 20 20 85367 67371 5 1171906 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_23 : entry true policyS632k20h20 20 20 67371 43607 5 1041438 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_24 : entry true policyS632k20h20 20 20 43607 10935 5 838492 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_25 : entry true policyS632k20h20 20 20 10935 0 2 421484 0 47959 = true := by
  decide +kernel

private theorem partS632k20h20_26 : entry true policyS632k20h20 20 20 127974 122261 5 1392609 47959 95919 = true := by
  decide +kernel

private theorem partS632k20h20_27 : entry true policyS632k20h20 20 20 122261 116854 5 1356778 47959 95919 = true := by
  decide +kernel

private theorem partS632k20h20_28 : entry true policyS632k20h20 20 20 116854 109763 5 1321900 47959 95919 = true := by
  decide +kernel

private theorem partS632k20h20_29 : entry true policyS632k20h20 20 20 109763 100411 5 1274592 47959 95919 = true := by
  decide +kernel

private theorem partS632k20h20_30 : entry true policyS632k20h20 20 20 100411 88357 5 1209120 47959 95919 = true := by
  decide +kernel

private theorem partS632k20h20_31 : entry true policyS632k20h20 20 20 88357 72739 5 1118550 47959 95919 = true := by
  decide +kernel

private theorem partS632k20h20_32 : entry true policyS632k20h20 20 20 72739 52434 5 987574 47959 95919 = true := by
  decide +kernel

private theorem partS632k20h20_33 : entry true policyS632k20h20 20 20 52434 25069 5 780642 47959 95919 = true := by
  decide +kernel

private theorem partS632k20h20_34 : entry true policyS632k20h20 20 20 25069 0 3 262312 47959 95919 = true := by
  decide +kernel

private theorem chainS632k20h20_16 : ChainAt true policyS632k20h20 20 20 127974 0 95919 :=
  ChainAt.split (mid:=47959) (ChainAt.cons partS632k20h20_17 (ChainAt.cons partS632k20h20_18 (ChainAt.cons partS632k20h20_19 (ChainAt.cons partS632k20h20_20 (ChainAt.cons partS632k20h20_21 (ChainAt.cons partS632k20h20_22 (ChainAt.cons partS632k20h20_23 (ChainAt.cons partS632k20h20_24 (ChainAt.endAt partS632k20h20_25))))))))) (ChainAt.cons partS632k20h20_26 (ChainAt.cons partS632k20h20_27 (ChainAt.cons partS632k20h20_28 (ChainAt.cons partS632k20h20_29 (ChainAt.cons partS632k20h20_30 (ChainAt.cons partS632k20h20_31 (ChainAt.cons partS632k20h20_32 (ChainAt.cons partS632k20h20_33 (ChainAt.endAt partS632k20h20_34)))))))))

private theorem chainS632k20h20_13 : ChainAt true policyS632k20h20 20 20 132378 0 95919 :=
  ChainAt.cons partS632k20h20_13 (ChainAt.cons partS632k20h20_14 (ChainAt.cons partS632k20h20_15 (chainS632k20h20_16)))

private theorem partS632k20h20_35 : entry true policyS632k20h20 20 20 139508 132173 5 1420429 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_36 : entry true policyS632k20h20 20 20 132173 128115 5 1371567 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_37 : entry true policyS632k20h20 20 20 128115 126165 5 1343643 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_38 : entry true policyS632k20h20 20 20 126165 124906 5 1329980 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_39 : entry true policyS632k20h20 20 20 124906 123266 5 1321070 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_40 : entry true policyS632k20h20 20 20 123266 121227 5 1309358 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_41 : entry true policyS632k20h20 20 20 121227 118616 5 1294622 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_42 : entry true policyS632k20h20 20 20 118616 115214 5 1275458 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_43 : entry true policyS632k20h20 20 20 115214 110716 5 1249968 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_44 : entry true policyS632k20h20 20 20 110716 104791 5 1215286 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_45 : entry true policyS632k20h20 20 20 104791 97268 5 1167718 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_46 : entry true policyS632k20h20 20 20 97268 87699 5 1103740 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_47 : entry true policyS632k20h20 20 20 87699 75638 5 1015182 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_48 : entry true policyS632k20h20 20 20 75638 58313 5 887612 95919 191838 = true := by
  decide +kernel

private theorem partS632k20h20_49 : entry true policyS632k20h20 20 20 58313 30763 5 644992 95919 191838 = true := by
  decide +kernel

private theorem chainS632k20h20_50 : ChainAt true policyS632k20h20 20 20 30763 95919 191838 :=
  ChainAt.close (by decide +kernel : min 191838 (Maple.exteriorCost 30763) < 95919)

private theorem chainS632k20h20_36 : ChainAt true policyS632k20h20 20 20 132173 95919 191838 :=
  ChainAt.cons partS632k20h20_36 (ChainAt.cons partS632k20h20_37 (ChainAt.cons partS632k20h20_38 (ChainAt.cons partS632k20h20_39 (ChainAt.cons partS632k20h20_40 (ChainAt.cons partS632k20h20_41 (ChainAt.cons partS632k20h20_42 (ChainAt.cons partS632k20h20_43 (ChainAt.cons partS632k20h20_44 (ChainAt.cons partS632k20h20_45 (ChainAt.cons partS632k20h20_46 (ChainAt.cons partS632k20h20_47 (ChainAt.cons partS632k20h20_48 (ChainAt.cons partS632k20h20_49 (chainS632k20h20_50))))))))))))))

private theorem chainS632k20h20_11 : ChainAt true policyS632k20h20 20 20 139508 0 191838 :=
  ChainAt.split (mid:=95919) (ChainAt.cons partS632k20h20_12 (chainS632k20h20_13)) (ChainAt.cons partS632k20h20_35 (chainS632k20h20_36))

private theorem partS632k20h20_51 : entry true policyS632k20h20 20 20 155036 146520 5 1432383 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_52 : entry true policyS632k20h20 20 20 146520 140465 5 1365051 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_53 : entry true policyS632k20h20 20 20 140465 136170 5 1314209 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_54 : entry true policyS632k20h20 20 20 136170 133214 5 1276385 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_55 : entry true policyS632k20h20 20 20 133214 130916 5 1249391 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_56 : entry true policyS632k20h20 20 20 130916 129115 5 1227805 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_57 : entry true policyS632k20h20 20 20 129115 127851 5 1210493 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_58 : entry true policyS632k20h20 20 20 127851 126931 5 1198123 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_59 : entry true policyS632k20h20 20 20 126931 126272 5 1188999 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_60 : entry true policyS632k20h20 20 20 126272 125828 5 1182401 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_61 : entry true policyS632k20h20 20 20 125828 125308 5 1177923 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_62 : entry true policyS632k20h20 20 20 125308 124949 5 1172645 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_63 : entry true policyS632k20h20 20 20 124949 124672 5 1168983 191838 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_65 : entry true policyS632k20h20 20 20 124672 119834 5 1166142 191838 241902 = true := by
  decide +kernel

private theorem partS632k20h20_66 : entry true policyS632k20h20 20 20 119834 113475 5 1114784 191838 241902 = true := by
  decide +kernel

private theorem partS632k20h20_67 : entry true policyS632k20h20 20 20 113475 104888 5 1041174 191838 241902 = true := by
  decide +kernel

private theorem partS632k20h20_68 : entry true policyS632k20h20 20 20 104888 92760 5 926054 191838 241902 = true := by
  decide +kernel

private theorem partS632k20h20_69 : entry true policyS632k20h20 20 20 92760 72327 5 697784 191838 241902 = true := by
  decide +kernel

private theorem chainS632k20h20_70 : ChainAt true policyS632k20h20 20 20 72327 191838 241902 :=
  ChainAt.close (by decide +kernel : min 241902 (Maple.exteriorCost 72327) < 191838)

private theorem partS632k20h20_71 : entry true policyS632k20h20 20 20 124672 119600 5 1028857 241902 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_72 : entry true policyS632k20h20 20 20 119600 114480 5 947929 241902 1000000 = true := by
  decide +kernel

private theorem partS632k20h20_73 : entry true policyS632k20h20 20 20 114480 105112 5 848294 241902 1000000 = true := by
  decide +kernel

private theorem chainS632k20h20_74 : ChainAt true policyS632k20h20 20 20 105112 241902 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 105112) < 241902)

private theorem chainS632k20h20_64 : ChainAt true policyS632k20h20 20 20 124672 191838 1000000 :=
  ChainAt.split (mid:=241902) (ChainAt.cons partS632k20h20_65 (ChainAt.cons partS632k20h20_66 (ChainAt.cons partS632k20h20_67 (ChainAt.cons partS632k20h20_68 (ChainAt.cons partS632k20h20_69 (chainS632k20h20_70)))))) (ChainAt.cons partS632k20h20_71 (ChainAt.cons partS632k20h20_72 (ChainAt.cons partS632k20h20_73 (chainS632k20h20_74))))

private theorem chainS632k20h20_57 : ChainAt true policyS632k20h20 20 20 129115 191838 1000000 :=
  ChainAt.cons partS632k20h20_57 (ChainAt.cons partS632k20h20_58 (ChainAt.cons partS632k20h20_59 (ChainAt.cons partS632k20h20_60 (ChainAt.cons partS632k20h20_61 (ChainAt.cons partS632k20h20_62 (ChainAt.cons partS632k20h20_63 (chainS632k20h20_64)))))))

private theorem chainS632k20h20_6 : ChainAt true policyS632k20h20 20 20 155036 0 1000000 :=
  ChainAt.split (mid:=191838) (ChainAt.cons partS632k20h20_7 (ChainAt.cons partS632k20h20_8 (ChainAt.cons partS632k20h20_9 (ChainAt.cons partS632k20h20_10 (chainS632k20h20_11))))) (ChainAt.cons partS632k20h20_51 (ChainAt.cons partS632k20h20_52 (ChainAt.cons partS632k20h20_53 (ChainAt.cons partS632k20h20_54 (ChainAt.cons partS632k20h20_55 (ChainAt.cons partS632k20h20_56 (chainS632k20h20_57)))))))

private theorem coverS632k20h20 : Covers true policyS632k20h20 20 20 :=
  ChainAt.cons partS632k20h20_0 (ChainAt.cons partS632k20h20_1 (ChainAt.cons partS632k20h20_2 (ChainAt.cons partS632k20h20_3 (ChainAt.cons partS632k20h20_4 (ChainAt.cons partS632k20h20_5 (chainS632k20h20_6))))))

theorem rangeS632k20h20 : Section true 632 689 20 20 :=
  section_of (p:=11474) (u:=102656) (P:=51104) coverS632k20h20 tollS632k20h20 gainS632k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
