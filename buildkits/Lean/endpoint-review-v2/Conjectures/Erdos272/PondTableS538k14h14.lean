module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS538k14h14 : Mid.Policy := ⟨538, 574, 37, 14, 10577, 98234, false⟩

private theorem gainS538k14h14 : WorstPoint.Gram.checkGain true 14 33291 538 37 = true := by
  decide +kernel

private theorem tollS538k14h14 : WorstPoint.crestToll policyS538k14h14 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS538k14h14_0 : entry true policyS538k14h14 14 14 254000 243344 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_1 : entry true policyS538k14h14 14 14 243344 234817 2 1978199 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_2 : entry true policyS538k14h14 14 14 234817 227275 3 1943319 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_3 : entry true policyS538k14h14 14 14 227275 220779 3 1911937 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_4 : entry true policyS538k14h14 14 14 220779 214430 3 1884487 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_5 : entry true policyS538k14h14 14 14 214430 209399 3 1857265 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_6 : entry true policyS538k14h14 14 14 209399 205260 3 1835407 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_7 : entry true policyS538k14h14 14 14 205260 202204 3 1817227 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_8 : entry true policyS538k14h14 14 14 202204 200265 3 1803685 0 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_10 : entry true policyS538k14h14 14 14 200265 183199 3 1795041 0 276987 = true := by
  decide +kernel

private theorem partS538k14h14_11 : entry true policyS538k14h14 14 14 183199 169711 3 1717073 0 276987 = true := by
  decide +kernel

private theorem partS538k14h14_12 : entry true policyS538k14h14 14 14 169711 160844 3 1652841 0 276987 = true := by
  decide +kernel

private theorem partS538k14h14_13 : entry true policyS538k14h14 14 14 160844 154918 3 1609217 0 276987 = true := by
  decide +kernel

private theorem partS538k14h14_14 : entry true policyS538k14h14 14 14 154918 151345 3 1579387 0 276987 = true := by
  decide +kernel

private theorem partS538k14h14_15 : entry true policyS538k14h14 14 14 151345 148772 3 1561125 0 276987 = true := by
  decide +kernel

private theorem partS538k14h14_16 : entry true policyS538k14h14 14 14 148772 146824 3 1547841 0 276987 = true := by
  decide +kernel

private theorem partS538k14h14_18 : entry true policyS538k14h14 14 14 146824 133123 3 1537707 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_19 : entry true policyS538k14h14 14 14 133123 122497 3 1464443 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_20 : entry true policyS538k14h14 14 14 122497 108438 4 1404985 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_21 : entry true policyS538k14h14 14 14 108438 92421 4 1322199 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_22 : entry true policyS538k14h14 14 14 92421 79934 4 1221035 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_23 : entry true policyS538k14h14 14 14 79934 71392 4 1135907 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_24 : entry true policyS538k14h14 14 14 71392 65908 4 1073773 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_25 : entry true policyS538k14h14 14 14 65908 62691 4 1031905 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_26 : entry true policyS538k14h14 14 14 62691 60527 4 1006529 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_27 : entry true policyS538k14h14 14 14 60527 58622 4 989091 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_28 : entry true policyS538k14h14 14 14 58622 57160 4 973481 0 138493 = true := by
  decide +kernel

private theorem partS538k14h14_30 : entry true policyS538k14h14 14 14 57160 47365 5 961329 0 60865 = true := by
  decide +kernel

private theorem partS538k14h14_31 : entry true policyS538k14h14 14 14 47365 39585 5 875543 0 60865 = true := by
  decide +kernel

private theorem partS538k14h14_32 : entry true policyS538k14h14 14 14 39585 33934 5 800841 0 60865 = true := by
  decide +kernel

private theorem partS538k14h14_33 : entry true policyS538k14h14 14 14 33934 30161 5 741849 0 60865 = true := by
  decide +kernel

private theorem partS538k14h14_34 : entry true policyS538k14h14 14 14 30161 24789 4 699678 0 60865 = true := by
  decide +kernel

private theorem partS538k14h14_35 : entry true policyS538k14h14 14 14 24789 12241 4 634782 0 60865 = true := by
  decide +kernel

private theorem partS538k14h14_36 : entry true policyS538k14h14 14 14 12241 0 2 447558 0 60865 = true := by
  decide +kernel

private theorem partS538k14h14_37 : entry true policyS538k14h14 14 14 57160 44787 5 791907 60865 138493 = true := by
  decide +kernel

private theorem partS538k14h14_38 : entry true policyS538k14h14 14 14 44787 30992 5 621191 60865 138493 = true := by
  decide +kernel

private theorem partS538k14h14_39 : entry true policyS538k14h14 14 14 30992 9728 4 711918992824 60865 138493 = true := by
  decide +kernel

private theorem chainS538k14h14_40 : ChainAt true policyS538k14h14 14 14 9728 60865 138493 :=
  ChainAt.close (by decide +kernel : min 138493 (Maple.exteriorCost 9728) < 60865)

private theorem chainS538k14h14_29 : ChainAt true policyS538k14h14 14 14 57160 0 138493 :=
  ChainAt.split (mid:=60865) (ChainAt.cons partS538k14h14_30 (ChainAt.cons partS538k14h14_31 (ChainAt.cons partS538k14h14_32 (ChainAt.cons partS538k14h14_33 (ChainAt.cons partS538k14h14_34 (ChainAt.cons partS538k14h14_35 (ChainAt.endAt partS538k14h14_36))))))) (ChainAt.cons partS538k14h14_37 (ChainAt.cons partS538k14h14_38 (ChainAt.cons partS538k14h14_39 (chainS538k14h14_40))))

private theorem chainS538k14h14_27 : ChainAt true policyS538k14h14 14 14 60527 0 138493 :=
  ChainAt.cons partS538k14h14_27 (ChainAt.cons partS538k14h14_28 (chainS538k14h14_29))

private theorem partS538k14h14_41 : entry true policyS538k14h14 14 14 146824 120751 3 1430013 138493 276987 = true := by
  decide +kernel

private theorem partS538k14h14_42 : entry true policyS538k14h14 14 14 120751 97400 4 1231089 138493 276987 = true := by
  decide +kernel

private theorem partS538k14h14_43 : entry true policyS538k14h14 14 14 97400 72877 4 1008057 138493 276987 = true := by
  decide +kernel

private theorem partS538k14h14_44 : entry true policyS538k14h14 14 14 72877 46087 5 649151 138493 276987 = true := by
  decide +kernel

private theorem chainS538k14h14_45 : ChainAt true policyS538k14h14 14 14 46087 138493 276987 :=
  ChainAt.close (by decide +kernel : min 276987 (Maple.exteriorCost 46087) < 138493)

private theorem chainS538k14h14_17 : ChainAt true policyS538k14h14 14 14 146824 0 276987 :=
  ChainAt.split (mid:=138493) (ChainAt.cons partS538k14h14_18 (ChainAt.cons partS538k14h14_19 (ChainAt.cons partS538k14h14_20 (ChainAt.cons partS538k14h14_21 (ChainAt.cons partS538k14h14_22 (ChainAt.cons partS538k14h14_23 (ChainAt.cons partS538k14h14_24 (ChainAt.cons partS538k14h14_25 (ChainAt.cons partS538k14h14_26 (chainS538k14h14_27)))))))))) (ChainAt.cons partS538k14h14_41 (ChainAt.cons partS538k14h14_42 (ChainAt.cons partS538k14h14_43 (ChainAt.cons partS538k14h14_44 (chainS538k14h14_45)))))

private theorem chainS538k14h14_13 : ChainAt true policyS538k14h14 14 14 160844 0 276987 :=
  ChainAt.cons partS538k14h14_13 (ChainAt.cons partS538k14h14_14 (ChainAt.cons partS538k14h14_15 (ChainAt.cons partS538k14h14_16 (chainS538k14h14_17))))

private theorem partS538k14h14_46 : entry true policyS538k14h14 14 14 200265 173413 3 1697059 276987 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_47 : entry true policyS538k14h14 14 14 173413 138195 3 1489351 276987 1000000 = true := by
  decide +kernel

private theorem partS538k14h14_48 : entry true policyS538k14h14 14 14 138195 97476 4 1108623 276987 1000000 = true := by
  decide +kernel

private theorem chainS538k14h14_49 : ChainAt true policyS538k14h14 14 14 97476 276987 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 97476) < 276987)

private theorem chainS538k14h14_9 : ChainAt true policyS538k14h14 14 14 200265 0 1000000 :=
  ChainAt.split (mid:=276987) (ChainAt.cons partS538k14h14_10 (ChainAt.cons partS538k14h14_11 (ChainAt.cons partS538k14h14_12 (chainS538k14h14_13)))) (ChainAt.cons partS538k14h14_46 (ChainAt.cons partS538k14h14_47 (ChainAt.cons partS538k14h14_48 (chainS538k14h14_49))))

private theorem coverS538k14h14 : Covers true policyS538k14h14 14 14 :=
  ChainAt.cons partS538k14h14_0 (ChainAt.cons partS538k14h14_1 (ChainAt.cons partS538k14h14_2 (ChainAt.cons partS538k14h14_3 (ChainAt.cons partS538k14h14_4 (ChainAt.cons partS538k14h14_5 (ChainAt.cons partS538k14h14_6 (ChainAt.cons partS538k14h14_7 (ChainAt.cons partS538k14h14_8 (chainS538k14h14_9)))))))))

theorem rangeS538k14h14 : Section true 538 574 14 14 :=
  section_of (N:=538) (M:=574) (k:=14) (H:=14) (p:=10577) (u:=98234) (P:=33291) coverS538k14h14 tollS538k14h14 gainS538k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
