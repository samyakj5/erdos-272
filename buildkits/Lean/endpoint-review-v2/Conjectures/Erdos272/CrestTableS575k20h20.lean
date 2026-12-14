module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k20h20 : Mid.Policy := ⟨575, 631, 8, 5, 12430, 103846, false⟩

private theorem gainS575k20h20 : WorstPoint.Gram.checkGain true 20 50245 575 57 = true := by
  decide +kernel

private theorem tollS575k20h20 : WorstPoint.crestToll policyS575k20h20 21 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k20h20_0 : entry true policyS575k20h20 20 20 254000 190501 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_1 : entry true policyS575k20h20 20 20 190501 186693 5 1749369 0 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_2 : entry true policyS575k20h20 20 20 186693 185207 5 1731831 0 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_3 : entry true policyS575k20h20 20 20 185207 184633 5 1724939 0 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_4 : entry true policyS575k20h20 20 20 184633 182015 5 1722269 0 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_5 : entry true policyS575k20h20 20 20 182015 180764 5 1710041 0 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_6 : entry true policyS575k20h20 20 20 180764 180236 5 1704165 0 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_7 : entry true policyS575k20h20 20 20 180236 179981 5 1701681 0 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_9 : entry true policyS575k20h20 20 20 179981 168063 5 1700479 0 235389 = true := by
  decide +kernel

private theorem partS575k20h20_10 : entry true policyS575k20h20 20 20 168063 164515 5 1643331 0 235389 = true := by
  decide +kernel

private theorem partS575k20h20_11 : entry true policyS575k20h20 20 20 164515 163375 5 1625929 0 235389 = true := by
  decide +kernel

private theorem partS575k20h20_12 : entry true policyS575k20h20 20 20 163375 163029 5 1620299 0 235389 = true := by
  decide +kernel

private theorem partS575k20h20_14 : entry true policyS575k20h20 20 20 163029 151772 5 347047965630 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_15 : entry true policyS575k20h20 20 20 151772 140936 5 386201948028 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_16 : entry true policyS575k20h20 20 20 140936 130412 5 424537929704 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_17 : entry true policyS575k20h20 20 20 130412 120320 5 462407910422 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_18 : entry true policyS575k20h20 20 20 120320 106790 5 499343890340 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_19 : entry true policyS575k20h20 20 20 106790 90917 5 549875860534 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_20 : entry true policyS575k20h20 20 20 90917 74239 5 610739820346 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_21 : entry true policyS575k20h20 20 20 74239 54257 5 1093384 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_22 : entry true policyS575k20h20 20 20 54257 29052 5 935236 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_23 : entry true policyS575k20h20 20 20 29052 0 3 685296 0 117694 = true := by
  decide +kernel

private theorem partS575k20h20_24 : entry true policyS575k20h20 20 20 163029 159351 5 1551270 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_25 : entry true policyS575k20h20 20 20 159351 155871 5 1528656 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_26 : entry true policyS575k20h20 20 20 155871 152791 5 1506886 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_27 : entry true policyS575k20h20 20 20 152791 149672 5 1487302 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_28 : entry true policyS575k20h20 20 20 149672 144374 5 1467152 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_29 : entry true policyS575k20h20 20 20 144374 138346 5 1432146 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_30 : entry true policyS575k20h20 20 20 138346 131908 5 12301403324 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_31 : entry true policyS575k20h20 20 20 131908 125364 5 34411379828 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_32 : entry true policyS575k20h20 20 20 125364 118790 5 57103354150 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_33 : entry true policyS575k20h20 20 20 118790 111362 5 1246120 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_34 : entry true policyS575k20h20 20 20 111362 101870 5 1185286 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_35 : entry true policyS575k20h20 20 20 101870 89827 5 1101324 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_36 : entry true policyS575k20h20 20 20 89827 73124 5 981252 117694 235389 = true := by
  decide +kernel

private theorem partS575k20h20_37 : entry true policyS575k20h20 20 20 73124 48473 5 771664 117694 235389 = true := by
  decide +kernel

private theorem chainS575k20h20_38 : ChainAt true policyS575k20h20 20 20 48473 117694 235389 :=
  ChainAt.close (by decide +kernel : min 235389 (Maple.exteriorCost 48473) < 117694)

private theorem chainS575k20h20_37 : ChainAt true policyS575k20h20 20 20 73124 117694 235389 :=
  ChainAt.cons partS575k20h20_37 (chainS575k20h20_38)

private theorem chainS575k20h20_13 : ChainAt true policyS575k20h20 20 20 163029 0 235389 :=
  ChainAt.split (mid:=117694) (ChainAt.cons partS575k20h20_14 (ChainAt.cons partS575k20h20_15 (ChainAt.cons partS575k20h20_16 (ChainAt.cons partS575k20h20_17 (ChainAt.cons partS575k20h20_18 (ChainAt.cons partS575k20h20_19 (ChainAt.cons partS575k20h20_20 (ChainAt.cons partS575k20h20_21 (ChainAt.cons partS575k20h20_22 (ChainAt.endAt partS575k20h20_23)))))))))) (ChainAt.cons partS575k20h20_24 (ChainAt.cons partS575k20h20_25 (ChainAt.cons partS575k20h20_26 (ChainAt.cons partS575k20h20_27 (ChainAt.cons partS575k20h20_28 (ChainAt.cons partS575k20h20_29 (ChainAt.cons partS575k20h20_30 (ChainAt.cons partS575k20h20_31 (ChainAt.cons partS575k20h20_32 (ChainAt.cons partS575k20h20_33 (ChainAt.cons partS575k20h20_34 (ChainAt.cons partS575k20h20_35 (ChainAt.cons partS575k20h20_36 (chainS575k20h20_37))))))))))))))

private theorem partS575k20h20_39 : entry true policyS575k20h20 20 20 179981 177749 5 1578019 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_40 : entry true policyS575k20h20 20 20 177749 176509 5 1561719 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_41 : entry true policyS575k20h20 20 20 176509 174824 5 1552559 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_42 : entry true policyS575k20h20 20 20 174824 172587 5 1539985 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_43 : entry true policyS575k20h20 20 20 172587 170492 5 1523057 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_44 : entry true policyS575k20h20 20 20 170492 168756 5 1506953 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_45 : entry true policyS575k20h20 20 20 168756 167501 5 1493415 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_46 : entry true policyS575k20h20 20 20 167501 166531 5 1483515 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_47 : entry true policyS575k20h20 20 20 166531 165638 5 1475797 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_48 : entry true policyS575k20h20 20 20 165638 165043 5 1468637 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_49 : entry true policyS575k20h20 20 20 165043 164418 5 1463839 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_50 : entry true policyS575k20h20 20 20 164418 164034 5 1458773 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_51 : entry true policyS575k20h20 20 20 164034 163760 5 1455649 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_52 : entry true policyS575k20h20 20 20 163760 163528 5 1453413 235389 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_54 : entry true policyS575k20h20 20 20 163528 158498 5 1451514 235389 323634 = true := by
  decide +kernel

private theorem partS575k20h20_55 : entry true policyS575k20h20 20 20 158498 153487 5 1409430 235389 323634 = true := by
  decide +kernel

private theorem partS575k20h20_56 : entry true policyS575k20h20 20 20 153487 148330 5 1365530 235389 323634 = true := by
  decide +kernel

private theorem partS575k20h20_57 : entry true policyS575k20h20 20 20 148330 143123 5 1317972 235389 323634 = true := by
  decide +kernel

private theorem partS575k20h20_58 : entry true policyS575k20h20 20 20 143123 137569 5 1267062 235389 323634 = true := by
  decide +kernel

private theorem partS575k20h20_59 : entry true policyS575k20h20 20 20 137569 131578 5 1208880 235389 323634 = true := by
  decide +kernel

private theorem partS575k20h20_60 : entry true policyS575k20h20 20 20 131578 123496 5 1140448 235389 323634 = true := by
  decide +kernel

private theorem partS575k20h20_61 : entry true policyS575k20h20 20 20 123496 110968 5 1035052 235389 323634 = true := by
  decide +kernel

private theorem partS575k20h20_62 : entry true policyS575k20h20 20 20 110968 88911 5 811940 235389 323634 = true := by
  decide +kernel

private theorem chainS575k20h20_63 : ChainAt true policyS575k20h20 20 20 88911 235389 323634 :=
  ChainAt.close (by decide +kernel : min 323634 (Maple.exteriorCost 88911) < 235389)

private theorem chainS575k20h20_57 : ChainAt true policyS575k20h20 20 20 148330 235389 323634 :=
  ChainAt.cons partS575k20h20_57 (ChainAt.cons partS575k20h20_58 (ChainAt.cons partS575k20h20_59 (ChainAt.cons partS575k20h20_60 (ChainAt.cons partS575k20h20_61 (ChainAt.cons partS575k20h20_62 (chainS575k20h20_63))))))

private theorem partS575k20h20_64 : entry true policyS575k20h20 20 20 163528 158649 5 1318861 323634 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_65 : entry true policyS575k20h20 20 20 158649 152347 5 1257630 323634 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_66 : entry true policyS575k20h20 20 20 152347 142578 5 1167922 323634 1000000 = true := by
  decide +kernel

private theorem partS575k20h20_67 : entry true policyS575k20h20 20 20 142578 125533 5 984144 323634 1000000 = true := by
  decide +kernel

private theorem chainS575k20h20_68 : ChainAt true policyS575k20h20 20 20 125533 323634 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 125533) < 323634)

private theorem chainS575k20h20_67 : ChainAt true policyS575k20h20 20 20 142578 323634 1000000 :=
  ChainAt.cons partS575k20h20_67 (chainS575k20h20_68)

private theorem chainS575k20h20_53 : ChainAt true policyS575k20h20 20 20 163528 235389 1000000 :=
  ChainAt.split (mid:=323634) (ChainAt.cons partS575k20h20_54 (ChainAt.cons partS575k20h20_55 (ChainAt.cons partS575k20h20_56 (chainS575k20h20_57)))) (ChainAt.cons partS575k20h20_64 (ChainAt.cons partS575k20h20_65 (ChainAt.cons partS575k20h20_66 (chainS575k20h20_67))))

private theorem chainS575k20h20_43 : ChainAt true policyS575k20h20 20 20 172587 235389 1000000 :=
  ChainAt.cons partS575k20h20_43 (ChainAt.cons partS575k20h20_44 (ChainAt.cons partS575k20h20_45 (ChainAt.cons partS575k20h20_46 (ChainAt.cons partS575k20h20_47 (ChainAt.cons partS575k20h20_48 (ChainAt.cons partS575k20h20_49 (ChainAt.cons partS575k20h20_50 (ChainAt.cons partS575k20h20_51 (ChainAt.cons partS575k20h20_52 (chainS575k20h20_53))))))))))

private theorem chainS575k20h20_8 : ChainAt true policyS575k20h20 20 20 179981 0 1000000 :=
  ChainAt.split (mid:=235389) (ChainAt.cons partS575k20h20_9 (ChainAt.cons partS575k20h20_10 (ChainAt.cons partS575k20h20_11 (ChainAt.cons partS575k20h20_12 (chainS575k20h20_13))))) (ChainAt.cons partS575k20h20_39 (ChainAt.cons partS575k20h20_40 (ChainAt.cons partS575k20h20_41 (ChainAt.cons partS575k20h20_42 (chainS575k20h20_43)))))

private theorem coverS575k20h20 : Covers true policyS575k20h20 20 20 :=
  ChainAt.cons partS575k20h20_0 (ChainAt.cons partS575k20h20_1 (ChainAt.cons partS575k20h20_2 (ChainAt.cons partS575k20h20_3 (ChainAt.cons partS575k20h20_4 (ChainAt.cons partS575k20h20_5 (ChainAt.cons partS575k20h20_6 (ChainAt.cons partS575k20h20_7 (chainS575k20h20_8))))))))

theorem rangeS575k20h20 : Section true 575 631 20 20 :=
  section_of (p:=12430) (u:=103846) (P:=50245) coverS575k20h20 tollS575k20h20 gainS575k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
