module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 647 to 660, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP647k19h19 : Mid.Policy := ⟨647, 660, 8, 5, 10246, 99140, false⟩

private theorem gainP647k19h19 : WorstPoint.Gram.checkGain false 19 39890 647 14 = true := by
  decide +kernel

private theorem tollP647k19h19 : WorstPoint.hitToll policyP647k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP647k19h19_0 : entry false policyP647k19h19 19 19 254000 161082 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_1 : entry false policyP647k19h19 19 19 161082 139994 4 1608603 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_2 : entry false policyP647k19h19 19 19 139994 130254 4 1499833 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_3 : entry false policyP647k19h19 19 19 130254 125462 5 1446831 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_4 : entry false policyP647k19h19 19 19 125462 122711 5 1420027 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_5 : entry false policyP647k19h19 19 19 122711 115931 5 1404407 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_6 : entry false policyP647k19h19 19 19 115931 109840 5 1365147 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_7 : entry false policyP647k19h19 19 19 109840 105469 5 1328887 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_8 : entry false policyP647k19h19 19 19 105469 102266 5 1302241 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_9 : entry false policyP647k19h19 19 19 102266 100014 5 1282365 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_10 : entry false policyP647k19h19 19 19 100014 98468 5 1268201 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_11 : entry false policyP647k19h19 19 19 98468 97472 5 1258387 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_12 : entry false policyP647k19h19 19 19 97472 96850 5 1252023 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_13 : entry false policyP647k19h19 19 19 96850 96238 5 1248031 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_14 : entry false policyP647k19h19 19 19 96238 95653 5 1244093 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_15 : entry false policyP647k19h19 19 19 95653 95326 5 1240315 0 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_17 : entry false policyP647k19h19 19 19 95326 89501 5 1238199 0 106714 = true := by
  decide +kernel

private theorem partP647k19h19_18 : entry false policyP647k19h19 19 19 89501 86341 5 1199871 0 106714 = true := by
  decide +kernel

private theorem partP647k19h19_19 : entry false policyP647k19h19 19 19 86341 84293 5 1178555 0 106714 = true := by
  decide +kernel

private theorem partP647k19h19_20 : entry false policyP647k19h19 19 19 84293 83188 5 1164533 0 106714 = true := by
  decide +kernel

private theorem partP647k19h19_21 : entry false policyP647k19h19 19 19 83188 82615 5 1156895 0 106714 = true := by
  decide +kernel

private theorem partP647k19h19_22 : entry false policyP647k19h19 19 19 82615 82142 5 1152915 0 106714 = true := by
  decide +kernel

private theorem partP647k19h19_24 : entry false policyP647k19h19 19 19 82142 78974 5 1149619 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_25 : entry false policyP647k19h19 19 19 78974 77179 5 1127295 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_26 : entry false policyP647k19h19 19 19 77179 75928 5 1114446 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_27 : entry false policyP647k19h19 19 19 75928 74114 5 1105402 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_28 : entry false policyP647k19h19 19 19 74114 71519 5 1092156 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_29 : entry false policyP647k19h19 19 19 71519 67633 5 1072922 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_30 : entry false policyP647k19h19 19 19 67633 61989 5 1043454 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_31 : entry false policyP647k19h19 19 19 61989 53654 5 999104 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_32 : entry false policyP647k19h19 19 19 53654 41201 4 929734 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_33 : entry false policyP647k19h19 19 19 41201 21577 4 815122 0 53357 = true := by
  decide +kernel

private theorem partP647k19h19_34 : entry false policyP647k19h19 19 19 21577 0 3 590766 0 53357 = true := by
  decide +kernel

private theorem chainP647k19h19_27 : ChainAt false policyP647k19h19 19 19 75928 0 53357 :=
  ChainAt.cons partP647k19h19_27 (ChainAt.cons partP647k19h19_28 (ChainAt.cons partP647k19h19_29 (ChainAt.cons partP647k19h19_30 (ChainAt.cons partP647k19h19_31 (ChainAt.cons partP647k19h19_32 (ChainAt.cons partP647k19h19_33 (ChainAt.endAt partP647k19h19_34)))))))

private theorem partP647k19h19_35 : entry false policyP647k19h19 19 19 82142 79485 5 1057969 53357 106714 = true := by
  decide +kernel

private theorem partP647k19h19_36 : entry false policyP647k19h19 19 19 79485 77785 5 1035277 53357 106714 = true := by
  decide +kernel

private theorem partP647k19h19_37 : entry false policyP647k19h19 19 19 77785 76809 5 1020461 53357 106714 = true := by
  decide +kernel

private theorem partP647k19h19_38 : entry false policyP647k19h19 19 19 76809 76170 5 1011845 53357 106714 = true := by
  decide +kernel

private theorem partP647k19h19_39 : entry false policyP647k19h19 19 19 76170 75758 5 1006159 53357 106714 = true := by
  decide +kernel

private theorem partP647k19h19_40 : entry false policyP647k19h19 19 19 75758 75520 5 1002475 53357 106714 = true := by
  decide +kernel

private theorem partP647k19h19_42 : entry false policyP647k19h19 19 19 75520 73320 5 1000338 53357 80035 = true := by
  decide +kernel

private theorem partP647k19h19_43 : entry false policyP647k19h19 19 19 73320 70123 5 980348 53357 80035 = true := by
  decide +kernel

private theorem partP647k19h19_44 : entry false policyP647k19h19 19 19 70123 65358 5 950450 53357 80035 = true := by
  decide +kernel

private theorem partP647k19h19_45 : entry false policyP647k19h19 19 19 65358 58307 5 903804 53357 80035 = true := by
  decide +kernel

private theorem partP647k19h19_46 : entry false policyP647k19h19 19 19 58307 47737 5 829250 53357 80035 = true := by
  decide +kernel

private theorem partP647k19h19_47 : entry false policyP647k19h19 19 19 47737 31397 5 700104 53357 80035 = true := by
  decide +kernel

private theorem partP647k19h19_48 : entry false policyP647k19h19 19 19 31397 1891 5 404676 53357 80035 = true := by
  decide +kernel

private theorem chainP647k19h19_49 : ChainAt false policyP647k19h19 19 19 1891 53357 80035 :=
  ChainAt.close (by decide +kernel : min 80035 (Maple.exteriorCost 1891) < 53357)

private theorem partP647k19h19_50 : entry false policyP647k19h19 19 19 75520 73340 5 933767 80035 106714 = true := by
  decide +kernel

private theorem partP647k19h19_51 : entry false policyP647k19h19 19 19 73340 70646 5 910788 80035 106714 = true := by
  decide +kernel

private theorem partP647k19h19_52 : entry false policyP647k19h19 19 19 70646 66610 5 881378 80035 106714 = true := by
  decide +kernel

private theorem partP647k19h19_53 : entry false policyP647k19h19 19 19 66610 60500 5 834912 80035 106714 = true := by
  decide +kernel

private theorem partP647k19h19_54 : entry false policyP647k19h19 19 19 60500 51204 5 757698 80035 106714 = true := by
  decide +kernel

private theorem partP647k19h19_55 : entry false policyP647k19h19 19 19 51204 36310 5 615606 80035 106714 = true := by
  decide +kernel

private theorem chainP647k19h19_56 : ChainAt false policyP647k19h19 19 19 36310 80035 106714 :=
  ChainAt.close (by decide +kernel : min 106714 (Maple.exteriorCost 36310) < 80035)

private theorem chainP647k19h19_41 : ChainAt false policyP647k19h19 19 19 75520 53357 106714 :=
  ChainAt.split (mid:=80035) (ChainAt.cons partP647k19h19_42 (ChainAt.cons partP647k19h19_43 (ChainAt.cons partP647k19h19_44 (ChainAt.cons partP647k19h19_45 (ChainAt.cons partP647k19h19_46 (ChainAt.cons partP647k19h19_47 (ChainAt.cons partP647k19h19_48 (chainP647k19h19_49)))))))) (ChainAt.cons partP647k19h19_50 (ChainAt.cons partP647k19h19_51 (ChainAt.cons partP647k19h19_52 (ChainAt.cons partP647k19h19_53 (ChainAt.cons partP647k19h19_54 (ChainAt.cons partP647k19h19_55 (chainP647k19h19_56)))))))

private theorem chainP647k19h19_38 : ChainAt false policyP647k19h19 19 19 76809 53357 106714 :=
  ChainAt.cons partP647k19h19_38 (ChainAt.cons partP647k19h19_39 (ChainAt.cons partP647k19h19_40 (chainP647k19h19_41)))

private theorem chainP647k19h19_23 : ChainAt false policyP647k19h19 19 19 82142 0 106714 :=
  ChainAt.split (mid:=53357) (ChainAt.cons partP647k19h19_24 (ChainAt.cons partP647k19h19_25 (ChainAt.cons partP647k19h19_26 (chainP647k19h19_27)))) (ChainAt.cons partP647k19h19_35 (ChainAt.cons partP647k19h19_36 (ChainAt.cons partP647k19h19_37 (chainP647k19h19_38))))

private theorem partP647k19h19_57 : entry false policyP647k19h19 19 19 95326 90201 5 1063421 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_58 : entry false policyP647k19h19 19 19 90201 86262 5 1013533 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_59 : entry false policyP647k19h19 19 19 86262 82887 5 972957 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_60 : entry false policyP647k19h19 19 19 82887 80276 5 936375 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_61 : entry false policyP647k19h19 19 19 80276 77852 5 906743 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_62 : entry false policyP647k19h19 19 19 77852 75897 5 878047 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_63 : entry false policyP647k19h19 19 19 75897 74157 5 853961 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_64 : entry false policyP647k19h19 19 19 74157 72654 5 831733 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_65 : entry false policyP647k19h19 19 19 72654 71395 5 811863 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_66 : entry false policyP647k19h19 19 19 71395 69254 5 794694 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_67 : entry false policyP647k19h19 19 19 69254 65554 5 764264 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_68 : entry false policyP647k19h19 19 19 65554 58934 5 707244 106714 1000000 = true := by
  decide +kernel

private theorem partP647k19h19_69 : entry false policyP647k19h19 19 19 58934 46398 5 583758 106714 1000000 = true := by
  decide +kernel

private theorem chainP647k19h19_70 : ChainAt false policyP647k19h19 19 19 46398 106714 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 46398) < 106714)

private theorem chainP647k19h19_67 : ChainAt false policyP647k19h19 19 19 69254 106714 1000000 :=
  ChainAt.cons partP647k19h19_67 (ChainAt.cons partP647k19h19_68 (ChainAt.cons partP647k19h19_69 (chainP647k19h19_70)))

private theorem chainP647k19h19_16 : ChainAt false policyP647k19h19 19 19 95326 0 1000000 :=
  ChainAt.split (mid:=106714) (ChainAt.cons partP647k19h19_17 (ChainAt.cons partP647k19h19_18 (ChainAt.cons partP647k19h19_19 (ChainAt.cons partP647k19h19_20 (ChainAt.cons partP647k19h19_21 (ChainAt.cons partP647k19h19_22 (chainP647k19h19_23))))))) (ChainAt.cons partP647k19h19_57 (ChainAt.cons partP647k19h19_58 (ChainAt.cons partP647k19h19_59 (ChainAt.cons partP647k19h19_60 (ChainAt.cons partP647k19h19_61 (ChainAt.cons partP647k19h19_62 (ChainAt.cons partP647k19h19_63 (ChainAt.cons partP647k19h19_64 (ChainAt.cons partP647k19h19_65 (ChainAt.cons partP647k19h19_66 (chainP647k19h19_67)))))))))))

private theorem chainP647k19h19_13 : ChainAt false policyP647k19h19 19 19 96850 0 1000000 :=
  ChainAt.cons partP647k19h19_13 (ChainAt.cons partP647k19h19_14 (ChainAt.cons partP647k19h19_15 (chainP647k19h19_16)))

private theorem coverP647k19h19 : Covers false policyP647k19h19 19 19 :=
  ChainAt.cons partP647k19h19_0 (ChainAt.cons partP647k19h19_1 (ChainAt.cons partP647k19h19_2 (ChainAt.cons partP647k19h19_3 (ChainAt.cons partP647k19h19_4 (ChainAt.cons partP647k19h19_5 (ChainAt.cons partP647k19h19_6 (ChainAt.cons partP647k19h19_7 (ChainAt.cons partP647k19h19_8 (ChainAt.cons partP647k19h19_9 (ChainAt.cons partP647k19h19_10 (ChainAt.cons partP647k19h19_11 (ChainAt.cons partP647k19h19_12 (chainP647k19h19_13)))))))))))))

theorem rangeP647k19h19 : Section false 647 660 19 19 :=
  section_of (p:=10246) (u:=99140) (P:=39890) coverP647k19h19 tollP647k19h19 gainP647k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
