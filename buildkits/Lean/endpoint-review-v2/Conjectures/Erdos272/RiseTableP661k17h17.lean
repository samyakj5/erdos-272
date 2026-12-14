module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 661 to 689, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP661k17h17 : Mid.Policy := ⟨661, 689, 8, 5, 9436, 97126, false⟩

private theorem gainP661k17h17 : WorstPoint.Gram.checkGain false 17 35864 661 29 = true := by
  decide +kernel

private theorem tollP661k17h17 : WorstPoint.hitToll policyP661k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP661k17h17_0 : entry false policyP661k17h17 17 17 254000 151014 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_1 : entry false policyP661k17h17 17 17 151014 123663 4 1557623 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_2 : entry false policyP661k17h17 17 17 123663 103704 4 1409833 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_3 : entry false policyP661k17h17 17 17 103704 88281 4 1291327 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_4 : entry false policyP661k17h17 17 17 88281 77959 4 1191687 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_5 : entry false policyP661k17h17 17 17 77959 70938 4 1120047 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_6 : entry false policyP661k17h17 17 17 70938 66187 4 1068569 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_7 : entry false policyP661k17h17 17 17 66187 63022 4 1032275 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_8 : entry false policyP661k17h17 17 17 63022 60914 4 1007369 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_9 : entry false policyP661k17h17 17 17 60914 59566 4 990433 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_10 : entry false policyP661k17h17 17 17 59566 58577 4 979447 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_11 : entry false policyP661k17h17 17 17 58577 57962 4 971309 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_12 : entry false policyP661k17h17 17 17 57962 57527 4 966213 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_13 : entry false policyP661k17h17 17 17 57527 57249 4 962593 0 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_15 : entry false policyP661k17h17 17 17 57249 53688 4 960273 0 60966 = true := by
  decide +kernel

private theorem partP661k17h17_16 : entry false policyP661k17h17 17 17 53688 51706 4 930029 0 60966 = true := by
  decide +kernel

private theorem partP661k17h17_17 : entry false policyP661k17h17 17 17 51706 50599 4 912761 0 60966 = true := by
  decide +kernel

private theorem partP661k17h17_18 : entry false policyP661k17h17 17 17 50599 50059 4 902971 0 60966 = true := by
  decide +kernel

private theorem partP661k17h17_19 : entry false policyP661k17h17 17 17 50059 49733 4 898157 0 60966 = true := by
  decide +kernel

private theorem partP661k17h17_21 : entry false policyP661k17h17 17 17 49733 47744 4 895237 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_22 : entry false policyP661k17h17 17 17 47744 46137 5 877219 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_23 : entry false policyP661k17h17 17 17 46137 44990 5 862383 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_24 : entry false policyP661k17h17 17 17 44990 44016 5 851635 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_25 : entry false policyP661k17h17 17 17 44016 43222 5 842401 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_26 : entry false policyP661k17h17 17 17 43222 42621 5 834799 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_27 : entry false policyP661k17h17 17 17 42621 41474 4 828996 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_28 : entry false policyP661k17h17 17 17 41474 39151 4 817808 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_29 : entry false policyP661k17h17 17 17 39151 34516 4 794666 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_30 : entry false policyP661k17h17 17 17 34516 24987 4 746340 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_31 : entry false policyP661k17h17 17 17 24987 4782 4 635492 0 30483 = true := by
  decide +kernel

private theorem partP661k17h17_32 : entry false policyP661k17h17 17 17 4782 0 2 279810 0 30483 = true := by
  decide +kernel

private theorem chainP661k17h17_27 : ChainAt false policyP661k17h17 17 17 42621 0 30483 :=
  ChainAt.cons partP661k17h17_27 (ChainAt.cons partP661k17h17_28 (ChainAt.cons partP661k17h17_29 (ChainAt.cons partP661k17h17_30 (ChainAt.cons partP661k17h17_31 (ChainAt.endAt partP661k17h17_32)))))

private theorem partP661k17h17_33 : entry false policyP661k17h17 17 17 49733 47019 5 809541 30483 60966 = true := by
  decide +kernel

private theorem partP661k17h17_34 : entry false policyP661k17h17 17 17 47019 44707 5 779819 30483 60966 = true := by
  decide +kernel

private theorem partP661k17h17_35 : entry false policyP661k17h17 17 17 44707 42742 5 753491 30483 60966 = true := by
  decide +kernel

private theorem partP661k17h17_36 : entry false policyP661k17h17 17 17 42742 40337 4 730294 30483 60966 = true := by
  decide +kernel

private theorem partP661k17h17_37 : entry false policyP661k17h17 17 17 40337 35409 4 700756 30483 60966 = true := by
  decide +kernel

private theorem partP661k17h17_38 : entry false policyP661k17h17 17 17 35409 25258 4 635478 30483 60966 = true := by
  decide +kernel

private theorem partP661k17h17_39 : entry false policyP661k17h17 17 17 25258 2750 4 469112 30483 60966 = true := by
  decide +kernel

private theorem chainP661k17h17_40 : ChainAt false policyP661k17h17 17 17 2750 30483 60966 :=
  ChainAt.close (by decide +kernel : min 60966 (Maple.exteriorCost 2750) < 30483)

private theorem chainP661k17h17_39 : ChainAt false policyP661k17h17 17 17 25258 30483 60966 :=
  ChainAt.cons partP661k17h17_39 (chainP661k17h17_40)

private theorem chainP661k17h17_20 : ChainAt false policyP661k17h17 17 17 49733 0 60966 :=
  ChainAt.split (mid:=30483) (ChainAt.cons partP661k17h17_21 (ChainAt.cons partP661k17h17_22 (ChainAt.cons partP661k17h17_23 (ChainAt.cons partP661k17h17_24 (ChainAt.cons partP661k17h17_25 (ChainAt.cons partP661k17h17_26 (chainP661k17h17_27))))))) (ChainAt.cons partP661k17h17_33 (ChainAt.cons partP661k17h17_34 (ChainAt.cons partP661k17h17_35 (ChainAt.cons partP661k17h17_36 (ChainAt.cons partP661k17h17_37 (ChainAt.cons partP661k17h17_38 (chainP661k17h17_39)))))))

private theorem partP661k17h17_41 : entry false policyP661k17h17 17 17 57249 53271 4 790809 60966 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_42 : entry false policyP661k17h17 17 17 53271 49204 5 741149 60966 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_43 : entry false policyP661k17h17 17 17 49204 44825 5 685851 60966 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_44 : entry false policyP661k17h17 17 17 44825 39885 5 619441 60966 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_45 : entry false policyP661k17h17 17 17 39885 31053 4 531704 60966 1000000 = true := by
  decide +kernel

private theorem partP661k17h17_46 : entry false policyP661k17h17 17 17 31053 9642 4 280012 60966 1000000 = true := by
  decide +kernel

private theorem chainP661k17h17_47 : ChainAt false policyP661k17h17 17 17 9642 60966 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 9642) < 60966)

private theorem chainP661k17h17_14 : ChainAt false policyP661k17h17 17 17 57249 0 1000000 :=
  ChainAt.split (mid:=60966) (ChainAt.cons partP661k17h17_15 (ChainAt.cons partP661k17h17_16 (ChainAt.cons partP661k17h17_17 (ChainAt.cons partP661k17h17_18 (ChainAt.cons partP661k17h17_19 (chainP661k17h17_20)))))) (ChainAt.cons partP661k17h17_41 (ChainAt.cons partP661k17h17_42 (ChainAt.cons partP661k17h17_43 (ChainAt.cons partP661k17h17_44 (ChainAt.cons partP661k17h17_45 (ChainAt.cons partP661k17h17_46 (chainP661k17h17_47)))))))

private theorem chainP661k17h17_13 : ChainAt false policyP661k17h17 17 17 57527 0 1000000 :=
  ChainAt.cons partP661k17h17_13 (chainP661k17h17_14)

private theorem coverP661k17h17 : Covers false policyP661k17h17 17 17 :=
  ChainAt.cons partP661k17h17_0 (ChainAt.cons partP661k17h17_1 (ChainAt.cons partP661k17h17_2 (ChainAt.cons partP661k17h17_3 (ChainAt.cons partP661k17h17_4 (ChainAt.cons partP661k17h17_5 (ChainAt.cons partP661k17h17_6 (ChainAt.cons partP661k17h17_7 (ChainAt.cons partP661k17h17_8 (ChainAt.cons partP661k17h17_9 (ChainAt.cons partP661k17h17_10 (ChainAt.cons partP661k17h17_11 (ChainAt.cons partP661k17h17_12 (chainP661k17h17_13)))))))))))))

theorem rangeP661k17h17 : Section false 661 689 17 17 :=
  section_of (p:=9436) (u:=97126) (P:=35864) coverP661k17h17 tollP661k17h17 gainP661k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
