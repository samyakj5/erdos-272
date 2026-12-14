module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 538 to 574, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP538k18h18 : Mid.Policy := ⟨538, 574, 37, 18, 11617, 99266, false⟩

private theorem gainP538k18h18 : WorstPoint.Gram.checkGain false 18 35661 538 37 = true := by
  decide +kernel

private theorem tollP538k18h18 : WorstPoint.crestToll policyP538k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP538k18h18_1 : entry false policyP538k18h18 18 18 254000 231457 4 1999 0 500000 = true := by
  decide +kernel

private theorem partP538k18h18_2 : entry false policyP538k18h18 18 18 231457 221573 4 1929401 0 500000 = true := by
  decide +kernel

private theorem partP538k18h18_3 : entry false policyP538k18h18 18 18 221573 217015 4 1887863 0 500000 = true := by
  decide +kernel

private theorem partP538k18h18_4 : entry false policyP538k18h18 18 18 217015 215405 4 1868397 0 500000 = true := by
  decide +kernel

private theorem partP538k18h18_6 : entry false policyP538k18h18 18 18 215405 200939 4 1861471 0 250000 = true := by
  decide +kernel

private theorem partP538k18h18_7 : entry false policyP538k18h18 18 18 200939 192648 4 1798051 0 250000 = true := by
  decide +kernel

private theorem partP538k18h18_8 : entry false policyP538k18h18 18 18 192648 188311 4 1760669 0 250000 = true := by
  decide +kernel

private theorem partP538k18h18_9 : entry false policyP538k18h18 18 18 188311 186524 4 1740795 0 250000 = true := by
  decide +kernel

private theorem partP538k18h18_11 : entry false policyP538k18h18 18 18 186524 174259 4 1732539 0 125000 = true := by
  decide +kernel

private theorem partP538k18h18_12 : entry false policyP538k18h18 18 18 174259 163808 4 1674775 0 125000 = true := by
  decide +kernel

private theorem partP538k18h18_13 : entry false policyP538k18h18 18 18 163808 156171 4 1623931 0 125000 = true := by
  decide +kernel

private theorem partP538k18h18_14 : entry false policyP538k18h18 18 18 156171 150880 4 1585741 0 125000 = true := by
  decide +kernel

private theorem partP538k18h18_15 : entry false policyP538k18h18 18 18 150880 147090 4 1558733 0 125000 = true := by
  decide +kernel

private theorem partP538k18h18_16 : entry false policyP538k18h18 18 18 147090 143937 5 1539095 0 125000 = true := by
  decide +kernel

private theorem partP538k18h18_17 : entry false policyP538k18h18 18 18 143937 141456 5 1522563 0 125000 = true := by
  decide +kernel

private theorem partP538k18h18_18 : entry false policyP538k18h18 18 18 141456 139680 5 1509427 0 125000 = true := by
  decide +kernel

private theorem partP538k18h18_20 : entry false policyP538k18h18 18 18 139680 128836 5 1499953 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_21 : entry false policyP538k18h18 18 18 128836 120557 5 1440751 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_22 : entry false policyP538k18h18 18 18 120557 111597 5 1393855 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_23 : entry false policyP538k18h18 18 18 111597 103564 5 1341247 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_24 : entry false policyP538k18h18 18 18 103564 97437 5 1292257 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_25 : entry false policyP538k18h18 18 18 97437 92822 5 1253599 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_26 : entry false policyP538k18h18 18 18 92822 87678 5 619161842830 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_27 : entry false policyP538k18h18 18 18 87678 80931 5 639359828778 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_28 : entry false policyP538k18h18 18 18 80931 72031 5 666161809096 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_29 : entry false policyP538k18h18 18 18 72031 61002 5 702073780616 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_30 : entry false policyP538k18h18 18 18 61002 47457 5 747511740454 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_31 : entry false policyP538k18h18 18 18 47457 28462 5 876386 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_32 : entry false policyP538k18h18 18 18 28462 342 5 679828 0 62500 = true := by
  decide +kernel

private theorem partP538k18h18_33 : entry false policyP538k18h18 18 18 342 0 2 78974 0 62500 = true := by
  decide +kernel

private theorem chainP538k18h18_27 : ChainAt false policyP538k18h18 18 18 87678 0 62500 :=
  ChainAt.cons partP538k18h18_27 (ChainAt.cons partP538k18h18_28 (ChainAt.cons partP538k18h18_29 (ChainAt.cons partP538k18h18_30 (ChainAt.cons partP538k18h18_31 (ChainAt.cons partP538k18h18_32 (ChainAt.endAt partP538k18h18_33))))))

private theorem partP538k18h18_34 : entry false policyP538k18h18 18 18 139680 125018 5 1453069 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_35 : entry false policyP538k18h18 18 18 125018 111102 5 1361227 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_36 : entry false policyP538k18h18 18 18 111102 100582 5 1267217 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_37 : entry false policyP538k18h18 18 18 100582 92660 5 1190633 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_38 : entry false policyP538k18h18 18 18 92660 86997 5 1129095 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_39 : entry false policyP538k18h18 18 18 86997 83389 5 409983492652 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_40 : entry false policyP538k18h18 18 18 83389 78868 5 423839475712 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_41 : entry false policyP538k18h18 18 18 78868 73439 5 441333453100 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_42 : entry false policyP538k18h18 18 18 73439 66568 5 961054 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_43 : entry false policyP538k18h18 18 18 66568 56938 5 892046 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_44 : entry false policyP538k18h18 18 18 56938 43042 5 783172 62500 125000 = true := by
  decide +kernel

private theorem partP538k18h18_45 : entry false policyP538k18h18 18 18 43042 18767 5 581994 62500 125000 = true := by
  decide +kernel

private theorem chainP538k18h18_46 : ChainAt false policyP538k18h18 18 18 18767 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 18767) < 62500)

private theorem chainP538k18h18_41 : ChainAt false policyP538k18h18 18 18 78868 62500 125000 :=
  ChainAt.cons partP538k18h18_41 (ChainAt.cons partP538k18h18_42 (ChainAt.cons partP538k18h18_43 (ChainAt.cons partP538k18h18_44 (ChainAt.cons partP538k18h18_45 (chainP538k18h18_46)))))

private theorem chainP538k18h18_19 : ChainAt false policyP538k18h18 18 18 139680 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP538k18h18_20 (ChainAt.cons partP538k18h18_21 (ChainAt.cons partP538k18h18_22 (ChainAt.cons partP538k18h18_23 (ChainAt.cons partP538k18h18_24 (ChainAt.cons partP538k18h18_25 (ChainAt.cons partP538k18h18_26 (chainP538k18h18_27)))))))) (ChainAt.cons partP538k18h18_34 (ChainAt.cons partP538k18h18_35 (ChainAt.cons partP538k18h18_36 (ChainAt.cons partP538k18h18_37 (ChainAt.cons partP538k18h18_38 (ChainAt.cons partP538k18h18_39 (ChainAt.cons partP538k18h18_40 (chainP538k18h18_41))))))))

private theorem chainP538k18h18_13 : ChainAt false policyP538k18h18 18 18 163808 0 125000 :=
  ChainAt.cons partP538k18h18_13 (ChainAt.cons partP538k18h18_14 (ChainAt.cons partP538k18h18_15 (ChainAt.cons partP538k18h18_16 (ChainAt.cons partP538k18h18_17 (ChainAt.cons partP538k18h18_18 (chainP538k18h18_19))))))

private theorem partP538k18h18_47 : entry false policyP538k18h18 18 18 186524 168680 4 1685695 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_48 : entry false policyP538k18h18 18 18 168680 154554 4 1582171 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_49 : entry false policyP538k18h18 18 18 154554 144172 4 1494101 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_50 : entry false policyP538k18h18 18 18 144172 130798 5 1425153 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_51 : entry false policyP538k18h18 18 18 130798 119752 5 1329835 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_52 : entry false policyP538k18h18 18 18 119752 110890 5 1244209 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_53 : entry false policyP538k18h18 18 18 110890 103974 5 1169737 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_54 : entry false policyP538k18h18 18 18 103974 97392 5 1107107 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_55 : entry false policyP538k18h18 18 18 97392 91503 5 1042893 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_56 : entry false policyP538k18h18 18 18 91503 86261 5 980639 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_57 : entry false policyP538k18h18 18 18 86261 81260 5 920341 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_58 : entry false policyP538k18h18 18 18 81260 76571 5 857214 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_59 : entry false policyP538k18h18 18 18 76571 68579 5 791318 125000 250000 = true := by
  decide +kernel

private theorem partP538k18h18_60 : entry false policyP538k18h18 18 18 68579 54652 5 253616908322 125000 250000 = true := by
  decide +kernel

private theorem chainP538k18h18_61 : ChainAt false policyP538k18h18 18 18 54652 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 54652) < 125000)

private theorem chainP538k18h18_49 : ChainAt false policyP538k18h18 18 18 154554 125000 250000 :=
  ChainAt.cons partP538k18h18_49 (ChainAt.cons partP538k18h18_50 (ChainAt.cons partP538k18h18_51 (ChainAt.cons partP538k18h18_52 (ChainAt.cons partP538k18h18_53 (ChainAt.cons partP538k18h18_54 (ChainAt.cons partP538k18h18_55 (ChainAt.cons partP538k18h18_56 (ChainAt.cons partP538k18h18_57 (ChainAt.cons partP538k18h18_58 (ChainAt.cons partP538k18h18_59 (ChainAt.cons partP538k18h18_60 (chainP538k18h18_61))))))))))))

private theorem chainP538k18h18_10 : ChainAt false policyP538k18h18 18 18 186524 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP538k18h18_11 (ChainAt.cons partP538k18h18_12 (chainP538k18h18_13))) (ChainAt.cons partP538k18h18_47 (ChainAt.cons partP538k18h18_48 (chainP538k18h18_49)))

private theorem partP538k18h18_62 : entry false policyP538k18h18 18 18 215405 189233 4 1807491 250000 500000 = true := by
  decide +kernel

private theorem partP538k18h18_63 : entry false policyP538k18h18 18 18 189233 176849 4 1635369 250000 500000 = true := by
  decide +kernel

private theorem partP538k18h18_64 : entry false policyP538k18h18 18 18 176849 158835 4 1544033 250000 500000 = true := by
  decide +kernel

private theorem partP538k18h18_65 : entry false policyP538k18h18 18 18 158835 137497 5 1394587 250000 500000 = true := by
  decide +kernel

private theorem partP538k18h18_66 : entry false policyP538k18h18 18 18 137497 114217 5 1175787 250000 500000 = true := by
  decide +kernel

private theorem partP538k18h18_67 : entry false policyP538k18h18 18 18 114217 86266 5 783339 250000 500000 = true := by
  decide +kernel

private theorem chainP538k18h18_68 : ChainAt false policyP538k18h18 18 18 86266 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 86266) < 250000)

private theorem chainP538k18h18_5 : ChainAt false policyP538k18h18 18 18 215405 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP538k18h18_6 (ChainAt.cons partP538k18h18_7 (ChainAt.cons partP538k18h18_8 (ChainAt.cons partP538k18h18_9 (chainP538k18h18_10))))) (ChainAt.cons partP538k18h18_62 (ChainAt.cons partP538k18h18_63 (ChainAt.cons partP538k18h18_64 (ChainAt.cons partP538k18h18_65 (ChainAt.cons partP538k18h18_66 (ChainAt.cons partP538k18h18_67 (chainP538k18h18_68)))))))

private theorem partP538k18h18_69 : entry false policyP538k18h18 18 18 254000 211726 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP538k18h18_70 : entry false policyP538k18h18 18 18 211726 162983 5 1627591 500000 1000000 = true := by
  decide +kernel

private theorem chainP538k18h18_71 : ChainAt false policyP538k18h18 18 18 162983 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 162983) < 500000)

private theorem chainP538k18h18_0 : ChainAt false policyP538k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP538k18h18_1 (ChainAt.cons partP538k18h18_2 (ChainAt.cons partP538k18h18_3 (ChainAt.cons partP538k18h18_4 (chainP538k18h18_5))))) (ChainAt.cons partP538k18h18_69 (ChainAt.cons partP538k18h18_70 (chainP538k18h18_71)))

private theorem coverP538k18h18 : Covers false policyP538k18h18 18 18 :=
  chainP538k18h18_0

theorem rangeP538k18h18 : Section false 538 574 18 18 :=
  section_of (N:=538) (M:=574) (k:=18) (H:=18) (p:=11617) (u:=99266) (P:=35661) coverP538k18h18 tollP538k18h18 gainP538k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
