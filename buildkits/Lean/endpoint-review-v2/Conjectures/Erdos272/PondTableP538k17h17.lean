module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 538 to 574, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP538k17h17 : Mid.Policy := ⟨538, 574, 37, 17, 11356, 98496, false⟩

private theorem gainP538k17h17 : WorstPoint.Gram.checkGain false 17 33892 538 37 = true := by
  decide +kernel

private theorem tollP538k17h17 : WorstPoint.crestToll policyP538k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP538k17h17_1 : entry false policyP538k17h17 17 17 254000 229605 4 1999 0 500000 = true := by
  decide +kernel

private theorem partP538k17h17_2 : entry false policyP538k17h17 17 17 229605 218835 4 1921687 0 500000 = true := by
  decide +kernel

private theorem partP538k17h17_3 : entry false policyP538k17h17 17 17 218835 213586 4 1876195 0 500000 = true := by
  decide +kernel

private theorem partP538k17h17_4 : entry false policyP538k17h17 17 17 213586 211806 4 1853617 0 500000 = true := by
  decide +kernel

private theorem partP538k17h17_6 : entry false policyP538k17h17 17 17 211806 196236 4 1845897 0 250000 = true := by
  decide +kernel

private theorem partP538k17h17_7 : entry false policyP538k17h17 17 17 196236 186820 4 1776943 0 250000 = true := by
  decide +kernel

private theorem partP538k17h17_8 : entry false policyP538k17h17 17 17 186820 183048 4 1733909 0 250000 = true := by
  decide +kernel

private theorem partP538k17h17_9 : entry false policyP538k17h17 17 17 183048 175773 4 1716367 0 250000 = true := by
  decide +kernel

private theorem partP538k17h17_10 : entry false policyP538k17h17 17 17 175773 170913 4 1682013 0 250000 = true := by
  decide +kernel

private theorem partP538k17h17_11 : entry false policyP538k17h17 17 17 170913 167845 4 1658667 0 250000 = true := by
  decide +kernel

private theorem partP538k17h17_12 : entry false policyP538k17h17 17 17 167845 166395 4 1643757 0 250000 = true := by
  decide +kernel

private theorem partP538k17h17_13 : entry false policyP538k17h17 17 17 166395 164702 4 1636663 0 250000 = true := by
  decide +kernel

private theorem partP538k17h17_15 : entry false policyP538k17h17 17 17 164702 152237 4 1628341 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_16 : entry false policyP538k17h17 17 17 152237 142537 4 1565705 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_17 : entry false policyP538k17h17 17 17 142537 135667 4 1515165 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_18 : entry false policyP538k17h17 17 17 135667 130371 4 1478323 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_19 : entry false policyP538k17h17 17 17 130371 126604 4 1449279 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_20 : entry false policyP538k17h17 17 17 126604 123843 4 1428261 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_21 : entry false policyP538k17h17 17 17 123843 117409 4 1412655 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_22 : entry false policyP538k17h17 17 17 117409 111356 4 1375601 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_23 : entry false policyP538k17h17 17 17 111356 106298 4 1339803 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_24 : entry false policyP538k17h17 17 17 106298 102217 5 1309137 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_25 : entry false policyP538k17h17 17 17 102217 98497 5 1283857 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_26 : entry false policyP538k17h17 17 17 98497 95932 5 1260371 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_27 : entry false policyP538k17h17 17 17 95932 93122 5 1243917 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_28 : entry false policyP538k17h17 17 17 93122 91061 5 1225637 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_29 : entry false policyP538k17h17 17 17 91061 89507 5 1212055 0 125000 = true := by
  decide +kernel

private theorem partP538k17h17_31 : entry false policyP538k17h17 17 17 89507 82401 5 1201711 0 62500 = true := by
  decide +kernel

private theorem partP538k17h17_32 : entry false policyP538k17h17 17 17 82401 77343 5 1153225 0 62500 = true := by
  decide +kernel

private theorem partP538k17h17_33 : entry false policyP538k17h17 17 17 77343 73900 5 1117427 0 62500 = true := by
  decide +kernel

private theorem partP538k17h17_34 : entry false policyP538k17h17 17 17 73900 71524 5 1092385 0 62500 = true := by
  decide +kernel

private theorem partP538k17h17_35 : entry false policyP538k17h17 17 17 71524 70039 5 1074761 0 62500 = true := by
  decide +kernel

private theorem partP538k17h17_37 : entry false policyP538k17h17 17 17 70039 64184 5 715545779140 0 31250 = true := by
  decide +kernel

private theorem partP538k17h17_38 : entry false policyP538k17h17 17 17 64184 56001 5 739701758084 0 31250 = true := by
  decide +kernel

private theorem partP538k17h17_39 : entry false policyP538k17h17 17 17 56001 44656 5 773979725560 0 31250 = true := by
  decide +kernel

private theorem partP538k17h17_40 : entry false policyP538k17h17 17 17 44656 29068 5 822555672834 0 31250 = true := by
  decide +kernel

private theorem partP538k17h17_41 : entry false policyP538k17h17 17 17 29068 5557 4 686974 0 31250 = true := by
  decide +kernel

private theorem partP538k17h17_42 : entry false policyP538k17h17 17 17 5557 0 2 303182 0 31250 = true := by
  decide +kernel

private theorem chainP538k17h17_41 : ChainAt false policyP538k17h17 17 17 29068 0 31250 :=
  ChainAt.cons partP538k17h17_41 (ChainAt.endAt partP538k17h17_42)

private theorem partP538k17h17_43 : entry false policyP538k17h17 17 17 70039 64968 5 1002665 31250 62500 = true := by
  decide +kernel

private theorem partP538k17h17_44 : entry false policyP538k17h17 17 17 64968 59978 5 618021576248 31250 62500 = true := by
  decide +kernel

private theorem partP538k17h17_45 : entry false policyP538k17h17 17 17 59978 53215 5 638439550660 31250 62500 = true := by
  decide +kernel

private theorem partP538k17h17_46 : entry false policyP538k17h17 17 17 53215 44083 5 666461512002 31250 62500 = true := by
  decide +kernel

private theorem partP538k17h17_47 : entry false policyP538k17h17 17 17 44083 31669 5 745170 31250 62500 = true := by
  decide +kernel

private theorem partP538k17h17_48 : entry false policyP538k17h17 17 17 31669 11631 5 578002 31250 62500 = true := by
  decide +kernel

private theorem chainP538k17h17_49 : ChainAt false policyP538k17h17 17 17 11631 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 11631) < 31250)

private theorem chainP538k17h17_47 : ChainAt false policyP538k17h17 17 17 44083 31250 62500 :=
  ChainAt.cons partP538k17h17_47 (ChainAt.cons partP538k17h17_48 (chainP538k17h17_49))

private theorem chainP538k17h17_36 : ChainAt false policyP538k17h17 17 17 70039 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP538k17h17_37 (ChainAt.cons partP538k17h17_38 (ChainAt.cons partP538k17h17_39 (ChainAt.cons partP538k17h17_40 (chainP538k17h17_41))))) (ChainAt.cons partP538k17h17_43 (ChainAt.cons partP538k17h17_44 (ChainAt.cons partP538k17h17_45 (ChainAt.cons partP538k17h17_46 (chainP538k17h17_47)))))

private theorem partP538k17h17_50 : entry false policyP538k17h17 17 17 89507 79700 5 1103519 62500 125000 = true := by
  decide +kernel

private theorem partP538k17h17_51 : entry false policyP538k17h17 17 17 79700 72946 5 1019285 62500 125000 = true := by
  decide +kernel

private theorem partP538k17h17_52 : entry false policyP538k17h17 17 17 72946 68219 5 956295 62500 125000 = true := by
  decide +kernel

private theorem partP538k17h17_53 : entry false policyP538k17h17 17 17 68219 65303 5 909187 62500 125000 = true := by
  decide +kernel

private theorem partP538k17h17_54 : entry false policyP538k17h17 17 17 65303 63468 5 878649 62500 125000 = true := by
  decide +kernel

private theorem partP538k17h17_56 : entry false policyP538k17h17 17 17 63468 58748 5 858777 62500 93750 = true := by
  decide +kernel

private theorem partP538k17h17_57 : entry false policyP538k17h17 17 17 58748 54006 5 526347331324 62500 93750 = true := by
  decide +kernel

private theorem partP538k17h17_58 : entry false policyP538k17h17 17 17 54006 47697 5 746216 62500 93750 = true := by
  decide +kernel

private theorem partP538k17h17_59 : entry false policyP538k17h17 17 17 47697 37671 5 657994 62500 93750 = true := by
  decide +kernel

private theorem partP538k17h17_60 : entry false policyP538k17h17 17 17 37671 18778 5 474038 62500 93750 = true := by
  decide +kernel

private theorem chainP538k17h17_61 : ChainAt false policyP538k17h17 17 17 18778 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 18778) < 62500)

private theorem chainP538k17h17_60 : ChainAt false policyP538k17h17 17 17 37671 62500 93750 :=
  ChainAt.cons partP538k17h17_60 (chainP538k17h17_61)

private theorem partP538k17h17_62 : entry false policyP538k17h17 17 17 63468 57470 5 740813 93750 125000 = true := by
  decide +kernel

private theorem partP538k17h17_63 : entry false policyP538k17h17 17 17 57470 52839 5 644912 93750 125000 = true := by
  decide +kernel

private theorem partP538k17h17_64 : entry false policyP538k17h17 17 17 52839 43732 5 553860 93750 125000 = true := by
  decide +kernel

private theorem chainP538k17h17_65 : ChainAt false policyP538k17h17 17 17 43732 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 43732) < 93750)

private theorem chainP538k17h17_55 : ChainAt false policyP538k17h17 17 17 63468 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP538k17h17_56 (ChainAt.cons partP538k17h17_57 (ChainAt.cons partP538k17h17_58 (ChainAt.cons partP538k17h17_59 (chainP538k17h17_60))))) (ChainAt.cons partP538k17h17_62 (ChainAt.cons partP538k17h17_63 (ChainAt.cons partP538k17h17_64 (chainP538k17h17_65))))

private theorem chainP538k17h17_30 : ChainAt false policyP538k17h17 17 17 89507 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP538k17h17_31 (ChainAt.cons partP538k17h17_32 (ChainAt.cons partP538k17h17_33 (ChainAt.cons partP538k17h17_34 (ChainAt.cons partP538k17h17_35 (chainP538k17h17_36)))))) (ChainAt.cons partP538k17h17_50 (ChainAt.cons partP538k17h17_51 (ChainAt.cons partP538k17h17_52 (ChainAt.cons partP538k17h17_53 (ChainAt.cons partP538k17h17_54 (chainP538k17h17_55))))))

private theorem chainP538k17h17_27 : ChainAt false policyP538k17h17 17 17 95932 0 125000 :=
  ChainAt.cons partP538k17h17_27 (ChainAt.cons partP538k17h17_28 (ChainAt.cons partP538k17h17_29 (chainP538k17h17_30)))

private theorem partP538k17h17_66 : entry false policyP538k17h17 17 17 164702 147725 4 1557973 125000 250000 = true := by
  decide +kernel

private theorem partP538k17h17_67 : entry false policyP538k17h17 17 17 147725 129260 4 1449197 125000 250000 = true := by
  decide +kernel

private theorem partP538k17h17_68 : entry false policyP538k17h17 17 17 129260 114557 4 1318327 125000 250000 = true := by
  decide +kernel

private theorem partP538k17h17_69 : entry false policyP538k17h17 17 17 114557 104420 5 1201265 125000 250000 = true := by
  decide +kernel

private theorem partP538k17h17_70 : entry false policyP538k17h17 17 17 104420 94402 5 1111285 125000 250000 = true := by
  decide +kernel

private theorem partP538k17h17_71 : entry false policyP538k17h17 17 17 94402 83885 5 1011925 125000 250000 = true := by
  decide +kernel

private theorem partP538k17h17_72 : entry false policyP538k17h17 17 17 83885 73343 5 891131 125000 250000 = true := by
  decide +kernel

private theorem partP538k17h17_73 : entry false policyP538k17h17 17 17 73343 62808 5 740787 125000 250000 = true := by
  decide +kernel

private theorem partP538k17h17_74 : entry false policyP538k17h17 17 17 62808 51183 5 514671 125000 250000 = true := by
  decide +kernel

private theorem chainP538k17h17_75 : ChainAt false policyP538k17h17 17 17 51183 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 51183) < 125000)

private theorem chainP538k17h17_14 : ChainAt false policyP538k17h17 17 17 164702 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP538k17h17_15 (ChainAt.cons partP538k17h17_16 (ChainAt.cons partP538k17h17_17 (ChainAt.cons partP538k17h17_18 (ChainAt.cons partP538k17h17_19 (ChainAt.cons partP538k17h17_20 (ChainAt.cons partP538k17h17_21 (ChainAt.cons partP538k17h17_22 (ChainAt.cons partP538k17h17_23 (ChainAt.cons partP538k17h17_24 (ChainAt.cons partP538k17h17_25 (ChainAt.cons partP538k17h17_26 (chainP538k17h17_27))))))))))))) (ChainAt.cons partP538k17h17_66 (ChainAt.cons partP538k17h17_67 (ChainAt.cons partP538k17h17_68 (ChainAt.cons partP538k17h17_69 (ChainAt.cons partP538k17h17_70 (ChainAt.cons partP538k17h17_71 (ChainAt.cons partP538k17h17_72 (ChainAt.cons partP538k17h17_73 (ChainAt.cons partP538k17h17_74 (chainP538k17h17_75))))))))))

private theorem chainP538k17h17_13 : ChainAt false policyP538k17h17 17 17 166395 0 250000 :=
  ChainAt.cons partP538k17h17_13 (chainP538k17h17_14)

private theorem partP538k17h17_76 : entry false policyP538k17h17 17 17 211806 183964 4 1785195 250000 500000 = true := by
  decide +kernel

private theorem partP538k17h17_77 : entry false policyP538k17h17 17 17 183964 164795 4 1597441 250000 500000 = true := by
  decide +kernel

private theorem partP538k17h17_78 : entry false policyP538k17h17 17 17 164795 138688 4 1446661 250000 500000 = true := by
  decide +kernel

private theorem partP538k17h17_79 : entry false policyP538k17h17 17 17 138688 112856 4 1189843 250000 500000 = true := by
  decide +kernel

private theorem partP538k17h17_80 : entry false policyP538k17h17 17 17 112856 79212 5 741003 250000 500000 = true := by
  decide +kernel

private theorem chainP538k17h17_81 : ChainAt false policyP538k17h17 17 17 79212 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 79212) < 250000)

private theorem chainP538k17h17_5 : ChainAt false policyP538k17h17 17 17 211806 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP538k17h17_6 (ChainAt.cons partP538k17h17_7 (ChainAt.cons partP538k17h17_8 (ChainAt.cons partP538k17h17_9 (ChainAt.cons partP538k17h17_10 (ChainAt.cons partP538k17h17_11 (ChainAt.cons partP538k17h17_12 (chainP538k17h17_13)))))))) (ChainAt.cons partP538k17h17_76 (ChainAt.cons partP538k17h17_77 (ChainAt.cons partP538k17h17_78 (ChainAt.cons partP538k17h17_79 (ChainAt.cons partP538k17h17_80 (chainP538k17h17_81))))))

private theorem partP538k17h17_82 : entry false policyP538k17h17 17 17 254000 208192 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP538k17h17_83 : entry false policyP538k17h17 17 17 208192 156217 4 1580391 500000 1000000 = true := by
  decide +kernel

private theorem chainP538k17h17_84 : ChainAt false policyP538k17h17 17 17 156217 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 156217) < 500000)

private theorem chainP538k17h17_0 : ChainAt false policyP538k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP538k17h17_1 (ChainAt.cons partP538k17h17_2 (ChainAt.cons partP538k17h17_3 (ChainAt.cons partP538k17h17_4 (chainP538k17h17_5))))) (ChainAt.cons partP538k17h17_82 (ChainAt.cons partP538k17h17_83 (chainP538k17h17_84)))

private theorem coverP538k17h17 : Covers false policyP538k17h17 17 17 :=
  chainP538k17h17_0

theorem rangeP538k17h17 : Section false 538 574 17 17 :=
  section_of (N:=538) (M:=574) (k:=17) (H:=17) (p:=11356) (u:=98496) (P:=33892) coverP538k17h17 tollP538k17h17 gainP538k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
