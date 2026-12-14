module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 519 to 537, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL519k16h16 : Mid.Policy := ⟨519, 537, 37, 16, 10938, 102269, false⟩

private theorem gainL519k16h16 : WorstPoint.Gram.checkGain true 15 36396 519 19 = true := by
  decide +kernel

private theorem tollL519k16h16 : WorstPoint.crestToll policyL519k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL519k16h16_1 : entry false policyL519k16h16 16 16 254000 232026 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL519k16h16_2 : entry false policyL519k16h16 16 16 232026 222288 4 1931765 0 500000 = true := by
  decide +kernel

private theorem partL519k16h16_3 : entry false policyL519k16h16 16 16 222288 217459 4 1890899 0 500000 = true := by
  decide +kernel

private theorem partL519k16h16_4 : entry false policyL519k16h16 16 16 217459 215052 4 1870301 0 500000 = true := by
  decide +kernel

private theorem partL519k16h16_6 : entry false policyL519k16h16 16 16 215052 198851 4 1859949 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_7 : entry false policyL519k16h16 16 16 198851 189782 4 1788711 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_8 : entry false policyL519k16h16 16 16 189782 185059 4 1747561 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_9 : entry false policyL519k16h16 16 16 185059 183058 4 1725741 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_10 : entry false policyL519k16h16 16 16 183058 176748 4 1716413 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_11 : entry false policyL519k16h16 16 16 176748 172630 4 1686659 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_12 : entry false policyL519k16h16 16 16 172630 169962 4 1666953 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_13 : entry false policyL519k16h16 16 16 169962 168082 4 1654059 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_14 : entry false policyL519k16h16 16 16 168082 166552 4 1644915 0 250000 = true := by
  decide +kernel

private theorem partL519k16h16_16 : entry false policyL519k16h16 16 16 166552 154977 4 1637433 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_17 : entry false policyL519k16h16 16 16 154977 145355 4 1579687 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_18 : entry false policyL519k16h16 16 16 145355 137866 4 1530021 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_19 : entry false policyL519k16h16 16 16 137866 132224 4 1490215 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_20 : entry false policyL519k16h16 16 16 132224 128180 4 1459507 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_21 : entry false policyL519k16h16 16 16 128180 124990 4 1437091 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_22 : entry false policyL519k16h16 16 16 124990 122869 4 1419159 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_23 : entry false policyL519k16h16 16 16 122869 115786 4 1407109 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_24 : entry false policyL519k16h16 16 16 115786 108449 4 1366095 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_25 : entry false policyL519k16h16 16 16 108449 103190 4 1322265 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_26 : entry false policyL519k16h16 16 16 103190 99201 4 1289931 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_27 : entry false policyL519k16h16 16 16 99201 96854 4 1264849 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_28 : entry false policyL519k16h16 16 16 96854 95174 4 1249857 0 125000 = true := by
  decide +kernel

private theorem partL519k16h16_30 : entry false policyL519k16h16 16 16 95174 86726 5 1239013 0 62500 = true := by
  decide +kernel

private theorem partL519k16h16_31 : entry false policyL519k16h16 16 16 86726 79504 5 1182973 0 62500 = true := by
  decide +kernel

private theorem partL519k16h16_32 : entry false policyL519k16h16 16 16 79504 74150 5 1132861 0 62500 = true := by
  decide +kernel

private theorem partL519k16h16_33 : entry false policyL519k16h16 16 16 74150 70289 5 1094221 0 62500 = true := by
  decide +kernel

private theorem partL519k16h16_34 : entry false policyL519k16h16 16 16 70289 67571 5 1065485 0 62500 = true := by
  decide +kernel

private theorem partL519k16h16_35 : entry false policyL519k16h16 16 16 67571 65673 5 1044779 0 62500 = true := by
  decide +kernel

private theorem partL519k16h16_37 : entry false policyL519k16h16 16 16 65673 61548 5 742199772268 0 31250 = true := by
  decide +kernel

private theorem partL519k16h16_38 : entry false policyL519k16h16 16 16 61548 55346 5 759423756778 0 31250 = true := by
  decide +kernel

private theorem partL519k16h16_39 : entry false policyL519k16h16 16 16 55346 46109 4 832725778754 0 31250 = true := by
  decide +kernel

private theorem partL519k16h16_40 : entry false policyL519k16h16 16 16 46109 32342 4 873473737394 0 31250 = true := by
  decide +kernel

private theorem partL519k16h16_41 : entry false policyL519k16h16 16 16 32342 9950 4 724356 0 31250 = true := by
  decide +kernel

private theorem partL519k16h16_42 : entry false policyL519k16h16 16 16 9950 0 2 404000 0 31250 = true := by
  decide +kernel

private theorem chainL519k16h16_41 : ChainAt false policyL519k16h16 16 16 32342 0 31250 :=
  ChainAt.cons partL519k16h16_41 (ChainAt.endAt partL519k16h16_42)

private theorem partL519k16h16_43 : entry false policyL519k16h16 16 16 65673 60085 5 964539 31250 62500 = true := by
  decide +kernel

private theorem partL519k16h16_44 : entry false policyL519k16h16 16 16 60085 54618 5 646613559848 31250 62500 = true := by
  decide +kernel

private theorem partL519k16h16_45 : entry false policyL519k16h16 16 16 54618 46722 5 669329529164 31250 62500 = true := by
  decide +kernel

private theorem partL519k16h16_46 : entry false policyL519k16h16 16 16 46722 35218 5 702621478258 31250 62500 = true := by
  decide +kernel

private theorem partL519k16h16_47 : entry false policyL519k16h16 16 16 35218 14786 4 630878 31250 62500 = true := by
  decide +kernel

private theorem chainL519k16h16_48 : ChainAt false policyL519k16h16 16 16 14786 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 14786) < 31250)

private theorem chainL519k16h16_47 : ChainAt false policyL519k16h16 16 16 35218 31250 62500 :=
  ChainAt.cons partL519k16h16_47 (chainL519k16h16_48)

private theorem chainL519k16h16_36 : ChainAt false policyL519k16h16 16 16 65673 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL519k16h16_37 (ChainAt.cons partL519k16h16_38 (ChainAt.cons partL519k16h16_39 (ChainAt.cons partL519k16h16_40 (chainL519k16h16_41))))) (ChainAt.cons partL519k16h16_43 (ChainAt.cons partL519k16h16_44 (ChainAt.cons partL519k16h16_45 (ChainAt.cons partL519k16h16_46 (chainL519k16h16_47)))))

private theorem partL519k16h16_49 : entry false policyL519k16h16 16 16 95174 84184 5 1149025 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_50 : entry false policyL519k16h16 16 16 84184 75638 5 1058747 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_51 : entry false policyL519k16h16 16 16 75638 69208 5 981961 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_52 : entry false policyL519k16h16 16 16 69208 64333 5 919275 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_53 : entry false policyL519k16h16 16 16 64333 61016 5 868211 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_54 : entry false policyL519k16h16 16 16 61016 58727 5 831345 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_55 : entry false policyL519k16h16 16 16 58727 57145 5 804729 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_56 : entry false policyL519k16h16 16 16 57145 55283 5 785702 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_57 : entry false policyL519k16h16 16 16 55283 51750 5 762578 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_58 : entry false policyL519k16h16 16 16 51750 44901 5 716196 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_59 : entry false policyL519k16h16 16 16 44901 31521 5 613778 62500 125000 = true := by
  decide +kernel

private theorem partL519k16h16_60 : entry false policyL519k16h16 16 16 31521 1606 5 648990920274 62500 125000 = true := by
  decide +kernel

private theorem chainL519k16h16_61 : ChainAt false policyL519k16h16 16 16 1606 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 1606) < 62500)

private theorem chainL519k16h16_60 : ChainAt false policyL519k16h16 16 16 31521 62500 125000 :=
  ChainAt.cons partL519k16h16_60 (chainL519k16h16_61)

private theorem chainL519k16h16_29 : ChainAt false policyL519k16h16 16 16 95174 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL519k16h16_30 (ChainAt.cons partL519k16h16_31 (ChainAt.cons partL519k16h16_32 (ChainAt.cons partL519k16h16_33 (ChainAt.cons partL519k16h16_34 (ChainAt.cons partL519k16h16_35 (chainL519k16h16_36))))))) (ChainAt.cons partL519k16h16_49 (ChainAt.cons partL519k16h16_50 (ChainAt.cons partL519k16h16_51 (ChainAt.cons partL519k16h16_52 (ChainAt.cons partL519k16h16_53 (ChainAt.cons partL519k16h16_54 (ChainAt.cons partL519k16h16_55 (ChainAt.cons partL519k16h16_56 (ChainAt.cons partL519k16h16_57 (ChainAt.cons partL519k16h16_58 (ChainAt.cons partL519k16h16_59 (chainL519k16h16_60))))))))))))

private theorem chainL519k16h16_27 : ChainAt false policyL519k16h16 16 16 99201 0 125000 :=
  ChainAt.cons partL519k16h16_27 (ChainAt.cons partL519k16h16_28 (chainL519k16h16_29))

private theorem partL519k16h16_62 : entry false policyL519k16h16 16 16 166552 149954 4 1569283 125000 250000 = true := by
  decide +kernel

private theorem partL519k16h16_63 : entry false policyL519k16h16 16 16 149954 131800 4 1464037 125000 250000 = true := by
  decide +kernel

private theorem partL519k16h16_64 : entry false policyL519k16h16 16 16 131800 115777 4 1337269 125000 250000 = true := by
  decide +kernel

private theorem partL519k16h16_65 : entry false policyL519k16h16 16 16 115777 104190 4 1211523 125000 250000 = true := by
  decide +kernel

private theorem partL519k16h16_66 : entry false policyL519k16h16 16 16 104190 95076 4 1109133 125000 250000 = true := by
  decide +kernel

private theorem partL519k16h16_67 : entry false policyL519k16h16 16 16 95076 84927 5 1019015 125000 250000 = true := by
  decide +kernel

private theorem partL519k16h16_68 : entry false policyL519k16h16 16 16 84927 73566 5 904103 125000 250000 = true := by
  decide +kernel

private theorem partL519k16h16_69 : entry false policyL519k16h16 16 16 73566 61212 5 744447 125000 250000 = true := by
  decide +kernel

private theorem partL519k16h16_70 : entry false policyL519k16h16 16 16 61212 45521 5 459677 125000 250000 = true := by
  decide +kernel

private theorem chainL519k16h16_71 : ChainAt false policyL519k16h16 16 16 45521 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 45521) < 125000)

private theorem chainL519k16h16_15 : ChainAt false policyL519k16h16 16 16 166552 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL519k16h16_16 (ChainAt.cons partL519k16h16_17 (ChainAt.cons partL519k16h16_18 (ChainAt.cons partL519k16h16_19 (ChainAt.cons partL519k16h16_20 (ChainAt.cons partL519k16h16_21 (ChainAt.cons partL519k16h16_22 (ChainAt.cons partL519k16h16_23 (ChainAt.cons partL519k16h16_24 (ChainAt.cons partL519k16h16_25 (ChainAt.cons partL519k16h16_26 (chainL519k16h16_27)))))))))))) (ChainAt.cons partL519k16h16_62 (ChainAt.cons partL519k16h16_63 (ChainAt.cons partL519k16h16_64 (ChainAt.cons partL519k16h16_65 (ChainAt.cons partL519k16h16_66 (ChainAt.cons partL519k16h16_67 (ChainAt.cons partL519k16h16_68 (ChainAt.cons partL519k16h16_69 (ChainAt.cons partL519k16h16_70 (chainL519k16h16_71))))))))))

private theorem chainL519k16h16_13 : ChainAt false policyL519k16h16 16 16 169962 0 250000 :=
  ChainAt.cons partL519k16h16_13 (ChainAt.cons partL519k16h16_14 (chainL519k16h16_15))

private theorem partL519k16h16_72 : entry false policyL519k16h16 16 16 215052 185747 4 1805321 250000 500000 = true := by
  decide +kernel

private theorem partL519k16h16_73 : entry false policyL519k16h16 16 16 185747 171750 4 1610421 250000 500000 = true := by
  decide +kernel

private theorem partL519k16h16_74 : entry false policyL519k16h16 16 16 171750 147148 4 1504001 250000 500000 = true := by
  decide +kernel

private theorem partL519k16h16_75 : entry false policyL519k16h16 16 16 147148 121187 4 1282413 250000 500000 = true := by
  decide +kernel

private theorem partL519k16h16_76 : entry false policyL519k16h16 16 16 121187 92744 5 939735 250000 500000 = true := by
  decide +kernel

private theorem chainL519k16h16_77 : ChainAt false policyL519k16h16 16 16 92744 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 92744) < 250000)

private theorem chainL519k16h16_5 : ChainAt false policyL519k16h16 16 16 215052 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL519k16h16_6 (ChainAt.cons partL519k16h16_7 (ChainAt.cons partL519k16h16_8 (ChainAt.cons partL519k16h16_9 (ChainAt.cons partL519k16h16_10 (ChainAt.cons partL519k16h16_11 (ChainAt.cons partL519k16h16_12 (chainL519k16h16_13)))))))) (ChainAt.cons partL519k16h16_72 (ChainAt.cons partL519k16h16_73 (ChainAt.cons partL519k16h16_74 (ChainAt.cons partL519k16h16_75 (ChainAt.cons partL519k16h16_76 (chainL519k16h16_77))))))

private theorem partL519k16h16_78 : entry false policyL519k16h16 16 16 254000 209004 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL519k16h16_79 : entry false policyL519k16h16 16 16 209004 156939 4 1591571 500000 1000000 = true := by
  decide +kernel

private theorem chainL519k16h16_80 : ChainAt false policyL519k16h16 16 16 156939 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 156939) < 500000)

private theorem chainL519k16h16_0 : ChainAt false policyL519k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL519k16h16_1 (ChainAt.cons partL519k16h16_2 (ChainAt.cons partL519k16h16_3 (ChainAt.cons partL519k16h16_4 (chainL519k16h16_5))))) (ChainAt.cons partL519k16h16_78 (ChainAt.cons partL519k16h16_79 (chainL519k16h16_80)))

private theorem coverL519k16h16 : Covers false policyL519k16h16 16 16 :=
  chainL519k16h16_0

theorem rangeL519k16h16 : Section 519 537 16 16 :=
  section_of (N:=519) (M:=537) (k:=16) (H:=16) (p:=10938) (u:=102269) (P:=36396) coverL519k16h16 tollL519k16h16 gainL519k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
