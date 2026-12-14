module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 661 to 689, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW661k21h21 : Mid.Policy := ⟨661, 689, 8, 5, 10797, 99735, false⟩

private theorem gainW661k21h21 : WorstPoint.Gram.checkGain false 21 43056 661 29 = true := by
  decide +kernel

private theorem tollW661k21h21 : WorstPoint.hitToll policyW661k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW661k21h21_0 : entry false policyW661k21h21 21 21 254000 169868 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_1 : entry false policyW661k21h21 21 21 169868 159824 5 1651803 0 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_2 : entry false policyW661k21h21 21 21 159824 155298 5 1602321 0 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_3 : entry false policyW661k21h21 21 21 155298 153245 5 1579517 0 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_4 : entry false policyW661k21h21 21 21 153245 152166 5 1569063 0 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_5 : entry false policyW661k21h21 21 21 152166 151709 5 1563541 0 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_7 : entry false policyW661k21h21 21 21 151709 142322 5 1561195 0 186486 = true := by
  decide +kernel

private theorem partW661k21h21_8 : entry false policyW661k21h21 21 21 142322 138891 5 1512225 0 186486 = true := by
  decide +kernel

private theorem partW661k21h21_9 : entry false policyW661k21h21 21 21 138891 137799 5 1493925 0 186486 = true := by
  decide +kernel

private theorem partW661k21h21_10 : entry false policyW661k21h21 21 21 137799 137444 5 1488053 0 186486 = true := by
  decide +kernel

private theorem partW661k21h21_12 : entry false policyW661k21h21 21 21 137444 130702 5 1486139 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_13 : entry false policyW661k21h21 21 21 130702 128068 5 1449311 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_14 : entry false policyW661k21h21 21 21 128068 127070 5 1434665 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_15 : entry false policyW661k21h21 21 21 127070 126008 5 1429076 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_16 : entry false policyW661k21h21 21 21 126008 124680 5 1423106 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_17 : entry false policyW661k21h21 21 21 124680 121535 5 1415604 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_18 : entry false policyW661k21h21 21 21 121535 116658 5 1397676 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_19 : entry false policyW661k21h21 21 21 116658 109371 5 1369410 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_20 : entry false policyW661k21h21 21 21 109371 99469 5 1326052 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_21 : entry false policyW661k21h21 21 21 99469 86974 5 1264750 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_22 : entry false policyW661k21h21 21 21 86974 71219 5 1182856 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_23 : entry false policyW661k21h21 21 21 71219 51261 5 1070676 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_24 : entry false policyW661k21h21 21 21 51261 25681 5 908836 0 93243 = true := by
  decide +kernel

private theorem partW661k21h21_25 : entry false policyW661k21h21 21 21 25681 0 3 644212 0 93243 = true := by
  decide +kernel

private theorem chainW661k21h21_13 : ChainAt false policyW661k21h21 21 21 130702 0 93243 :=
  ChainAt.cons partW661k21h21_13 (ChainAt.cons partW661k21h21_14 (ChainAt.cons partW661k21h21_15 (ChainAt.cons partW661k21h21_16 (ChainAt.cons partW661k21h21_17 (ChainAt.cons partW661k21h21_18 (ChainAt.cons partW661k21h21_19 (ChainAt.cons partW661k21h21_20 (ChainAt.cons partW661k21h21_21 (ChainAt.cons partW661k21h21_22 (ChainAt.cons partW661k21h21_23 (ChainAt.cons partW661k21h21_24 (ChainAt.endAt partW661k21h21_25))))))))))))

private theorem partW661k21h21_26 : entry false policyW661k21h21 21 21 137444 130390 5 1409499 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_27 : entry false policyW661k21h21 21 21 130390 126673 5 1362323 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_28 : entry false policyW661k21h21 21 21 126673 123157 5 1336684 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_29 : entry false policyW661k21h21 21 21 123157 118864 5 1311892 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_30 : entry false policyW661k21h21 21 21 118864 113387 5 1280860 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_31 : entry false policyW661k21h21 21 21 113387 106223 5 1239936 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_32 : entry false policyW661k21h21 21 21 106223 97125 5 1183870 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_33 : entry false policyW661k21h21 21 21 97125 85819 5 1107746 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_34 : entry false policyW661k21h21 21 21 85819 71846 5 1003282 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_35 : entry false policyW661k21h21 21 21 71846 51945 5 851782 93243 186486 = true := by
  decide +kernel

private theorem partW661k21h21_36 : entry false policyW661k21h21 21 21 51945 19851 5 536030 93243 186486 = true := by
  decide +kernel

private theorem chainW661k21h21_37 : ChainAt false policyW661k21h21 21 21 19851 93243 186486 :=
  ChainAt.close (by decide +kernel : min 186486 (Maple.exteriorCost 19851) < 93243)

private theorem chainW661k21h21_27 : ChainAt false policyW661k21h21 21 21 130390 93243 186486 :=
  ChainAt.cons partW661k21h21_27 (ChainAt.cons partW661k21h21_28 (ChainAt.cons partW661k21h21_29 (ChainAt.cons partW661k21h21_30 (ChainAt.cons partW661k21h21_31 (ChainAt.cons partW661k21h21_32 (ChainAt.cons partW661k21h21_33 (ChainAt.cons partW661k21h21_34 (ChainAt.cons partW661k21h21_35 (ChainAt.cons partW661k21h21_36 (chainW661k21h21_37))))))))))

private theorem chainW661k21h21_11 : ChainAt false policyW661k21h21 21 21 137444 0 186486 :=
  ChainAt.split (mid:=93243) (ChainAt.cons partW661k21h21_12 (chainW661k21h21_13)) (ChainAt.cons partW661k21h21_26 (chainW661k21h21_27))

private theorem partW661k21h21_38 : entry false policyW661k21h21 21 21 151709 143258 5 1412785 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_39 : entry false policyW661k21h21 21 21 143258 137499 5 1345373 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_40 : entry false policyW661k21h21 21 21 137499 133683 5 1296611 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_41 : entry false policyW661k21h21 21 21 133683 130932 5 1262823 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_42 : entry false policyW661k21h21 21 21 130932 128961 5 1237645 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_43 : entry false policyW661k21h21 21 21 128961 127658 5 1219143 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_44 : entry false policyW661k21h21 21 21 127658 126784 5 1206685 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_45 : entry false policyW661k21h21 21 21 126784 126187 5 1198223 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_46 : entry false policyW661k21h21 21 21 126187 125793 5 1192393 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_47 : entry false policyW661k21h21 21 21 125793 125363 5 1188521 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_48 : entry false policyW661k21h21 21 21 125363 125066 5 1184275 186486 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_50 : entry false policyW661k21h21 21 21 125066 118592 5 1181328 186486 239783 = true := by
  decide +kernel

private theorem partW661k21h21_51 : entry false policyW661k21h21 21 21 118592 110310 5 1114206 186486 239783 = true := by
  decide +kernel

private theorem partW661k21h21_52 : entry false policyW661k21h21 21 21 110310 99350 5 1018186 186486 239783 = true := by
  decide +kernel

private theorem partW661k21h21_53 : entry false policyW661k21h21 21 21 99350 83619 5 862814 186486 239783 = true := by
  decide +kernel

private theorem chainW661k21h21_54 : ChainAt false policyW661k21h21 21 21 83619 186486 239783 :=
  ChainAt.close (by decide +kernel : min 239783 (Maple.exteriorCost 83619) < 186486)

private theorem partW661k21h21_55 : entry false policyW661k21h21 21 21 125066 120259 5 1042031 239783 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_56 : entry false policyW661k21h21 21 21 120259 114309 5 968424 239783 1000000 = true := by
  decide +kernel

private theorem partW661k21h21_57 : entry false policyW661k21h21 21 21 114309 103844 5 857818 239783 1000000 = true := by
  decide +kernel

private theorem chainW661k21h21_58 : ChainAt false policyW661k21h21 21 21 103844 239783 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 103844) < 239783)

private theorem chainW661k21h21_49 : ChainAt false policyW661k21h21 21 21 125066 186486 1000000 :=
  ChainAt.split (mid:=239783) (ChainAt.cons partW661k21h21_50 (ChainAt.cons partW661k21h21_51 (ChainAt.cons partW661k21h21_52 (ChainAt.cons partW661k21h21_53 (chainW661k21h21_54))))) (ChainAt.cons partW661k21h21_55 (ChainAt.cons partW661k21h21_56 (ChainAt.cons partW661k21h21_57 (chainW661k21h21_58))))

private theorem chainW661k21h21_44 : ChainAt false policyW661k21h21 21 21 127658 186486 1000000 :=
  ChainAt.cons partW661k21h21_44 (ChainAt.cons partW661k21h21_45 (ChainAt.cons partW661k21h21_46 (ChainAt.cons partW661k21h21_47 (ChainAt.cons partW661k21h21_48 (chainW661k21h21_49)))))

private theorem chainW661k21h21_6 : ChainAt false policyW661k21h21 21 21 151709 0 1000000 :=
  ChainAt.split (mid:=186486) (ChainAt.cons partW661k21h21_7 (ChainAt.cons partW661k21h21_8 (ChainAt.cons partW661k21h21_9 (ChainAt.cons partW661k21h21_10 (chainW661k21h21_11))))) (ChainAt.cons partW661k21h21_38 (ChainAt.cons partW661k21h21_39 (ChainAt.cons partW661k21h21_40 (ChainAt.cons partW661k21h21_41 (ChainAt.cons partW661k21h21_42 (ChainAt.cons partW661k21h21_43 (chainW661k21h21_44)))))))

private theorem coverW661k21h21 : Covers false policyW661k21h21 21 21 :=
  ChainAt.cons partW661k21h21_0 (ChainAt.cons partW661k21h21_1 (ChainAt.cons partW661k21h21_2 (ChainAt.cons partW661k21h21_3 (ChainAt.cons partW661k21h21_4 (ChainAt.cons partW661k21h21_5 (chainW661k21h21_6))))))

theorem rangeW661k21h21 : Section false 661 689 21 21 :=
  section_of (p:=10797) (u:=99735) (P:=43056) coverW661k21h21 tollW661k21h21 gainW661k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
