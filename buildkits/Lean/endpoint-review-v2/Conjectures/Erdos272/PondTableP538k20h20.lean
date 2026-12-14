module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 538 to 574, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP538k20h20 : Mid.Policy := ⟨538, 574, 37, 20, 12463, 100613, false⟩

private theorem gainP538k20h20 : WorstPoint.Gram.checkGain false 20 38753 538 37 = true := by
  decide +kernel

private theorem tollP538k20h20 : WorstPoint.crestToll policyP538k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP538k20h20_1 : entry false policyP538k20h20 20 20 254000 235663 5 1999 0 500000 = true := by
  decide +kernel

private theorem partP538k20h20_2 : entry false policyP538k20h20 20 20 235663 230772 5 1946807 0 500000 = true := by
  decide +kernel

private theorem partP538k20h20_3 : entry false policyP538k20h20 20 20 230772 228880 5 1926551 0 500000 = true := by
  decide +kernel

private theorem partP538k20h20_4 : entry false policyP538k20h20 20 20 228880 224577 5 1918659 0 500000 = true := by
  decide +kernel

private theorem partP538k20h20_5 : entry false policyP538k20h20 20 20 224577 222723 5 1900585 0 500000 = true := by
  decide +kernel

private theorem partP538k20h20_7 : entry false policyP538k20h20 20 20 222723 209342 5 1892743 0 250000 = true := by
  decide +kernel

private theorem partP538k20h20_8 : entry false policyP538k20h20 20 20 209342 203353 5 1835159 0 250000 = true := by
  decide +kernel

private theorem partP538k20h20_9 : entry false policyP538k20h20 20 20 203353 200958 5 1808789 0 250000 = true := by
  decide +kernel

private theorem partP538k20h20_11 : entry false policyP538k20h20 20 20 200958 189892 5 1798135 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_12 : entry false policyP538k20h20 20 20 189892 181687 5 1748065 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_13 : entry false policyP538k20h20 20 20 181687 175004 5 1709993 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_14 : entry false policyP538k20h20 20 20 175004 170392 5 1678341 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_15 : entry false policyP538k20h20 20 20 170392 166795 5 1656145 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_16 : entry false policyP538k20h20 20 20 166795 164449 5 1638623 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_17 : entry false policyP538k20h20 20 20 164449 162469 5 341587968680 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_18 : entry false policyP538k20h20 20 20 162469 160158 5 348411965708 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_19 : entry false policyP538k20h20 20 20 160158 157144 5 356399962188 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_20 : entry false policyP538k20h20 20 20 157144 153219 5 366859957514 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_21 : entry false policyP538k20h20 20 20 153219 148258 5 380553951280 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_22 : entry false policyP538k20h20 20 20 148258 141862 5 397981943152 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_23 : entry false policyP538k20h20 20 20 141862 134423 5 420647932230 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_24 : entry false policyP538k20h20 20 20 134423 125978 5 447303918852 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_25 : entry false policyP538k20h20 20 20 125978 116324 5 477955902690 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_26 : entry false policyP538k20h20 20 20 116324 99305 5 513531882784 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_27 : entry false policyP538k20h20 20 20 99305 79072 5 577723843230 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_28 : entry false policyP538k20h20 20 20 79072 55255 5 1129790 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_29 : entry false policyP538k20h20 20 20 55255 26122 5 945256 0 125000 = true := by
  decide +kernel

private theorem partP538k20h20_30 : entry false policyP538k20h20 20 20 26122 0 3 651494 0 125000 = true := by
  decide +kernel

private theorem chainP538k20h20_27 : ChainAt false policyP538k20h20 20 20 99305 0 125000 :=
  ChainAt.cons partP538k20h20_27 (ChainAt.cons partP538k20h20_28 (ChainAt.cons partP538k20h20_29 (ChainAt.endAt partP538k20h20_30)))

private theorem chainP538k20h20_13 : ChainAt false policyP538k20h20 20 20 181687 0 125000 :=
  ChainAt.cons partP538k20h20_13 (ChainAt.cons partP538k20h20_14 (ChainAt.cons partP538k20h20_15 (ChainAt.cons partP538k20h20_16 (ChainAt.cons partP538k20h20_17 (ChainAt.cons partP538k20h20_18 (ChainAt.cons partP538k20h20_19 (ChainAt.cons partP538k20h20_20 (ChainAt.cons partP538k20h20_21 (ChainAt.cons partP538k20h20_22 (ChainAt.cons partP538k20h20_23 (ChainAt.cons partP538k20h20_24 (ChainAt.cons partP538k20h20_25 (ChainAt.cons partP538k20h20_26 (chainP538k20h20_27))))))))))))))

private theorem partP538k20h20_31 : entry false policyP538k20h20 20 20 200958 183241 5 1764249 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_32 : entry false policyP538k20h20 20 20 183241 170736 5 1667219 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_33 : entry false policyP538k20h20 20 20 170736 162105 5 1594507 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_34 : entry false policyP538k20h20 20 20 162105 156155 5 1541929 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_35 : entry false policyP538k20h20 20 20 156155 151837 5 1504392 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_36 : entry false policyP538k20h20 20 20 151837 143911 5 1476432 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_37 : entry false policyP538k20h20 20 20 143911 133359 5 1423366 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_38 : entry false policyP538k20h20 20 20 133359 120666 5 3229351958 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_39 : entry false policyP538k20h20 20 20 120666 105167 5 1251574 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_40 : entry false policyP538k20h20 20 20 105167 84481 5 1118234 125000 250000 = true := by
  decide +kernel

private theorem partP538k20h20_41 : entry false policyP538k20h20 20 20 84481 55798 5 898582 125000 250000 = true := by
  decide +kernel

private theorem chainP538k20h20_42 : ChainAt false policyP538k20h20 20 20 55798 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55798) < 125000)

private theorem chainP538k20h20_33 : ChainAt false policyP538k20h20 20 20 170736 125000 250000 :=
  ChainAt.cons partP538k20h20_33 (ChainAt.cons partP538k20h20_34 (ChainAt.cons partP538k20h20_35 (ChainAt.cons partP538k20h20_36 (ChainAt.cons partP538k20h20_37 (ChainAt.cons partP538k20h20_38 (ChainAt.cons partP538k20h20_39 (ChainAt.cons partP538k20h20_40 (ChainAt.cons partP538k20h20_41 (chainP538k20h20_42)))))))))

private theorem chainP538k20h20_10 : ChainAt false policyP538k20h20 20 20 200958 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP538k20h20_11 (ChainAt.cons partP538k20h20_12 (chainP538k20h20_13))) (ChainAt.cons partP538k20h20_31 (ChainAt.cons partP538k20h20_32 (chainP538k20h20_33)))

private theorem partP538k20h20_43 : entry false policyP538k20h20 20 20 222723 200803 5 1851689 250000 500000 = true := by
  decide +kernel

private theorem partP538k20h20_44 : entry false policyP538k20h20 20 20 200803 187213 5 1714485 250000 500000 = true := by
  decide +kernel

private theorem partP538k20h20_45 : entry false policyP538k20h20 20 20 187213 180555 5 1620981 250000 500000 = true := by
  decide +kernel

private theorem partP538k20h20_46 : entry false policyP538k20h20 20 20 180555 170914 5 1572185 250000 500000 = true := by
  decide +kernel

private theorem partP538k20h20_47 : entry false policyP538k20h20 20 20 170914 156308 5 1497285 250000 500000 = true := by
  decide +kernel

private theorem partP538k20h20_48 : entry false policyP538k20h20 20 20 156308 142421 5 1371563 250000 500000 = true := by
  decide +kernel

private theorem partP538k20h20_49 : entry false policyP538k20h20 20 20 142421 125945 5 1232144 250000 500000 = true := by
  decide +kernel

private theorem partP538k20h20_50 : entry false policyP538k20h20 20 20 125945 100004 5 1019900 250000 500000 = true := by
  decide +kernel

private theorem chainP538k20h20_51 : ChainAt false policyP538k20h20 20 20 100004 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 100004) < 250000)

private theorem chainP538k20h20_49 : ChainAt false policyP538k20h20 20 20 142421 250000 500000 :=
  ChainAt.cons partP538k20h20_49 (ChainAt.cons partP538k20h20_50 (chainP538k20h20_51))

private theorem chainP538k20h20_6 : ChainAt false policyP538k20h20 20 20 222723 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP538k20h20_7 (ChainAt.cons partP538k20h20_8 (ChainAt.cons partP538k20h20_9 (chainP538k20h20_10)))) (ChainAt.cons partP538k20h20_43 (ChainAt.cons partP538k20h20_44 (ChainAt.cons partP538k20h20_45 (ChainAt.cons partP538k20h20_46 (ChainAt.cons partP538k20h20_47 (ChainAt.cons partP538k20h20_48 (chainP538k20h20_49)))))))

private theorem partP538k20h20_52 : entry false policyP538k20h20 20 20 254000 216724 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP538k20h20_53 : entry false policyP538k20h20 20 20 216724 175276 5 1688803 500000 1000000 = true := by
  decide +kernel

private theorem chainP538k20h20_54 : ChainAt false policyP538k20h20 20 20 175276 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 175276) < 500000)

private theorem chainP538k20h20_0 : ChainAt false policyP538k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP538k20h20_1 (ChainAt.cons partP538k20h20_2 (ChainAt.cons partP538k20h20_3 (ChainAt.cons partP538k20h20_4 (ChainAt.cons partP538k20h20_5 (chainP538k20h20_6)))))) (ChainAt.cons partP538k20h20_52 (ChainAt.cons partP538k20h20_53 (chainP538k20h20_54)))

private theorem coverP538k20h20 : Covers false policyP538k20h20 20 20 :=
  chainP538k20h20_0

theorem rangeP538k20h20 : Section false 538 574 20 20 :=
  section_of (N:=538) (M:=574) (k:=20) (H:=20) (p:=12463) (u:=100613) (P:=38753) coverP538k20h20 tollP538k20h20 gainP538k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
