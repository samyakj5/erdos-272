module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k21h21 : Mid.Policy := ⟨500, 537, 37, 21, 13997, 101905, false⟩

private theorem gainW500k21h21 : WorstPoint.Gram.checkGain false 21 39365 500 38 = true := by
  decide +kernel

private theorem tollW500k21h21 : WorstPoint.crestToll policyW500k21h21 21 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k21h21_1 : entry false policyW500k21h21 21 21 254000 236844 5 1000 0 500000 = true := by
  decide +kernel

private theorem partW500k21h21_2 : entry false policyW500k21h21 21 21 236844 232031 5 1951666 0 500000 = true := by
  decide +kernel

private theorem partW500k21h21_3 : entry false policyW500k21h21 21 21 232031 230406 5 1931784 0 500000 = true := by
  decide +kernel

private theorem partW500k21h21_6 : entry false policyW500k21h21 21 21 230406 224645 5 100732025756 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_7 : entry false policyW500k21h21 21 21 224645 215020 5 118758019626 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_8 : entry false policyW500k21h21 21 21 215020 204485 5 149160008968 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_9 : entry false policyW500k21h21 21 21 204485 192708 5 182861996662 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_10 : entry false policyW500k21h21 21 21 192708 179579 5 221087982028 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_11 : entry false policyW500k21h21 21 21 179579 160746 5 264419964490 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_12 : entry false policyW500k21h21 21 21 160746 137969 5 327979936704 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_13 : entry false policyW500k21h21 21 21 137969 112400 5 407235898002 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_14 : entry false policyW500k21h21 21 21 112400 79099 5 499657845702 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_15 : entry false policyW500k21h21 21 21 79099 43303 5 1129982 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_16 : entry false policyW500k21h21 21 21 43303 25 5 837376 0 125000 = true := by
  decide +kernel

private theorem partW500k21h21_17 : entry false policyW500k21h21 21 21 25 0 2 25002 0 125000 = true := by
  decide +kernel

private theorem chainW500k21h21_13 : ChainAt false policyW500k21h21 21 21 137969 0 125000 :=
  ChainAt.cons partW500k21h21_13 (ChainAt.cons partW500k21h21_14 (ChainAt.cons partW500k21h21_15 (ChainAt.cons partW500k21h21_16 (ChainAt.endAt partW500k21h21_17))))

private theorem partW500k21h21_18 : entry false policyW500k21h21 21 21 230406 216965 5 1913010 125000 250000 = true := by
  decide +kernel

private theorem partW500k21h21_19 : entry false policyW500k21h21 21 21 216965 203013 5 1846836 125000 250000 = true := by
  decide +kernel

private theorem partW500k21h21_20 : entry false policyW500k21h21 21 21 203013 187735 5 1775102 125000 250000 = true := by
  decide +kernel

private theorem partW500k21h21_21 : entry false policyW500k21h21 21 21 187735 168634 5 1692450 125000 250000 = true := by
  decide +kernel

private theorem partW500k21h21_22 : entry false policyW500k21h21 21 21 168634 145146 5 1581894 125000 250000 = true := by
  decide +kernel

private theorem partW500k21h21_23 : entry false policyW500k21h21 21 21 145146 115766 5 1431792 125000 250000 = true := by
  decide +kernel

private theorem partW500k21h21_24 : entry false policyW500k21h21 21 21 115766 82779 5 1211430 125000 250000 = true := by
  decide +kernel

private theorem partW500k21h21_25 : entry false policyW500k21h21 21 21 82779 40914 5 877066 125000 250000 = true := by
  decide +kernel

private theorem chainW500k21h21_26 : ChainAt false policyW500k21h21 21 21 40914 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 40914) < 125000)

private theorem chainW500k21h21_25 : ChainAt false policyW500k21h21 21 21 82779 125000 250000 :=
  ChainAt.cons partW500k21h21_25 (chainW500k21h21_26)

private theorem chainW500k21h21_5 : ChainAt false policyW500k21h21 21 21 230406 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW500k21h21_6 (ChainAt.cons partW500k21h21_7 (ChainAt.cons partW500k21h21_8 (ChainAt.cons partW500k21h21_9 (ChainAt.cons partW500k21h21_10 (ChainAt.cons partW500k21h21_11 (ChainAt.cons partW500k21h21_12 (chainW500k21h21_13)))))))) (ChainAt.cons partW500k21h21_18 (ChainAt.cons partW500k21h21_19 (ChainAt.cons partW500k21h21_20 (ChainAt.cons partW500k21h21_21 (ChainAt.cons partW500k21h21_22 (ChainAt.cons partW500k21h21_23 (ChainAt.cons partW500k21h21_24 (chainW500k21h21_25))))))))

private theorem partW500k21h21_27 : entry false policyW500k21h21 21 21 230406 207570 5 1896582 250000 500000 = true := by
  decide +kernel

private theorem partW500k21h21_28 : entry false policyW500k21h21 21 21 207570 192544 5 1758444 250000 500000 = true := by
  decide +kernel

private theorem partW500k21h21_29 : entry false policyW500k21h21 21 21 192544 180350 5 1658562 250000 500000 = true := by
  decide +kernel

private theorem partW500k21h21_30 : entry false policyW500k21h21 21 21 180350 163991 5 1570646 250000 500000 = true := by
  decide +kernel

private theorem partW500k21h21_31 : entry false policyW500k21h21 21 21 163991 136974 5 1439804 250000 500000 = true := by
  decide +kernel

private theorem partW500k21h21_32 : entry false policyW500k21h21 21 21 136974 99388 5 1169518 250000 500000 = true := by
  decide +kernel

private theorem chainW500k21h21_33 : ChainAt false policyW500k21h21 21 21 99388 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 99388) < 250000)

private theorem chainW500k21h21_4 : ChainAt false policyW500k21h21 21 21 230406 0 500000 :=
  ChainAt.split (mid:=250000) (chainW500k21h21_5) (ChainAt.cons partW500k21h21_27 (ChainAt.cons partW500k21h21_28 (ChainAt.cons partW500k21h21_29 (ChainAt.cons partW500k21h21_30 (ChainAt.cons partW500k21h21_31 (ChainAt.cons partW500k21h21_32 (chainW500k21h21_33)))))))

private theorem partW500k21h21_34 : entry false policyW500k21h21 21 21 254000 220530 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partW500k21h21_35 : entry false policyW500k21h21 21 21 220530 185047 5 1731968 500000 1000000 = true := by
  decide +kernel

private theorem chainW500k21h21_36 : ChainAt false policyW500k21h21 21 21 185047 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 185047) < 500000)

private theorem chainW500k21h21_0 : ChainAt false policyW500k21h21 21 21 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW500k21h21_1 (ChainAt.cons partW500k21h21_2 (ChainAt.cons partW500k21h21_3 (chainW500k21h21_4)))) (ChainAt.cons partW500k21h21_34 (ChainAt.cons partW500k21h21_35 (chainW500k21h21_36)))

private theorem coverW500k21h21 : Covers false policyW500k21h21 21 21 :=
  chainW500k21h21_0

theorem rangeW500k21h21 : Section false 500 537 21 21 :=
  section_of (N:=500) (M:=537) (k:=21) (H:=21) (p:=13997) (u:=101905) (P:=39365) coverW500k21h21 tollW500k21h21 gainW500k21h21
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
