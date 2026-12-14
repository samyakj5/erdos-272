module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k20h20 : Mid.Policy := ⟨450, 499, 36, 20, 15816, 108110, false⟩

private theorem gainS450k20h20 : WorstPoint.Gram.checkGain true 20 49332 450 50 = true := by
  decide +kernel

private theorem tollS450k20h20 : WorstPoint.crestToll policyS450k20h20 21 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k20h20_1 : entry true policyS450k20h20 20 20 254000 235246 5 1000 0 500000 = true := by
  decide +kernel

private theorem partS450k20h20_2 : entry true policyS450k20h20 20 20 235246 229900 5 1945088 0 500000 = true := by
  decide +kernel

private theorem partS450k20h20_3 : entry true policyS450k20h20 20 20 229900 228075 5 1922916 0 500000 = true := by
  decide +kernel

private theorem partS450k20h20_6 : entry true policyS450k20h20 20 20 228075 219442 5 79729995016 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_7 : entry true policyS450k20h20 20 20 219442 206920 5 106565985350 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_8 : entry true policyS450k20h20 20 20 206920 192914 5 145999970538 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_9 : entry true policyS450k20h20 20 20 192914 176805 5 190849952728 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_10 : entry true policyS450k20h20 20 20 176805 154739 5 243461930388 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_11 : entry true policyS450k20h20 20 20 154739 128457 5 317439895914 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_12 : entry true policyS450k20h20 20 20 128457 98960 5 408711847346 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_13 : entry true policyS450k20h20 20 20 98960 60699 5 515757779074 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_14 : entry true policyS450k20h20 20 20 60699 18832 5 990488 0 125000 = true := by
  decide +kernel

private theorem partS450k20h20_15 : entry true policyS450k20h20 20 20 18832 0 2 553920 0 125000 = true := by
  decide +kernel

private theorem chainS450k20h20_13 : ChainAt true policyS450k20h20 20 20 98960 0 125000 :=
  ChainAt.cons partS450k20h20_13 (ChainAt.cons partS450k20h20_14 (ChainAt.endAt partS450k20h20_15))

private theorem partS450k20h20_16 : entry true policyS450k20h20 20 20 228075 211733 5 1901726 125000 250000 = true := by
  decide +kernel

private theorem partS450k20h20_17 : entry true policyS450k20h20 20 20 211733 194125 5 1820322 125000 250000 = true := by
  decide +kernel

private theorem partS450k20h20_18 : entry true policyS450k20h20 20 20 194125 172222 5 1727584 125000 250000 = true := by
  decide +kernel

private theorem partS450k20h20_19 : entry true policyS450k20h20 20 20 172222 146324 5 1603352 125000 250000 = true := by
  decide +kernel

private theorem partS450k20h20_20 : entry true policyS450k20h20 20 20 146324 113235 5 1439772 125000 250000 = true := by
  decide +kernel

private theorem partS450k20h20_21 : entry true policyS450k20h20 20 20 113235 75001 5 1190020 125000 250000 = true := by
  decide +kernel

private theorem partS450k20h20_22 : entry true policyS450k20h20 20 20 75001 25384 5 767364 125000 250000 = true := by
  decide +kernel

private theorem chainS450k20h20_23 : ChainAt true policyS450k20h20 20 20 25384 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 25384) < 125000)

private theorem chainS450k20h20_5 : ChainAt true policyS450k20h20 20 20 228075 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k20h20_6 (ChainAt.cons partS450k20h20_7 (ChainAt.cons partS450k20h20_8 (ChainAt.cons partS450k20h20_9 (ChainAt.cons partS450k20h20_10 (ChainAt.cons partS450k20h20_11 (ChainAt.cons partS450k20h20_12 (chainS450k20h20_13)))))))) (ChainAt.cons partS450k20h20_16 (ChainAt.cons partS450k20h20_17 (ChainAt.cons partS450k20h20_18 (ChainAt.cons partS450k20h20_19 (ChainAt.cons partS450k20h20_20 (ChainAt.cons partS450k20h20_21 (ChainAt.cons partS450k20h20_22 (chainS450k20h20_23))))))))

private theorem partS450k20h20_24 : entry true policyS450k20h20 20 20 228075 204201 5 1883116 250000 500000 = true := by
  decide +kernel

private theorem partS450k20h20_25 : entry true policyS450k20h20 20 20 204201 191760 5 1736754 250000 500000 = true := by
  decide +kernel

private theorem partS450k20h20_26 : entry true policyS450k20h20 20 20 191760 176535 5 1653112 250000 500000 = true := by
  decide +kernel

private theorem partS450k20h20_27 : entry true policyS450k20h20 20 20 176535 151623 5 1541610 250000 500000 = true := by
  decide +kernel

private theorem partS450k20h20_28 : entry true policyS450k20h20 20 20 151623 115541 5 1327174 250000 500000 = true := by
  decide +kernel

private theorem partS450k20h20_29 : entry true policyS450k20h20 20 20 115541 61413 5 819096 250000 500000 = true := by
  decide +kernel

private theorem chainS450k20h20_30 : ChainAt true policyS450k20h20 20 20 61413 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 61413) < 250000)

private theorem chainS450k20h20_4 : ChainAt true policyS450k20h20 20 20 228075 0 500000 :=
  ChainAt.split (mid:=250000) (chainS450k20h20_5) (ChainAt.cons partS450k20h20_24 (ChainAt.cons partS450k20h20_25 (ChainAt.cons partS450k20h20_26 (ChainAt.cons partS450k20h20_27 (ChainAt.cons partS450k20h20_28 (ChainAt.cons partS450k20h20_29 (chainS450k20h20_30)))))))

private theorem partS450k20h20_31 : entry true policyS450k20h20 20 20 254000 218573 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partS450k20h20_32 : entry true policyS450k20h20 20 20 218573 178556 5 1710102 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k20h20_33 : ChainAt true policyS450k20h20 20 20 178556 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 178556) < 500000)

private theorem chainS450k20h20_0 : ChainAt true policyS450k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k20h20_1 (ChainAt.cons partS450k20h20_2 (ChainAt.cons partS450k20h20_3 (chainS450k20h20_4)))) (ChainAt.cons partS450k20h20_31 (ChainAt.cons partS450k20h20_32 (chainS450k20h20_33)))

private theorem coverS450k20h20 : Covers true policyS450k20h20 20 20 :=
  chainS450k20h20_0

theorem rangeS450k20h20 : Section true 450 499 20 20 :=
  section_of (N:=450) (M:=499) (k:=20) (H:=20) (p:=15816) (u:=108110) (P:=49332) coverS450k20h20 tollS450k20h20 gainS450k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
