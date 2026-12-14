module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 450 to 474, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL450k20h20 : Mid.Policy := ⟨450, 474, 36, 20, 14684, 109845, false⟩

private theorem gainL450k20h20 : WorstPoint.Gram.checkGain true 19 46662 450 25 = true := by
  decide +kernel

private theorem tollL450k20h20 : WorstPoint.crestToll policyL450k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL450k20h20_1 : entry false policyL450k20h20 20 20 254000 239161 5 1000 0 500000 = true := by
  decide +kernel

private theorem partL450k20h20_2 : entry false policyL450k20h20 20 20 239161 235681 5 1961164 0 500000 = true := by
  decide +kernel

private theorem partL450k20h20_5 : entry false policyL450k20h20 20 20 235681 233612 5 73718020596 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_6 : entry false policyL450k20h20 20 20 233612 230555 5 80110018446 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_7 : entry false policyL450k20h20 20 20 230555 226657 5 89582015226 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_8 : entry false policyL450k20h20 20 20 226657 219095 5 101712011052 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_9 : entry false policyL450k20h20 20 20 219095 210875 5 125406002708 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_10 : entry false policyL450k20h20 20 20 210875 201223 5 151415993260 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_11 : entry false policyL450k20h20 20 20 201223 189831 5 182305981620 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_12 : entry false policyL450k20h20 20 20 189831 176443 5 219263967046 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_13 : entry false policyL450k20h20 20 20 176443 157869 5 263423948628 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_14 : entry false policyL450k20h20 20 20 157869 134366 5 326071920380 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_15 : entry false policyL450k20h20 20 20 134366 108104 5 407829879068 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_16 : entry false policyL450k20h20 20 20 108104 71993 5 502839823006 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_17 : entry false policyL450k20h20 20 20 71993 31832 5 1078262 0 125000 = true := by
  decide +kernel

private theorem partL450k20h20_18 : entry false policyL450k20h20 20 20 31832 0 3 718662 0 125000 = true := by
  decide +kernel

private theorem chainL450k20h20_13 : ChainAt false policyL450k20h20 20 20 176443 0 125000 :=
  ChainAt.cons partL450k20h20_13 (ChainAt.cons partL450k20h20_14 (ChainAt.cons partL450k20h20_15 (ChainAt.cons partL450k20h20_16 (ChainAt.cons partL450k20h20_17 (ChainAt.endAt partL450k20h20_18)))))

private theorem partL450k20h20_19 : entry false policyL450k20h20 20 20 235681 228811 5 1938270 125000 250000 = true := by
  decide +kernel

private theorem partL450k20h20_20 : entry false policyL450k20h20 20 20 228811 216418 5 1905296 125000 250000 = true := by
  decide +kernel

private theorem partL450k20h20_21 : entry false policyL450k20h20 20 20 216418 203687 5 1844086 125000 250000 = true := by
  decide +kernel

private theorem partL450k20h20_22 : entry false policyL450k20h20 20 20 203687 189693 5 1778646 125000 250000 = true := by
  decide +kernel

private theorem partL450k20h20_23 : entry false policyL450k20h20 20 20 189693 171280 5 1703306 125000 250000 = true := by
  decide +kernel

private theorem partL450k20h20_24 : entry false policyL450k20h20 20 20 171280 148289 5 1597752 125000 250000 = true := by
  decide +kernel

private theorem partL450k20h20_25 : entry false policyL450k20h20 20 20 148289 118767 5 1452968 125000 250000 = true := by
  decide +kernel

private theorem partL450k20h20_26 : entry false policyL450k20h20 20 20 118767 84162 5 1236210 125000 250000 = true := by
  decide +kernel

private theorem partL450k20h20_27 : entry false policyL450k20h20 20 20 84162 39121 5 894604 125000 250000 = true := by
  decide +kernel

private theorem chainL450k20h20_28 : ChainAt false policyL450k20h20 20 20 39121 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 39121) < 125000)

private theorem chainL450k20h20_27 : ChainAt false policyL450k20h20 20 20 84162 125000 250000 :=
  ChainAt.cons partL450k20h20_27 (chainL450k20h20_28)

private theorem chainL450k20h20_4 : ChainAt false policyL450k20h20 20 20 235681 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL450k20h20_5 (ChainAt.cons partL450k20h20_6 (ChainAt.cons partL450k20h20_7 (ChainAt.cons partL450k20h20_8 (ChainAt.cons partL450k20h20_9 (ChainAt.cons partL450k20h20_10 (ChainAt.cons partL450k20h20_11 (ChainAt.cons partL450k20h20_12 (chainL450k20h20_13))))))))) (ChainAt.cons partL450k20h20_19 (ChainAt.cons partL450k20h20_20 (ChainAt.cons partL450k20h20_21 (ChainAt.cons partL450k20h20_22 (ChainAt.cons partL450k20h20_23 (ChainAt.cons partL450k20h20_24 (ChainAt.cons partL450k20h20_25 (ChainAt.cons partL450k20h20_26 (chainL450k20h20_27)))))))))

private theorem partL450k20h20_29 : entry false policyL450k20h20 20 20 235681 214259 5 1926584 250000 500000 = true := by
  decide +kernel

private theorem partL450k20h20_30 : entry false policyL450k20h20 20 20 214259 202772 5 1800432 250000 500000 = true := by
  decide +kernel

private theorem partL450k20h20_31 : entry false policyL450k20h20 20 20 202772 189241 5 1727438 250000 500000 = true := by
  decide +kernel

private theorem partL450k20h20_32 : entry false policyL450k20h20 20 20 189241 177869 5 1635424 250000 500000 = true := by
  decide +kernel

private theorem partL450k20h20_33 : entry false policyL450k20h20 20 20 177869 157781 5 1551856 250000 500000 = true := by
  decide +kernel

private theorem partL450k20h20_34 : entry false policyL450k20h20 20 20 157781 127534 5 1385056 250000 500000 = true := by
  decide +kernel

private theorem partL450k20h20_35 : entry false policyL450k20h20 20 20 127534 83280 5 1044022 250000 500000 = true := by
  decide +kernel

private theorem chainL450k20h20_36 : ChainAt false policyL450k20h20 20 20 83280 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 83280) < 250000)

private theorem chainL450k20h20_3 : ChainAt false policyL450k20h20 20 20 235681 0 500000 :=
  ChainAt.split (mid:=250000) (chainL450k20h20_4) (ChainAt.cons partL450k20h20_29 (ChainAt.cons partL450k20h20_30 (ChainAt.cons partL450k20h20_31 (ChainAt.cons partL450k20h20_32 (ChainAt.cons partL450k20h20_33 (ChainAt.cons partL450k20h20_34 (ChainAt.cons partL450k20h20_35 (chainL450k20h20_36))))))))

private theorem partL450k20h20_37 : entry false policyL450k20h20 20 20 254000 221405 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partL450k20h20_38 : entry false policyL450k20h20 20 20 221405 189621 5 1741534 500000 1000000 = true := by
  decide +kernel

private theorem partL450k20h20_39 : entry false policyL450k20h20 20 20 189621 134863 5 1189218 500000 1000000 = true := by
  decide +kernel

private theorem chainL450k20h20_40 : ChainAt false policyL450k20h20 20 20 134863 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 134863) < 500000)

private theorem chainL450k20h20_0 : ChainAt false policyL450k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL450k20h20_1 (ChainAt.cons partL450k20h20_2 (chainL450k20h20_3))) (ChainAt.cons partL450k20h20_37 (ChainAt.cons partL450k20h20_38 (ChainAt.cons partL450k20h20_39 (chainL450k20h20_40))))

private theorem coverL450k20h20 : Covers false policyL450k20h20 20 20 :=
  chainL450k20h20_0

theorem rangeL450k20h20 : Section 450 474 20 20 :=
  section_of (N:=450) (M:=474) (k:=20) (H:=20) (p:=14684) (u:=109845) (P:=46662) coverL450k20h20 tollL450k20h20 gainL450k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
