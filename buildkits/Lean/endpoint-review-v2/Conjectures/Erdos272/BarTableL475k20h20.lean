module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 475 to 499, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL475k20h20 : Mid.Policy := ⟨475, 499, 36, 20, 13895, 108687, false⟩

private theorem gainL475k20h20 : WorstPoint.Gram.checkGain true 19 46735 475 25 = true := by
  decide +kernel

private theorem tollL475k20h20 : WorstPoint.crestToll policyL475k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL475k20h20_1 : entry false policyL475k20h20 20 20 254000 242331 5 1000 0 500000 = true := by
  decide +kernel

private theorem partL475k20h20_2 : entry false policyL475k20h20 20 20 242331 240159 5 1974086 0 500000 = true := by
  decide +kernel

private theorem partL475k20h20_4 : entry false policyL475k20h20 20 20 240159 237239 5 1965243 0 250000 = true := by
  decide +kernel

private theorem partL475k20h20_6 : entry false policyL475k20h20 20 20 237239 228897 5 1953289 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_7 : entry false policyL475k20h20 20 20 228897 225004 5 1918729 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_8 : entry false policyL475k20h20 20 20 225004 219891 5 1902385 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_9 : entry false policyL475k20h20 20 20 219891 214845 5 135340016040 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_10 : entry false policyL475k20h20 20 20 214845 208611 5 151338010392 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_11 : entry false policyL475k20h20 20 20 208611 202150 5 171244003202 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_12 : entry false policyL475k20h20 20 20 202150 194565 5 192041995484 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_13 : entry false policyL475k20h20 20 20 194565 185440 5 216685986066 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_14 : entry false policyL475k20h20 20 20 185440 173011 5 246665974174 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_15 : entry false policyL475k20h20 20 20 173011 156663 5 288107956890 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_16 : entry false policyL475k20h20 20 20 156663 135902 5 343743931970 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_17 : entry false policyL475k20h20 20 20 135902 111963 5 416377895972 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_18 : entry false policyL475k20h20 20 20 111963 79266 5 503157846592 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_19 : entry false policyL475k20h20 20 20 79266 42416 5 1131170 0 125000 = true := by
  decide +kernel

private theorem partL475k20h20_20 : entry false policyL475k20h20 20 20 42416 0 4 828806 0 125000 = true := by
  decide +kernel

private theorem chainL475k20h20_13 : ChainAt false policyL475k20h20 20 20 194565 0 125000 :=
  ChainAt.cons partL475k20h20_13 (ChainAt.cons partL475k20h20_14 (ChainAt.cons partL475k20h20_15 (ChainAt.cons partL475k20h20_16 (ChainAt.cons partL475k20h20_17 (ChainAt.cons partL475k20h20_18 (ChainAt.cons partL475k20h20_19 (ChainAt.endAt partL475k20h20_20)))))))

private theorem partL475k20h20_21 : entry false policyL475k20h20 20 20 237239 226317 5 1945659 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_22 : entry false policyL475k20h20 20 20 226317 215783 5 1893163 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_23 : entry false policyL475k20h20 20 20 215783 206208 5 1840884 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_24 : entry false policyL475k20h20 20 20 206208 195595 5 1791824 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_25 : entry false policyL475k20h20 20 20 195595 181436 5 1735548 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_26 : entry false policyL475k20h20 20 20 181436 163492 5 1656956 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_27 : entry false policyL475k20h20 20 20 163492 142690 5 1550520 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_28 : entry false policyL475k20h20 20 20 142690 115145 5 1414976 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_29 : entry false policyL475k20h20 20 20 115145 82449 5 1206222 125000 250000 = true := by
  decide +kernel

private theorem partL475k20h20_30 : entry false policyL475k20h20 20 20 82449 39266 5 872806 125000 250000 = true := by
  decide +kernel

private theorem chainL475k20h20_31 : ChainAt false policyL475k20h20 20 20 39266 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 39266) < 125000)

private theorem chainL475k20h20_28 : ChainAt false policyL475k20h20 20 20 142690 125000 250000 :=
  ChainAt.cons partL475k20h20_28 (ChainAt.cons partL475k20h20_29 (ChainAt.cons partL475k20h20_30 (chainL475k20h20_31)))

private theorem chainL475k20h20_5 : ChainAt false policyL475k20h20 20 20 237239 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL475k20h20_6 (ChainAt.cons partL475k20h20_7 (ChainAt.cons partL475k20h20_8 (ChainAt.cons partL475k20h20_9 (ChainAt.cons partL475k20h20_10 (ChainAt.cons partL475k20h20_11 (ChainAt.cons partL475k20h20_12 (chainL475k20h20_13)))))))) (ChainAt.cons partL475k20h20_21 (ChainAt.cons partL475k20h20_22 (ChainAt.cons partL475k20h20_23 (ChainAt.cons partL475k20h20_24 (ChainAt.cons partL475k20h20_25 (ChainAt.cons partL475k20h20_26 (ChainAt.cons partL475k20h20_27 (chainL475k20h20_28))))))))

private theorem partL475k20h20_32 : entry false policyL475k20h20 20 20 240159 219621 5 1951564 250000 500000 = true := by
  decide +kernel

private theorem partL475k20h20_33 : entry false policyL475k20h20 20 20 219621 209054 5 1833134 250000 500000 = true := by
  decide +kernel

private theorem partL475k20h20_34 : entry false policyL475k20h20 20 20 209054 202186 5 1767880 250000 500000 = true := by
  decide +kernel

private theorem partL475k20h20_35 : entry false policyL475k20h20 20 20 202186 192629 5 1723596 250000 500000 = true := by
  decide +kernel

private theorem partL475k20h20_36 : entry false policyL475k20h20 20 20 192629 184303 5 1659152 250000 500000 = true := by
  decide +kernel

private theorem partL475k20h20_37 : entry false policyL475k20h20 20 20 184303 172916 5 1599920 250000 500000 = true := by
  decide +kernel

private theorem partL475k20h20_38 : entry false policyL475k20h20 20 20 172916 152762 5 1513294 250000 500000 = true := by
  decide +kernel

private theorem partL475k20h20_39 : entry false policyL475k20h20 20 20 152762 123872 5 1338182 250000 500000 = true := by
  decide +kernel

private theorem partL475k20h20_40 : entry false policyL475k20h20 20 20 123872 80544 5 986614 250000 500000 = true := by
  decide +kernel

private theorem chainL475k20h20_41 : ChainAt false policyL475k20h20 20 20 80544 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 80544) < 250000)

private theorem chainL475k20h20_3 : ChainAt false policyL475k20h20 20 20 240159 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL475k20h20_4 (chainL475k20h20_5)) (ChainAt.cons partL475k20h20_32 (ChainAt.cons partL475k20h20_33 (ChainAt.cons partL475k20h20_34 (ChainAt.cons partL475k20h20_35 (ChainAt.cons partL475k20h20_36 (ChainAt.cons partL475k20h20_37 (ChainAt.cons partL475k20h20_38 (ChainAt.cons partL475k20h20_39 (ChainAt.cons partL475k20h20_40 (chainL475k20h20_41))))))))))

private theorem partL475k20h20_42 : entry false policyL475k20h20 20 20 254000 225196 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partL475k20h20_43 : entry false policyL475k20h20 20 20 225196 197255 5 1781620 500000 1000000 = true := by
  decide +kernel

private theorem partL475k20h20_44 : entry false policyL475k20h20 20 20 197255 153494 5 1400070 500000 1000000 = true := by
  decide +kernel

private theorem chainL475k20h20_45 : ChainAt false policyL475k20h20 20 20 153494 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 153494) < 500000)

private theorem chainL475k20h20_0 : ChainAt false policyL475k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL475k20h20_1 (ChainAt.cons partL475k20h20_2 (chainL475k20h20_3))) (ChainAt.cons partL475k20h20_42 (ChainAt.cons partL475k20h20_43 (ChainAt.cons partL475k20h20_44 (chainL475k20h20_45))))

private theorem coverL475k20h20 : Covers false policyL475k20h20 20 20 :=
  chainL475k20h20_0

theorem rangeL475k20h20 : Section 475 499 20 20 :=
  section_of (N:=475) (M:=499) (k:=20) (H:=20) (p:=13895) (u:=108687) (P:=46735) coverL475k20h20 tollL475k20h20 gainL475k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
