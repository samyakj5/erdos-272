module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k22h23 : Mid.Policy := ⟨450, 499, 36, 22, 16556, 102609, false⟩

private theorem gainW450k22h23 : WorstPoint.Gram.checkGain false 22 38352 450 50 = true := by
  decide +kernel

private theorem tollW450k22h23 : WorstPoint.crestToll policyW450k22h23 23 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k22h23_0 : entry false policyW450k22h23 22 23 254000 244604 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_1 : entry false policyW450k22h23 22 23 244604 237381 5 1983300 0 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_2 : entry false policyW450k22h23 22 23 237381 230961 5 1953872 0 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_3 : entry false policyW450k22h23 22 23 230961 225625 5 1927338 0 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_4 : entry false policyW450k22h23 22 23 225625 219189 5 1905002 0 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_5 : entry false policyW450k22h23 22 23 219189 215172 5 1877706 0 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_6 : entry false policyW450k22h23 22 23 215172 212455 5 1860466 0 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_7 : entry false policyW450k22h23 22 23 212455 210624 5 1848714 0 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_9 : entry false policyW450k22h23 22 23 210624 196756 5 122609963360 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_10 : entry false policyW450k22h23 22 23 196756 184363 5 166597945884 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_11 : entry false policyW450k22h23 22 23 184363 168032 5 206573929074 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_12 : entry false policyW450k22h23 22 23 168032 152402 5 260267904936 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_13 : entry false policyW450k22h23 22 23 152402 136654 5 312801879348 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_14 : entry false policyW450k22h23 22 23 136654 123301 5 366947850616 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_15 : entry false policyW450k22h23 22 23 123301 101438 5 1409570 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_16 : entry false policyW450k22h23 22 23 101438 67452 5 1278974 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_17 : entry false policyW450k22h23 22 23 67452 26746 5 1043862 0 301566 = true := by
  decide +kernel

private theorem partW450k22h23_18 : entry false policyW450k22h23 22 23 26746 0 2 659170 0 301566 = true := by
  decide +kernel

private theorem chainW450k22h23_13 : ChainAt false policyW450k22h23 22 23 152402 0 301566 :=
  ChainAt.cons partW450k22h23_13 (ChainAt.cons partW450k22h23_14 (ChainAt.cons partW450k22h23_15 (ChainAt.cons partW450k22h23_16 (ChainAt.cons partW450k22h23_17 (ChainAt.endAt partW450k22h23_18)))))

private theorem partW450k22h23_19 : entry false policyW450k22h23 22 23 210624 185624 5 1757578 301566 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_20 : entry false policyW450k22h23 22 23 185624 148426 5 1567938 301566 1000000 = true := by
  decide +kernel

private theorem partW450k22h23_21 : entry false policyW450k22h23 22 23 148426 96261 5 1179146 301566 1000000 = true := by
  decide +kernel

private theorem chainW450k22h23_22 : ChainAt false policyW450k22h23 22 23 96261 301566 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 96261) < 301566)

private theorem chainW450k22h23_8 : ChainAt false policyW450k22h23 22 23 210624 0 1000000 :=
  ChainAt.split (mid:=301566) (ChainAt.cons partW450k22h23_9 (ChainAt.cons partW450k22h23_10 (ChainAt.cons partW450k22h23_11 (ChainAt.cons partW450k22h23_12 (chainW450k22h23_13))))) (ChainAt.cons partW450k22h23_19 (ChainAt.cons partW450k22h23_20 (ChainAt.cons partW450k22h23_21 (chainW450k22h23_22))))

private theorem coverW450k22h23 : Covers false policyW450k22h23 22 23 :=
  ChainAt.cons partW450k22h23_0 (ChainAt.cons partW450k22h23_1 (ChainAt.cons partW450k22h23_2 (ChainAt.cons partW450k22h23_3 (ChainAt.cons partW450k22h23_4 (ChainAt.cons partW450k22h23_5 (ChainAt.cons partW450k22h23_6 (ChainAt.cons partW450k22h23_7 (chainW450k22h23_8))))))))

theorem rangeW450k22h23 : Section false 450 499 22 23 :=
  section_of (N:=450) (M:=499) (k:=22) (H:=23) (p:=16556) (u:=102609) (P:=38352) coverW450k22h23 tollW450k22h23 gainW450k22h23
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
