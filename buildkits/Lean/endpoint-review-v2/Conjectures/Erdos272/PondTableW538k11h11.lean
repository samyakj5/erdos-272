module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW538k11h11 : Mid.Policy := ⟨538, 574, 37, 11, 8427, 92641, false⟩

private theorem gainW538k11h11 : WorstPoint.Gram.checkGain false 11 20448 538 37 = true := by
  decide +kernel

private theorem tollW538k11h11 : WorstPoint.crestToll policyW538k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW538k11h11_0 : entry false policyW538k11h11 11 11 254000 239970 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_1 : entry false policyW538k11h11 11 11 239970 224509 2 1964471 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_2 : entry false policyW538k11h11 11 11 224509 210973 2 1900297 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_3 : entry false policyW538k11h11 11 11 210973 200596 2 1842273 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_4 : entry false policyW538k11h11 11 11 200596 193182 2 1796519 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_5 : entry false policyW538k11h11 11 11 193182 188177 2 1763101 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_6 : entry false policyW538k11h11 11 11 188177 184305 2 1740177 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_7 : entry false policyW538k11h11 11 11 184305 177536 2 1722233 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_8 : entry false policyW538k11h11 11 11 177536 172096 2 1690403 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_9 : entry false policyW538k11h11 11 11 172096 167506 2 1664381 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_10 : entry false policyW538k11h11 11 11 167506 163171 2 1642101 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_11 : entry false policyW538k11h11 11 11 163171 159822 2 1620779 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_12 : entry false policyW538k11h11 11 11 159822 157209 2 1604111 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_13 : entry false policyW538k11h11 11 11 157209 154934 2 1590985 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_14 : entry false policyW538k11h11 11 11 154934 152610 2 1579469 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_15 : entry false policyW538k11h11 11 11 152610 150415 2 1567615 0 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_17 : entry false policyW538k11h11 11 11 150415 136419 2 1556337 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_18 : entry false policyW538k11h11 11 11 136419 126217 2 1482399 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_19 : entry false policyW538k11h11 11 11 126217 119796 2 1426083 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_20 : entry false policyW538k11h11 11 11 119796 105389 2 1389465 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_21 : entry false policyW538k11h11 11 11 105389 93661 2 1303549 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_22 : entry false policyW538k11h11 11 11 93661 86781 2 1229165 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_23 : entry false policyW538k11h11 11 11 86781 83085 2 1183347 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_24 : entry false policyW538k11h11 11 11 83085 79629 3 1157981 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_25 : entry false policyW538k11h11 11 11 79629 76051 3 1133747 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_26 : entry false policyW538k11h11 11 11 76051 71705 3 1108095 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_27 : entry false policyW538k11h11 11 11 71705 65957 3 1076113 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_28 : entry false policyW538k11h11 11 11 65957 60087 3 1032285 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_29 : entry false policyW538k11h11 11 11 60087 53696 3 985507 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_30 : entry false policyW538k11h11 11 11 53696 47397 3 931897 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_31 : entry false policyW538k11h11 11 11 47397 41298 3 875837 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_32 : entry false policyW538k11h11 11 11 41298 35671 3 817879 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_33 : entry false policyW538k11h11 11 11 35671 30712 3 760473 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_34 : entry false policyW538k11h11 11 11 30712 26244 3 705995 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_35 : entry false policyW538k11h11 11 11 26244 22193 3 653003 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_36 : entry false policyW538k11h11 11 11 22193 18503 3 600895 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_37 : entry false policyW538k11h11 11 11 18503 15221 3 549105 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_38 : entry false policyW538k11h11 11 11 15221 12581 3 498495 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_39 : entry false policyW538k11h11 11 11 12581 10597 3 453663 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_40 : entry false policyW538k11h11 11 11 10597 8532 4 416769 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_41 : entry false policyW538k11h11 11 11 8532 4995 4 374477 0 184429 = true := by
  decide +kernel

private theorem partW538k11h11_42 : entry false policyW538k11h11 11 11 4995 0 2 287702 0 184429 = true := by
  decide +kernel

private theorem chainW538k11h11_41 : ChainAt false policyW538k11h11 11 11 8532 0 184429 :=
  ChainAt.cons partW538k11h11_41 (ChainAt.endAt partW538k11h11_42)

private theorem chainW538k11h11_27 : ChainAt false policyW538k11h11 11 11 71705 0 184429 :=
  ChainAt.cons partW538k11h11_27 (ChainAt.cons partW538k11h11_28 (ChainAt.cons partW538k11h11_29 (ChainAt.cons partW538k11h11_30 (ChainAt.cons partW538k11h11_31 (ChainAt.cons partW538k11h11_32 (ChainAt.cons partW538k11h11_33 (ChainAt.cons partW538k11h11_34 (ChainAt.cons partW538k11h11_35 (ChainAt.cons partW538k11h11_36 (ChainAt.cons partW538k11h11_37 (ChainAt.cons partW538k11h11_38 (ChainAt.cons partW538k11h11_39 (ChainAt.cons partW538k11h11_40 (chainW538k11h11_41))))))))))))))

private theorem partW538k11h11_43 : entry false policyW538k11h11 11 11 150415 122780 2 1406945 184429 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_44 : entry false policyW538k11h11 11 11 122780 96966 2 1164495 184429 1000000 = true := by
  decide +kernel

private theorem partW538k11h11_45 : entry false policyW538k11h11 11 11 96966 64684 3 834381 184429 1000000 = true := by
  decide +kernel

private theorem chainW538k11h11_46 : ChainAt false policyW538k11h11 11 11 64684 184429 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 64684) < 184429)

private theorem chainW538k11h11_16 : ChainAt false policyW538k11h11 11 11 150415 0 1000000 :=
  ChainAt.split (mid:=184429) (ChainAt.cons partW538k11h11_17 (ChainAt.cons partW538k11h11_18 (ChainAt.cons partW538k11h11_19 (ChainAt.cons partW538k11h11_20 (ChainAt.cons partW538k11h11_21 (ChainAt.cons partW538k11h11_22 (ChainAt.cons partW538k11h11_23 (ChainAt.cons partW538k11h11_24 (ChainAt.cons partW538k11h11_25 (ChainAt.cons partW538k11h11_26 (chainW538k11h11_27))))))))))) (ChainAt.cons partW538k11h11_43 (ChainAt.cons partW538k11h11_44 (ChainAt.cons partW538k11h11_45 (chainW538k11h11_46))))

private theorem chainW538k11h11_13 : ChainAt false policyW538k11h11 11 11 157209 0 1000000 :=
  ChainAt.cons partW538k11h11_13 (ChainAt.cons partW538k11h11_14 (ChainAt.cons partW538k11h11_15 (chainW538k11h11_16)))

private theorem coverW538k11h11 : Covers false policyW538k11h11 11 11 :=
  ChainAt.cons partW538k11h11_0 (ChainAt.cons partW538k11h11_1 (ChainAt.cons partW538k11h11_2 (ChainAt.cons partW538k11h11_3 (ChainAt.cons partW538k11h11_4 (ChainAt.cons partW538k11h11_5 (ChainAt.cons partW538k11h11_6 (ChainAt.cons partW538k11h11_7 (ChainAt.cons partW538k11h11_8 (ChainAt.cons partW538k11h11_9 (ChainAt.cons partW538k11h11_10 (ChainAt.cons partW538k11h11_11 (ChainAt.cons partW538k11h11_12 (chainW538k11h11_13)))))))))))))

theorem rangeW538k11h11 : Section false 538 574 11 11 :=
  section_of (N:=538) (M:=574) (k:=11) (H:=11) (p:=8427) (u:=92641) (P:=20448) coverW538k11h11 tollW538k11h11 gainW538k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
