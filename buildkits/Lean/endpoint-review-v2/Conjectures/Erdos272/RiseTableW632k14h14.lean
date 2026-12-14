module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k14h14 : Mid.Policy := ⟨632, 689, 8, 5, 8778, 94709, false⟩

private theorem gainW632k14h14 : WorstPoint.Gram.checkGain false 14 29204 632 58 = true := by
  decide +kernel

private theorem tollW632k14h14 : WorstPoint.hitToll policyW632k14h14 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k14h14_0 : entry false policyW632k14h14 14 14 254000 143191 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_1 : entry false policyW632k14h14 14 14 143191 118721 3 1516825 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_2 : entry false policyW632k14h14 14 14 118721 97772 3 1381439 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_3 : entry false policyW632k14h14 14 14 97772 82392 3 1253943 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_4 : entry false policyW632k14h14 14 14 82392 71720 3 1151363 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_5 : entry false policyW632k14h14 14 14 71720 64360 3 1074425 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_6 : entry false policyW632k14h14 14 14 64360 59157 3 1017973 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_7 : entry false policyW632k14h14 14 14 59157 55667 3 976091 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_8 : entry false policyW632k14h14 14 14 55667 53217 4 946957 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_9 : entry false policyW632k14h14 14 14 53217 50778 4 925955 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_10 : entry false policyW632k14h14 14 14 50778 48431 4 904561 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_11 : entry false policyW632k14h14 14 14 48431 46147 4 883483 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_12 : entry false policyW632k14h14 14 14 46147 43968 4 862477 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_13 : entry false policyW632k14h14 14 14 43968 41785 4 841943 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_14 : entry false policyW632k14h14 14 14 41785 39680 4 820857 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_15 : entry false policyW632k14h14 14 14 39680 37551 4 799995 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_16 : entry false policyW632k14h14 14 14 37551 35361 4 778325 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_17 : entry false policyW632k14h14 14 14 35361 33205 4 755383 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_18 : entry false policyW632k14h14 14 14 33205 30921 4 732091 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_19 : entry false policyW632k14h14 14 14 30921 28507 4 706577 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_20 : entry false policyW632k14h14 14 14 28507 26028 4 678563 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_21 : entry false policyW632k14h14 14 14 26028 23496 4 648529 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_22 : entry false policyW632k14h14 14 14 23496 20795 4 616339 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_23 : entry false policyW632k14h14 14 14 20795 17945 4 580021 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_24 : entry false policyW632k14h14 14 14 17945 14944 4 539037 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_25 : entry false policyW632k14h14 14 14 14944 11135 3 492184 0 1000000 = true := by
  decide +kernel

private theorem partW632k14h14_26 : entry false policyW632k14h14 14 14 11135 0 3 425292 0 1000000 = true := by
  decide +kernel

private theorem chainW632k14h14_13 : ChainAt false policyW632k14h14 14 14 43968 0 1000000 :=
  ChainAt.cons partW632k14h14_13 (ChainAt.cons partW632k14h14_14 (ChainAt.cons partW632k14h14_15 (ChainAt.cons partW632k14h14_16 (ChainAt.cons partW632k14h14_17 (ChainAt.cons partW632k14h14_18 (ChainAt.cons partW632k14h14_19 (ChainAt.cons partW632k14h14_20 (ChainAt.cons partW632k14h14_21 (ChainAt.cons partW632k14h14_22 (ChainAt.cons partW632k14h14_23 (ChainAt.cons partW632k14h14_24 (ChainAt.cons partW632k14h14_25 (ChainAt.endAt partW632k14h14_26)))))))))))))

private theorem coverW632k14h14 : Covers false policyW632k14h14 14 14 :=
  ChainAt.cons partW632k14h14_0 (ChainAt.cons partW632k14h14_1 (ChainAt.cons partW632k14h14_2 (ChainAt.cons partW632k14h14_3 (ChainAt.cons partW632k14h14_4 (ChainAt.cons partW632k14h14_5 (ChainAt.cons partW632k14h14_6 (ChainAt.cons partW632k14h14_7 (ChainAt.cons partW632k14h14_8 (ChainAt.cons partW632k14h14_9 (ChainAt.cons partW632k14h14_10 (ChainAt.cons partW632k14h14_11 (ChainAt.cons partW632k14h14_12 (chainW632k14h14_13)))))))))))))

theorem rangeW632k14h14 : Section false 632 689 14 14 :=
  section_of (p:=8778) (u:=94709) (P:=29204) coverW632k14h14 tollW632k14h14 gainW632k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
