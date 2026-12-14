module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 807 to 812, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW807k17h17 : Mid.Policy := ⟨807, 812, 3, 2, 7646, 96225, false⟩

private theorem gainW807k17h17 : WorstPoint.Gram.checkGain false 17 38413 807 6 = true := by
  decide +kernel

private theorem tollW807k17h17 : WorstPoint.hitToll policyW807k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW807k17h17_0 : entry false policyW807k17h17 17 17 254000 121557 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_1 : entry false policyW807k17h17 17 17 121557 89292 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_2 : entry false policyW807k17h17 17 17 89292 67470 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_3 : entry false policyW807k17h17 17 17 67470 54402 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_4 : entry false policyW807k17h17 17 17 54402 46173 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_5 : entry false policyW807k17h17 17 17 46173 41152 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_6 : entry false policyW807k17h17 17 17 41152 37998 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_7 : entry false policyW807k17h17 17 17 37998 36081 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_8 : entry false policyW807k17h17 17 17 36081 34854 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_9 : entry false policyW807k17h17 17 17 34854 33983 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_10 : entry false policyW807k17h17 17 17 33983 33485 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_12 : entry false policyW807k17h17 17 17 33485 31358 4 1999 0 34689 = true := by
  decide +kernel

private theorem partW807k17h17_13 : entry false policyW807k17h17 17 17 31358 30160 5 1999 0 34689 = true := by
  decide +kernel

private theorem partW807k17h17_14 : entry false policyW807k17h17 17 17 30160 29363 5 1999 0 34689 = true := by
  decide +kernel

private theorem partW807k17h17_15 : entry false policyW807k17h17 17 17 29363 28766 5 1999 0 34689 = true := by
  decide +kernel

private theorem partW807k17h17_17 : entry false policyW807k17h17 17 17 28766 27341 5 1999 0 17344 = true := by
  decide +kernel

private theorem partW807k17h17_18 : entry false policyW807k17h17 17 17 27341 26128 5 1999 0 17344 = true := by
  decide +kernel

private theorem partW807k17h17_19 : entry false policyW807k17h17 17 17 26128 25235 5 1999 0 17344 = true := by
  decide +kernel

private theorem partW807k17h17_20 : entry false policyW807k17h17 17 17 25235 24655 5 1999 0 17344 = true := by
  decide +kernel

private theorem partW807k17h17_21 : entry false policyW807k17h17 17 17 24655 23422 4 1000 0 17344 = true := by
  decide +kernel

private theorem partW807k17h17_22 : entry false policyW807k17h17 17 17 23422 19506 4 1000 0 17344 = true := by
  decide +kernel

private theorem partW807k17h17_23 : entry false policyW807k17h17 17 17 19506 9300 4 1000 0 17344 = true := by
  decide +kernel

private theorem partW807k17h17_24 : entry false policyW807k17h17 17 17 9300 0 2 1000 0 17344 = true := by
  decide +kernel

private theorem partW807k17h17_25 : entry false policyW807k17h17 17 17 28766 27592 5 1999 17344 34689 = true := by
  decide +kernel

private theorem partW807k17h17_26 : entry false policyW807k17h17 17 17 27592 26562 5 1999 17344 34689 = true := by
  decide +kernel

private theorem partW807k17h17_27 : entry false policyW807k17h17 17 17 26562 25807 5 1999 17344 34689 = true := by
  decide +kernel

private theorem partW807k17h17_28 : entry false policyW807k17h17 17 17 25807 25264 5 1999 17344 34689 = true := by
  decide +kernel

private theorem partW807k17h17_30 : entry false policyW807k17h17 17 17 25264 24364 5 1999 17344 26016 = true := by
  decide +kernel

private theorem partW807k17h17_31 : entry false policyW807k17h17 17 17 24364 22720 4 1000 17344 26016 = true := by
  decide +kernel

private theorem partW807k17h17_32 : entry false policyW807k17h17 17 17 22720 17765 4 1000 17344 26016 = true := by
  decide +kernel

private theorem partW807k17h17_33 : entry false policyW807k17h17 17 17 17765 3678 4 1000 17344 26016 = true := by
  decide +kernel

private theorem chainW807k17h17_34 : ChainAt false policyW807k17h17 17 17 3678 17344 26016 :=
  ChainAt.close (by decide +kernel : min 26016 (Maple.exteriorCost 3678) < 17344)

private theorem partW807k17h17_35 : entry false policyW807k17h17 17 17 25264 24083 5 1999 26016 34689 = true := by
  decide +kernel

private theorem partW807k17h17_36 : entry false policyW807k17h17 17 17 24083 22069 4 1000 26016 34689 = true := by
  decide +kernel

private theorem partW807k17h17_37 : entry false policyW807k17h17 17 17 22069 16135 4 1000 26016 34689 = true := by
  decide +kernel

private theorem partW807k17h17_38 : entry false policyW807k17h17 17 17 16135 0 4 1000 26016 34689 = true := by
  decide +kernel

private theorem chainW807k17h17_29 : ChainAt false policyW807k17h17 17 17 25264 17344 34689 :=
  ChainAt.split (mid:=26016) (ChainAt.cons partW807k17h17_30 (ChainAt.cons partW807k17h17_31 (ChainAt.cons partW807k17h17_32 (ChainAt.cons partW807k17h17_33 (chainW807k17h17_34))))) (ChainAt.cons partW807k17h17_35 (ChainAt.cons partW807k17h17_36 (ChainAt.cons partW807k17h17_37 (ChainAt.endAt partW807k17h17_38))))

private theorem chainW807k17h17_16 : ChainAt false policyW807k17h17 17 17 28766 0 34689 :=
  ChainAt.split (mid:=17344) (ChainAt.cons partW807k17h17_17 (ChainAt.cons partW807k17h17_18 (ChainAt.cons partW807k17h17_19 (ChainAt.cons partW807k17h17_20 (ChainAt.cons partW807k17h17_21 (ChainAt.cons partW807k17h17_22 (ChainAt.cons partW807k17h17_23 (ChainAt.endAt partW807k17h17_24)))))))) (ChainAt.cons partW807k17h17_25 (ChainAt.cons partW807k17h17_26 (ChainAt.cons partW807k17h17_27 (ChainAt.cons partW807k17h17_28 (chainW807k17h17_29)))))

private theorem chainW807k17h17_13 : ChainAt false policyW807k17h17 17 17 31358 0 34689 :=
  ChainAt.cons partW807k17h17_13 (ChainAt.cons partW807k17h17_14 (ChainAt.cons partW807k17h17_15 (chainW807k17h17_16)))

private theorem partW807k17h17_39 : entry false policyW807k17h17 17 17 33485 32029 5 1999 34689 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_40 : entry false policyW807k17h17 17 17 32029 30533 5 1999 34689 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_41 : entry false policyW807k17h17 17 17 30533 29172 5 1999 34689 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_42 : entry false policyW807k17h17 17 17 29172 27834 5 1999 34689 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_43 : entry false policyW807k17h17 17 17 27834 26371 5 1999 34689 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_44 : entry false policyW807k17h17 17 17 26371 24938 5 1999 34689 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_45 : entry false policyW807k17h17 17 17 24938 23512 5 1999 34689 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_46 : entry false policyW807k17h17 17 17 23512 19626 4 1000 34689 1000000 = true := by
  decide +kernel

private theorem partW807k17h17_47 : entry false policyW807k17h17 17 17 19626 8832 4 1000 34689 1000000 = true := by
  decide +kernel

private theorem chainW807k17h17_48 : ChainAt false policyW807k17h17 17 17 8832 34689 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 8832) < 34689)

private theorem chainW807k17h17_40 : ChainAt false policyW807k17h17 17 17 32029 34689 1000000 :=
  ChainAt.cons partW807k17h17_40 (ChainAt.cons partW807k17h17_41 (ChainAt.cons partW807k17h17_42 (ChainAt.cons partW807k17h17_43 (ChainAt.cons partW807k17h17_44 (ChainAt.cons partW807k17h17_45 (ChainAt.cons partW807k17h17_46 (ChainAt.cons partW807k17h17_47 (chainW807k17h17_48))))))))

private theorem chainW807k17h17_11 : ChainAt false policyW807k17h17 17 17 33485 0 1000000 :=
  ChainAt.split (mid:=34689) (ChainAt.cons partW807k17h17_12 (chainW807k17h17_13)) (ChainAt.cons partW807k17h17_39 (chainW807k17h17_40))

private theorem coverW807k17h17 : Covers false policyW807k17h17 17 17 :=
  ChainAt.cons partW807k17h17_0 (ChainAt.cons partW807k17h17_1 (ChainAt.cons partW807k17h17_2 (ChainAt.cons partW807k17h17_3 (ChainAt.cons partW807k17h17_4 (ChainAt.cons partW807k17h17_5 (ChainAt.cons partW807k17h17_6 (ChainAt.cons partW807k17h17_7 (ChainAt.cons partW807k17h17_8 (ChainAt.cons partW807k17h17_9 (ChainAt.cons partW807k17h17_10 (chainW807k17h17_11)))))))))))

theorem rangeW807k17h17 : Section false 807 812 17 17 :=
  section_of (p:=7646) (u:=96225) (P:=38413) coverW807k17h17 tollW807k17h17 gainW807k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
