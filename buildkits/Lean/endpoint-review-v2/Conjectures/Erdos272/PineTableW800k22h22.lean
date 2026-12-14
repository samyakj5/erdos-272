module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k22h22 : Mid.Policy := ⟨800, 849, 3, 2, 9147, 98553, false⟩

private theorem gainW800k22h22 : WorstPoint.Gram.checkGain false 22 47831 800 50 = true := by
  decide +kernel

private theorem tollW800k22h22 : WorstPoint.hitToll policyW800k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k22h22_0 : entry false policyW800k22h22 22 22 254000 146609 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_1 : entry false policyW800k22h22 22 22 146609 131452 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_2 : entry false policyW800k22h22 22 22 131452 126006 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_3 : entry false policyW800k22h22 22 22 126006 123943 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_4 : entry false policyW800k22h22 22 22 123943 117607 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_5 : entry false policyW800k22h22 22 22 117607 112703 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_6 : entry false policyW800k22h22 22 22 112703 108321 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_7 : entry false policyW800k22h22 22 22 108321 105863 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_8 : entry false policyW800k22h22 22 22 105863 104405 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_9 : entry false policyW800k22h22 22 22 104405 103396 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_10 : entry false policyW800k22h22 22 22 103396 102909 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_12 : entry false policyW800k22h22 22 22 102909 96893 6 1999 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_13 : entry false policyW800k22h22 22 22 96893 93106 5 1000 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_14 : entry false policyW800k22h22 22 22 93106 88570 5 1000 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_15 : entry false policyW800k22h22 22 22 88570 82621 5 1000 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_16 : entry false policyW800k22h22 22 22 82621 75394 5 1000 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_17 : entry false policyW800k22h22 22 22 75394 66026 5 1000 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_18 : entry false policyW800k22h22 22 22 66026 54033 5 1000 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_19 : entry false policyW800k22h22 22 22 54033 37869 5 1000 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_20 : entry false policyW800k22h22 22 22 37869 13221 5 1000 0 116476 = true := by
  decide +kernel

private theorem partW800k22h22_21 : entry false policyW800k22h22 22 22 13221 0 2 1000 0 116476 = true := by
  decide +kernel

private theorem chainW800k22h22_13 : ChainAt false policyW800k22h22 22 22 96893 0 116476 :=
  ChainAt.cons partW800k22h22_13 (ChainAt.cons partW800k22h22_14 (ChainAt.cons partW800k22h22_15 (ChainAt.cons partW800k22h22_16 (ChainAt.cons partW800k22h22_17 (ChainAt.cons partW800k22h22_18 (ChainAt.cons partW800k22h22_19 (ChainAt.cons partW800k22h22_20 (ChainAt.endAt partW800k22h22_21))))))))

private theorem partW800k22h22_22 : entry false policyW800k22h22 22 22 102909 101455 6 1999 116476 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_23 : entry false policyW800k22h22 22 22 101455 100547 6 1999 116476 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_24 : entry false policyW800k22h22 22 22 100547 100038 6 1999 116476 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_26 : entry false policyW800k22h22 22 22 100038 96974 6 1999 116476 170989 = true := by
  decide +kernel

private theorem partW800k22h22_27 : entry false policyW800k22h22 22 22 96974 94528 5 1000 116476 170989 = true := by
  decide +kernel

private theorem partW800k22h22_28 : entry false policyW800k22h22 22 22 94528 91529 5 1000 116476 170989 = true := by
  decide +kernel

private theorem partW800k22h22_29 : entry false policyW800k22h22 22 22 91529 87687 5 1000 116476 170989 = true := by
  decide +kernel

private theorem partW800k22h22_30 : entry false policyW800k22h22 22 22 87687 82510 5 1000 116476 170989 = true := by
  decide +kernel

private theorem partW800k22h22_31 : entry false policyW800k22h22 22 22 82510 76002 5 1000 116476 170989 = true := by
  decide +kernel

private theorem partW800k22h22_32 : entry false policyW800k22h22 22 22 76002 66889 5 1000 116476 170989 = true := by
  decide +kernel

private theorem partW800k22h22_33 : entry false policyW800k22h22 22 22 66889 53227 5 1000 116476 170989 = true := by
  decide +kernel

private theorem chainW800k22h22_34 : ChainAt false policyW800k22h22 22 22 53227 116476 170989 :=
  ChainAt.close (by decide +kernel : min 170989 (Maple.exteriorCost 53227) < 116476)

private theorem partW800k22h22_35 : entry false policyW800k22h22 22 22 100038 97763 6 1999 170989 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_36 : entry false policyW800k22h22 22 22 97763 95981 5 1000 170989 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_37 : entry false policyW800k22h22 22 22 95981 93485 5 1000 170989 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_38 : entry false policyW800k22h22 22 22 93485 89920 5 1000 170989 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_39 : entry false policyW800k22h22 22 22 89920 84356 5 1000 170989 1000000 = true := by
  decide +kernel

private theorem partW800k22h22_40 : entry false policyW800k22h22 22 22 84356 75709 5 1000 170989 1000000 = true := by
  decide +kernel

private theorem chainW800k22h22_41 : ChainAt false policyW800k22h22 22 22 75709 170989 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 75709) < 170989)

private theorem chainW800k22h22_25 : ChainAt false policyW800k22h22 22 22 100038 116476 1000000 :=
  ChainAt.split (mid:=170989) (ChainAt.cons partW800k22h22_26 (ChainAt.cons partW800k22h22_27 (ChainAt.cons partW800k22h22_28 (ChainAt.cons partW800k22h22_29 (ChainAt.cons partW800k22h22_30 (ChainAt.cons partW800k22h22_31 (ChainAt.cons partW800k22h22_32 (ChainAt.cons partW800k22h22_33 (chainW800k22h22_34))))))))) (ChainAt.cons partW800k22h22_35 (ChainAt.cons partW800k22h22_36 (ChainAt.cons partW800k22h22_37 (ChainAt.cons partW800k22h22_38 (ChainAt.cons partW800k22h22_39 (ChainAt.cons partW800k22h22_40 (chainW800k22h22_41)))))))

private theorem chainW800k22h22_23 : ChainAt false policyW800k22h22 22 22 101455 116476 1000000 :=
  ChainAt.cons partW800k22h22_23 (ChainAt.cons partW800k22h22_24 (chainW800k22h22_25))

private theorem chainW800k22h22_11 : ChainAt false policyW800k22h22 22 22 102909 0 1000000 :=
  ChainAt.split (mid:=116476) (ChainAt.cons partW800k22h22_12 (chainW800k22h22_13)) (ChainAt.cons partW800k22h22_22 (chainW800k22h22_23))

private theorem coverW800k22h22 : Covers false policyW800k22h22 22 22 :=
  ChainAt.cons partW800k22h22_0 (ChainAt.cons partW800k22h22_1 (ChainAt.cons partW800k22h22_2 (ChainAt.cons partW800k22h22_3 (ChainAt.cons partW800k22h22_4 (ChainAt.cons partW800k22h22_5 (ChainAt.cons partW800k22h22_6 (ChainAt.cons partW800k22h22_7 (ChainAt.cons partW800k22h22_8 (ChainAt.cons partW800k22h22_9 (ChainAt.cons partW800k22h22_10 (chainW800k22h22_11)))))))))))

theorem rangeW800k22h22 : Section false 800 849 22 22 :=
  section_of (p:=9147) (u:=98553) (P:=47831) coverW800k22h22 tollW800k22h22 gainW800k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
