module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 661 to 689, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL661k16h16 : Mid.Policy := ⟨661, 689, 8, 5, 9017, 98952, false⟩

private theorem gainL661k16h16 : WorstPoint.Gram.checkGain true 15 37147 661 29 = true := by
  decide +kernel

private theorem tollL661k16h16 : WorstPoint.hitToll policyL661k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL661k16h16_0 : entry false policyL661k16h16 16 16 254000 143222 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_1 : entry false policyL661k16h16 16 16 143222 118333 3 1516989 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_2 : entry false policyL661k16h16 16 16 118333 98730 4 1379185 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_3 : entry false policyL661k16h16 16 16 98730 83712 4 1260055 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_4 : entry false policyL661k16h16 16 16 83712 72627 4 1160523 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_5 : entry false policyL661k16h16 16 16 72627 64529 4 1081177 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_6 : entry false policyL661k16h16 16 16 64529 58485 4 1019305 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_7 : entry false policyL661k16h16 16 16 58485 54045 4 970549 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_8 : entry false policyL661k16h16 16 16 54045 50805 4 933105 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_9 : entry false policyL661k16h16 16 16 50805 48416 4 904801 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_10 : entry false policyL661k16h16 16 16 48416 46564 4 883347 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_11 : entry false policyL661k16h16 16 16 46564 45207 4 866349 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_12 : entry false policyL661k16h16 16 16 45207 44173 4 853679 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_13 : entry false policyL661k16h16 16 16 44173 43438 4 843897 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_14 : entry false policyL661k16h16 16 16 43438 42745 4 836873 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_15 : entry false policyL661k16h16 16 16 42745 42254 4 830197 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_16 : entry false policyL661k16h16 16 16 42254 41884 4 825433 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_17 : entry false policyL661k16h16 16 16 41884 41611 4 821825 0 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_19 : entry false policyL661k16h16 16 16 41611 38804 4 819153 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_20 : entry false policyL661k16h16 16 16 38804 36916 4 791151 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_21 : entry false policyL661k16h16 16 16 36916 35755 4 771743 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_22 : entry false policyL661k16h16 16 16 35755 34985 4 759561 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_23 : entry false policyL661k16h16 16 16 34985 34517 4 751373 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_24 : entry false policyL661k16h16 16 16 34517 34226 4 746353 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_25 : entry false policyL661k16h16 16 16 34226 33820 4 743212 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_26 : entry false policyL661k16h16 16 16 33820 32888 4 738810 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_27 : entry false policyL661k16h16 16 16 32888 30819 4 728602 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_28 : entry false policyL661k16h16 16 16 30819 26086 4 705414 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_29 : entry false policyL661k16h16 16 16 26086 15127 4 649248 0 43504 = true := by
  decide +kernel

private theorem partL661k16h16_30 : entry false policyL661k16h16 16 16 15127 0 3 495168 0 43504 = true := by
  decide +kernel

private theorem chainL661k16h16_27 : ChainAt false policyL661k16h16 16 16 32888 0 43504 :=
  ChainAt.cons partL661k16h16_27 (ChainAt.cons partL661k16h16_28 (ChainAt.cons partL661k16h16_29 (ChainAt.endAt partL661k16h16_30)))

private theorem partL661k16h16_31 : entry false policyL661k16h16 16 16 41611 37701 4 660573 43504 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_32 : entry false policyL661k16h16 16 16 37701 33171 5 602805 43504 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_33 : entry false policyL661k16h16 16 16 33171 23781 4 526414 43504 1000000 = true := by
  decide +kernel

private theorem partL661k16h16_34 : entry false policyL661k16h16 16 16 23781 0 4 290294 43504 1000000 = true := by
  decide +kernel

private theorem chainL661k16h16_18 : ChainAt false policyL661k16h16 16 16 41611 0 1000000 :=
  ChainAt.split (mid:=43504) (ChainAt.cons partL661k16h16_19 (ChainAt.cons partL661k16h16_20 (ChainAt.cons partL661k16h16_21 (ChainAt.cons partL661k16h16_22 (ChainAt.cons partL661k16h16_23 (ChainAt.cons partL661k16h16_24 (ChainAt.cons partL661k16h16_25 (ChainAt.cons partL661k16h16_26 (chainL661k16h16_27))))))))) (ChainAt.cons partL661k16h16_31 (ChainAt.cons partL661k16h16_32 (ChainAt.cons partL661k16h16_33 (ChainAt.endAt partL661k16h16_34))))

private theorem chainL661k16h16_13 : ChainAt false policyL661k16h16 16 16 44173 0 1000000 :=
  ChainAt.cons partL661k16h16_13 (ChainAt.cons partL661k16h16_14 (ChainAt.cons partL661k16h16_15 (ChainAt.cons partL661k16h16_16 (ChainAt.cons partL661k16h16_17 (chainL661k16h16_18)))))

private theorem coverL661k16h16 : Covers false policyL661k16h16 16 16 :=
  ChainAt.cons partL661k16h16_0 (ChainAt.cons partL661k16h16_1 (ChainAt.cons partL661k16h16_2 (ChainAt.cons partL661k16h16_3 (ChainAt.cons partL661k16h16_4 (ChainAt.cons partL661k16h16_5 (ChainAt.cons partL661k16h16_6 (ChainAt.cons partL661k16h16_7 (ChainAt.cons partL661k16h16_8 (ChainAt.cons partL661k16h16_9 (ChainAt.cons partL661k16h16_10 (ChainAt.cons partL661k16h16_11 (ChainAt.cons partL661k16h16_12 (chainL661k16h16_13)))))))))))))

theorem rangeL661k16h16 : Section 661 689 16 16 :=
  section_of (p:=9017) (u:=98952) (P:=37147) coverL661k16h16 tollL661k16h16 gainL661k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
