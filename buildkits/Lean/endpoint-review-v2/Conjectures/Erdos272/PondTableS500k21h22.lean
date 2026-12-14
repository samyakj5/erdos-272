module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 21 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k21h22 : Mid.Policy := ⟨500, 574, 37, 21, 15227, 106634, false⟩

private theorem gainS500k21h22 : WorstPoint.Gram.checkGain true 21 52577 500 75 = true := by
  decide +kernel

private theorem tollS500k21h22 : WorstPoint.crestToll policyS500k21h22 23 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k21h22_1 : entry true policyS500k21h22 21 22 254000 230364 5 1000 0 500000 = true := by
  decide +kernel

private theorem partS500k21h22_2 : entry true policyS500k21h22 21 22 230364 223318 5 1924850 0 500000 = true := by
  decide +kernel

private theorem partS500k21h22_3 : entry true policyS500k21h22 21 22 223318 217876 5 1895262 0 500000 = true := by
  decide +kernel

private theorem partS500k21h22_4 : entry true policyS500k21h22 21 22 217876 216094 5 1872088 0 500000 = true := by
  decide +kernel

private theorem partS500k21h22_6 : entry true policyS500k21h22 21 22 216094 207149 5 126307990744 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_7 : entry true policyS500k21h22 21 22 207149 198213 5 154633980178 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_8 : entry true policyS500k21h22 21 22 198213 189880 5 183255969100 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_9 : entry true policyS500k21h22 21 22 189880 180057 5 210245958254 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_10 : entry true policyS500k21h22 21 22 180057 166406 5 242447944772 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_11 : entry true policyS500k21h22 21 22 166406 151879 5 287923924638 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_12 : entry true policyS500k21h22 21 22 151879 136592 5 337291901158 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_13 : entry true policyS500k21h22 21 22 136592 121992 5 390397873732 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_14 : entry true policyS500k21h22 21 22 121992 98736 5 1402096 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_15 : entry true policyS500k21h22 21 22 98736 66524 5 1261892 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_16 : entry true policyS500k21h22 21 22 66524 25702 5 1036690 0 250000 = true := by
  decide +kernel

private theorem partS500k21h22_17 : entry true policyS500k21h22 21 22 25702 0 2 646274 0 250000 = true := by
  decide +kernel

private theorem chainS500k21h22_13 : ChainAt true policyS500k21h22 21 22 136592 0 250000 :=
  ChainAt.cons partS500k21h22_13 (ChainAt.cons partS500k21h22_14 (ChainAt.cons partS500k21h22_15 (ChainAt.cons partS500k21h22_16 (ChainAt.endAt partS500k21h22_17))))

private theorem partS500k21h22_18 : entry true policyS500k21h22 21 22 216094 197155 6 1811716 250000 500000 = true := by
  decide +kernel

private theorem partS500k21h22_19 : entry true policyS500k21h22 21 22 197155 178022 5 1690108 250000 500000 = true := by
  decide +kernel

private theorem partS500k21h22_20 : entry true policyS500k21h22 21 22 178022 151807 5 1553024 250000 500000 = true := by
  decide +kernel

private theorem partS500k21h22_21 : entry true policyS500k21h22 21 22 151807 113666 5 1328962 250000 500000 = true := by
  decide +kernel

private theorem partS500k21h22_22 : entry true policyS500k21h22 21 22 113666 55815 6 767024 250000 500000 = true := by
  decide +kernel

private theorem chainS500k21h22_23 : ChainAt true policyS500k21h22 21 22 55815 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 55815) < 250000)

private theorem chainS500k21h22_5 : ChainAt true policyS500k21h22 21 22 216094 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k21h22_6 (ChainAt.cons partS500k21h22_7 (ChainAt.cons partS500k21h22_8 (ChainAt.cons partS500k21h22_9 (ChainAt.cons partS500k21h22_10 (ChainAt.cons partS500k21h22_11 (ChainAt.cons partS500k21h22_12 (chainS500k21h22_13)))))))) (ChainAt.cons partS500k21h22_18 (ChainAt.cons partS500k21h22_19 (ChainAt.cons partS500k21h22_20 (ChainAt.cons partS500k21h22_21 (ChainAt.cons partS500k21h22_22 (chainS500k21h22_23))))))

private theorem partS500k21h22_24 : entry true policyS500k21h22 21 22 254000 214811 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partS500k21h22_25 : entry true policyS500k21h22 21 22 214811 168882 6 1666042 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k21h22_26 : ChainAt true policyS500k21h22 21 22 168882 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 168882) < 500000)

private theorem chainS500k21h22_0 : ChainAt true policyS500k21h22 21 22 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k21h22_1 (ChainAt.cons partS500k21h22_2 (ChainAt.cons partS500k21h22_3 (ChainAt.cons partS500k21h22_4 (chainS500k21h22_5))))) (ChainAt.cons partS500k21h22_24 (ChainAt.cons partS500k21h22_25 (chainS500k21h22_26)))

private theorem coverS500k21h22 : Covers true policyS500k21h22 21 22 :=
  chainS500k21h22_0

theorem rangeS500k21h22 : Section true 500 574 21 22 :=
  section_of (N:=500) (M:=574) (k:=21) (H:=22) (p:=15227) (u:=106634) (P:=52577) coverS500k21h22 tollS500k21h22 gainS500k21h22
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
