module

public import Conjectures.Erdos272.RiseExtraForceChain

/-! Refined column bounds for boards 661 to 689, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
open Conjectures.Erdos272.ShortBound.RiseForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP661k16h16 : Mid.Policy := ⟨661, 689, 7, 4, 9017, 96362, false⟩

private theorem gainextraP661k16h16 : WorstPoint.Gram.checkGain false 16 33758 661 29 = true := by
  decide +kernel

private theorem tollextraP661k16h16 : WorstPoint.hitToll policyextraP661k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraP661k16h16_0 : entry false policyextraP661k16h16 16 16 254000 147380 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_1 : entry false policyextraP661k16h16 16 16 147380 116893 3 1538807 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_2 : entry false policyextraP661k16h16 16 16 116893 95304 4 1370787 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_3 : entry false policyextraP661k16h16 16 16 95304 79163 4 1238055 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_4 : entry false policyextraP661k16h16 16 16 79163 67301 4 1128639 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_5 : entry false policyextraP661k16h16 16 16 67301 58572 4 1040899 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_6 : entry false policyextraP661k16h16 16 16 58572 52146 4 971269 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_7 : entry false policyextraP661k16h16 16 16 52146 47381 4 916621 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_8 : entry false policyextraP661k16h16 16 16 47381 43757 4 873889 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_9 : entry false policyextraP661k16h16 16 16 43757 41141 4 839929 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_10 : entry false policyextraP661k16h16 16 16 41141 39042 4 814531 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_11 : entry false policyextraP661k16h16 16 16 39042 37497 4 793563 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_12 : entry false policyextraP661k16h16 16 16 37497 36161 4 777767 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_13 : entry false policyextraP661k16h16 16 16 36161 35123 4 763843 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_14 : entry false policyextraP661k16h16 16 16 35123 34353 4 752847 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_15 : entry false policyextraP661k16h16 16 16 34353 33786 4 744585 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_16 : entry false policyextraP661k16h16 16 16 33786 33222 4 738441 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_17 : entry false policyextraP661k16h16 16 16 33222 32797 4 732279 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_18 : entry false policyextraP661k16h16 16 16 32797 32476 4 727599 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_19 : entry false policyextraP661k16h16 16 16 32476 32246 4 724045 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_21 : entry false policyextraP661k16h16 16 16 32246 30058 4 721489 0 33359 = true := by
  decide +kernel

private theorem partextraP661k16h16_22 : entry false policyextraP661k16h16 16 16 30058 26406 4 696690 0 33359 = true := by
  decide +kernel

private theorem partextraP661k16h16_23 : entry false policyextraP661k16h16 16 16 26406 17911 4 653198 0 33359 = true := by
  decide +kernel

private theorem partextraP661k16h16_24 : entry false policyextraP661k16h16 16 16 17911 0 3 538528 0 33359 = true := by
  decide +kernel

private theorem partextraP661k16h16_25 : entry false policyextraP661k16h16 16 16 32246 26612 4 573422 33359 1000000 = true := by
  decide +kernel

private theorem partextraP661k16h16_26 : entry false policyextraP661k16h16 16 16 26612 12173 4 474112 33359 1000000 = true := by
  decide +kernel

private theorem chainextraP661k16h16_27 : ChainAt false policyextraP661k16h16 16 16 12173 33359 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 12173) < 33359)

private theorem chainextraP661k16h16_20 : ChainAt false policyextraP661k16h16 16 16 32246 0 1000000 :=
  ChainAt.split (mid:=33359) (ChainAt.cons partextraP661k16h16_21 (ChainAt.cons partextraP661k16h16_22 (ChainAt.cons partextraP661k16h16_23 (ChainAt.endAt partextraP661k16h16_24)))) (ChainAt.cons partextraP661k16h16_25 (ChainAt.cons partextraP661k16h16_26 (chainextraP661k16h16_27)))

private theorem chainextraP661k16h16_13 : ChainAt false policyextraP661k16h16 16 16 36161 0 1000000 :=
  ChainAt.cons partextraP661k16h16_13 (ChainAt.cons partextraP661k16h16_14 (ChainAt.cons partextraP661k16h16_15 (ChainAt.cons partextraP661k16h16_16 (ChainAt.cons partextraP661k16h16_17 (ChainAt.cons partextraP661k16h16_18 (ChainAt.cons partextraP661k16h16_19 (chainextraP661k16h16_20)))))))

private theorem coverextraP661k16h16 : Covers false policyextraP661k16h16 16 16 :=
  ChainAt.cons partextraP661k16h16_0 (ChainAt.cons partextraP661k16h16_1 (ChainAt.cons partextraP661k16h16_2 (ChainAt.cons partextraP661k16h16_3 (ChainAt.cons partextraP661k16h16_4 (ChainAt.cons partextraP661k16h16_5 (ChainAt.cons partextraP661k16h16_6 (ChainAt.cons partextraP661k16h16_7 (ChainAt.cons partextraP661k16h16_8 (ChainAt.cons partextraP661k16h16_9 (ChainAt.cons partextraP661k16h16_10 (ChainAt.cons partextraP661k16h16_11 (ChainAt.cons partextraP661k16h16_12 (chainextraP661k16h16_13)))))))))))))

theorem rangeextraP661k16h16 : Section false 661 689 16 16 :=
  section_of (p:=9017) (u:=96362) (P:=33758) coverextraP661k16h16 tollextraP661k16h16 gainextraP661k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
