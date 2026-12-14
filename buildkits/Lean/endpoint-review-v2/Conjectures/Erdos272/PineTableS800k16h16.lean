module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k16h16 : Mid.Policy := ⟨800, 849, 3, 2, 7878, 96555, false⟩

private theorem gainS800k16h16 : WorstPoint.Gram.checkGain true 16 41045 800 50 = true := by
  decide +kernel

private theorem tollS800k16h16 : WorstPoint.hitToll policyS800k16h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k16h16_0 : entry true policyS800k16h16 16 16 254000 119128 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_1 : entry true policyS800k16h16 16 16 119128 85257 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_2 : entry true policyS800k16h16 16 16 85257 62651 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_3 : entry true policyS800k16h16 16 16 62651 48952 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_4 : entry true policyS800k16h16 16 16 48952 40040 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_5 : entry true policyS800k16h16 16 16 40040 34424 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_6 : entry true policyS800k16h16 16 16 34424 30747 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_7 : entry true policyS800k16h16 16 16 30747 28224 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_8 : entry true policyS800k16h16 16 16 28224 26548 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_9 : entry true policyS800k16h16 16 16 26548 24697 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_10 : entry true policyS800k16h16 16 16 24697 23494 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_11 : entry true policyS800k16h16 16 16 23494 22423 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_12 : entry true policyS800k16h16 16 16 22423 20488 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_13 : entry true policyS800k16h16 16 16 20488 16766 4 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_14 : entry true policyS800k16h16 16 16 16766 5432 4 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k16h16_15 : entry true policyS800k16h16 16 16 5432 0 2 1000 0 1000000 = true := by
  decide +kernel

private theorem chainS800k16h16_13 : ChainAt true policyS800k16h16 16 16 20488 0 1000000 :=
  ChainAt.cons partS800k16h16_13 (ChainAt.cons partS800k16h16_14 (ChainAt.endAt partS800k16h16_15))

private theorem coverS800k16h16 : Covers true policyS800k16h16 16 16 :=
  ChainAt.cons partS800k16h16_0 (ChainAt.cons partS800k16h16_1 (ChainAt.cons partS800k16h16_2 (ChainAt.cons partS800k16h16_3 (ChainAt.cons partS800k16h16_4 (ChainAt.cons partS800k16h16_5 (ChainAt.cons partS800k16h16_6 (ChainAt.cons partS800k16h16_7 (ChainAt.cons partS800k16h16_8 (ChainAt.cons partS800k16h16_9 (ChainAt.cons partS800k16h16_10 (ChainAt.cons partS800k16h16_11 (ChainAt.cons partS800k16h16_12 (chainS800k16h16_13)))))))))))))

theorem rangeS800k16h16 : Section true 800 849 16 16 :=
  section_of (p:=7878) (u:=96555) (P:=41045) coverS800k16h16 tollS800k16h16 gainS800k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
