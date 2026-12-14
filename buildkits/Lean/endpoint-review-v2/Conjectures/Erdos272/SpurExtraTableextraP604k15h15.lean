module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 604 to 631, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP604k15h15 : Mid.Policy := ⟨604, 631, 29, 15, 9331, 96267, false⟩

private theorem gainextraP604k15h15 : WorstPoint.Gram.checkGain false 15 31116 604 28 = true := by
  decide +kernel

private theorem tollextraP604k15h15 : WorstPoint.crestToll policyextraP604k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP604k15h15_0 : entry false policyextraP604k15h15 15 15 254000 155001 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_1 : entry false policyextraP604k15h15 15 15 155001 124146 3 1578809 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_2 : entry false policyextraP604k15h15 15 15 124146 102956 3 1413377 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_3 : entry false policyextraP604k15h15 15 15 102956 86311 4 1287473 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_4 : entry false policyextraP604k15h15 15 15 86311 73178 4 1179151 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_5 : entry false policyextraP604k15h15 15 15 73178 63074 4 1086059 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_6 : entry false policyextraP604k15h15 15 15 63074 55485 4 1008583 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_7 : entry false policyextraP604k15h15 15 15 55485 49652 4 946213 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_8 : entry false policyextraP604k15h15 15 15 49652 45185 4 895311 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_9 : entry false policyextraP604k15h15 15 15 45185 41462 4 854273 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_10 : entry false policyextraP604k15h15 15 15 41462 38542 4 818491 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_11 : entry false policyextraP604k15h15 15 15 38542 36164 4 789287 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_12 : entry false policyextraP604k15h15 15 15 36164 34155 4 764675 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_13 : entry false policyextraP604k15h15 15 15 34155 32544 4 743245 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_14 : entry false policyextraP604k15h15 15 15 32544 31323 4 725601 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_15 : entry false policyextraP604k15h15 15 15 31323 30206 4 711935 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_16 : entry false policyextraP604k15h15 15 15 30206 29285 4 699197 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_17 : entry false policyextraP604k15h15 15 15 29285 28475 5 688517 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_18 : entry false policyextraP604k15h15 15 15 28475 27582 5 678983 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_19 : entry false policyextraP604k15h15 15 15 27582 26521 5 668315 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_20 : entry false policyextraP604k15h15 15 15 26521 25499 5 655413 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_21 : entry false policyextraP604k15h15 15 15 25499 24258 4 642738 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_22 : entry false policyextraP604k15h15 15 15 24258 21114 4 627000 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_23 : entry false policyextraP604k15h15 15 15 21114 12890 4 585228 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k15h15_24 : entry false policyextraP604k15h15 15 15 12890 0 2 458138 0 1000000 = true := by
  decide +kernel

private theorem chainextraP604k15h15_13 : ChainAt false policyextraP604k15h15 15 15 34155 0 1000000 :=
  ChainAt.cons partextraP604k15h15_13 (ChainAt.cons partextraP604k15h15_14 (ChainAt.cons partextraP604k15h15_15 (ChainAt.cons partextraP604k15h15_16 (ChainAt.cons partextraP604k15h15_17 (ChainAt.cons partextraP604k15h15_18 (ChainAt.cons partextraP604k15h15_19 (ChainAt.cons partextraP604k15h15_20 (ChainAt.cons partextraP604k15h15_21 (ChainAt.cons partextraP604k15h15_22 (ChainAt.cons partextraP604k15h15_23 (ChainAt.endAt partextraP604k15h15_24)))))))))))

private theorem coverextraP604k15h15 : Covers false policyextraP604k15h15 15 15 :=
  ChainAt.cons partextraP604k15h15_0 (ChainAt.cons partextraP604k15h15_1 (ChainAt.cons partextraP604k15h15_2 (ChainAt.cons partextraP604k15h15_3 (ChainAt.cons partextraP604k15h15_4 (ChainAt.cons partextraP604k15h15_5 (ChainAt.cons partextraP604k15h15_6 (ChainAt.cons partextraP604k15h15_7 (ChainAt.cons partextraP604k15h15_8 (ChainAt.cons partextraP604k15h15_9 (ChainAt.cons partextraP604k15h15_10 (ChainAt.cons partextraP604k15h15_11 (ChainAt.cons partextraP604k15h15_12 (chainextraP604k15h15_13)))))))))))))

theorem rangeextraP604k15h15 : Section false 604 631 15 15 :=
  section_of (k:=15) (H:=15) (N:=604) (M:=631) (p:=9331) (u:=96267) (P:=31116) coverextraP604k15h15 tollextraP604k15h15 gainextraP604k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
