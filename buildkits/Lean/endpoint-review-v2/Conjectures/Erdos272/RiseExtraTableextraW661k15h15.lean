module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 661 to 689, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW661k15h15 : Mid.Policy := ⟨661, 689, 7, 4, 8795, 95555, false⟩

private theorem gainextraW661k15h15 : WorstPoint.Gram.checkGain false 15 31535 661 29 = true := by
  decide +kernel

private theorem tollextraW661k15h15 : WorstPoint.hitToll policyextraW661k15h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraW661k15h15_0 : entry false policyextraW661k15h15 15 15 254000 141670 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_1 : entry false policyextraW661k15h15 15 15 141670 114775 3 1508765 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_2 : entry false policyextraW661k15h15 15 15 114775 93995 3 1358341 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_3 : entry false policyextraW661k15h15 15 15 93995 80672 3 1229547 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_4 : entry false policyextraW661k15h15 15 15 80672 70875 4 1139315 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_5 : entry false policyextraW661k15h15 15 15 70875 62764 4 1068097 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_6 : entry false policyextraW661k15h15 15 15 62764 56072 4 1005311 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_7 : entry false policyextraW661k15h15 15 15 56072 50567 4 950383 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_8 : entry false policyextraW661k15h15 15 15 50567 46084 4 902687 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_9 : entry false policyextraW661k15h15 15 15 46084 42367 4 861889 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_10 : entry false policyextraW661k15h15 15 15 42367 39276 4 826531 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_11 : entry false policyextraW661k15h15 15 15 39276 36575 4 795929 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_12 : entry false policyextraW661k15h15 15 15 36575 34193 4 768185 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_13 : entry false policyextraW661k15h15 15 15 34193 32210 4 742855 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_14 : entry false policyextraW661k15h15 15 15 32210 30299 4 721087 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_15 : entry false policyextraW661k15h15 15 15 30299 28651 4 699467 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_16 : entry false policyextraW661k15h15 15 15 28651 27256 4 680267 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_17 : entry false policyextraW661k15h15 15 15 27256 26017 4 663577 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_18 : entry false policyextraW661k15h15 15 15 26017 24898 4 648393 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_19 : entry false policyextraW661k15h15 15 15 24898 23938 4 634367 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_20 : entry false policyextraW661k15h15 15 15 23938 23054 4 622079 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_21 : entry false policyextraW661k15h15 15 15 23054 22249 4 610543 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_22 : entry false policyextraW661k15h15 15 15 22249 20191 4 599844 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_23 : entry false policyextraW661k15h15 15 15 20191 14411 4 571582 0 1000000 = true := by
  decide +kernel

private theorem partextraW661k15h15_24 : entry false policyextraW661k15h15 15 15 14411 0 3 483384 0 1000000 = true := by
  decide +kernel

private theorem chainextraW661k15h15_13 : ChainAt false policyextraW661k15h15 15 15 34193 0 1000000 :=
  ChainAt.cons partextraW661k15h15_13 (ChainAt.cons partextraW661k15h15_14 (ChainAt.cons partextraW661k15h15_15 (ChainAt.cons partextraW661k15h15_16 (ChainAt.cons partextraW661k15h15_17 (ChainAt.cons partextraW661k15h15_18 (ChainAt.cons partextraW661k15h15_19 (ChainAt.cons partextraW661k15h15_20 (ChainAt.cons partextraW661k15h15_21 (ChainAt.cons partextraW661k15h15_22 (ChainAt.cons partextraW661k15h15_23 (ChainAt.endAt partextraW661k15h15_24)))))))))))

private theorem coverextraW661k15h15 : Covers false policyextraW661k15h15 15 15 :=
  ChainAt.cons partextraW661k15h15_0 (ChainAt.cons partextraW661k15h15_1 (ChainAt.cons partextraW661k15h15_2 (ChainAt.cons partextraW661k15h15_3 (ChainAt.cons partextraW661k15h15_4 (ChainAt.cons partextraW661k15h15_5 (ChainAt.cons partextraW661k15h15_6 (ChainAt.cons partextraW661k15h15_7 (ChainAt.cons partextraW661k15h15_8 (ChainAt.cons partextraW661k15h15_9 (ChainAt.cons partextraW661k15h15_10 (ChainAt.cons partextraW661k15h15_11 (ChainAt.cons partextraW661k15h15_12 (chainextraW661k15h15_13)))))))))))))

theorem rangeextraW661k15h15 : Section false 661 689 15 15 :=
  section_of (p:=8795) (u:=95555) (P:=31535) coverextraW661k15h15 tollextraW661k15h15 gainextraW661k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
