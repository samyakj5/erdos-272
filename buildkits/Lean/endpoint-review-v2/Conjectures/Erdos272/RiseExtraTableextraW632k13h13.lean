module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 689, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW632k13h13 : Mid.Policy := ⟨632, 689, 7, 4, 8496, 93824, false⟩

private theorem gainextraW632k13h13 : WorstPoint.Gram.checkGain false 13 26764 632 58 = true := by
  decide +kernel

private theorem tollextraW632k13h13 : WorstPoint.hitToll policyextraW632k13h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraW632k13h13_0 : entry false policyextraW632k13h13 13 13 254000 132859 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_1 : entry false policyextraW632k13h13 13 13 132859 105185 2 1461195 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_2 : entry false policyextraW632k13h13 13 13 105185 84584 3 1300491 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_3 : entry false policyextraW632k13h13 13 13 84584 68849 3 1166535 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_4 : entry false policyextraW632k13h13 13 13 68849 56727 3 1052765 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_5 : entry false policyextraW632k13h13 13 13 56727 47149 3 955899 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_6 : entry false policyextraW632k13h13 13 13 47149 39840 3 871755 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_7 : entry false policyextraW632k13h13 13 13 39840 34100 3 801601 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_8 : entry false policyextraW632k13h13 13 13 34100 29551 3 741849 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_9 : entry false policyextraW632k13h13 13 13 29551 25818 3 690819 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_10 : entry false policyextraW632k13h13 13 13 25818 21515 4 645921 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_11 : entry false policyextraW632k13h13 13 13 21515 16061 4 589921 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_12 : entry false policyextraW632k13h13 13 13 16061 8989 4 510131 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k13h13_13 : entry false policyextraW632k13h13 13 13 8989 0 3 382442 0 1000000 = true := by
  decide +kernel

private theorem coverextraW632k13h13 : Covers false policyextraW632k13h13 13 13 :=
  ChainAt.cons partextraW632k13h13_0 (ChainAt.cons partextraW632k13h13_1 (ChainAt.cons partextraW632k13h13_2 (ChainAt.cons partextraW632k13h13_3 (ChainAt.cons partextraW632k13h13_4 (ChainAt.cons partextraW632k13h13_5 (ChainAt.cons partextraW632k13h13_6 (ChainAt.cons partextraW632k13h13_7 (ChainAt.cons partextraW632k13h13_8 (ChainAt.cons partextraW632k13h13_9 (ChainAt.cons partextraW632k13h13_10 (ChainAt.cons partextraW632k13h13_11 (ChainAt.cons partextraW632k13h13_12 (ChainAt.endAt partextraW632k13h13_13)))))))))))))

theorem rangeextraW632k13h13 : Section false 632 689 13 13 :=
  section_of (p:=8496) (u:=93824) (P:=26764) coverextraW632k13h13 tollextraW632k13h13 gainextraW632k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
