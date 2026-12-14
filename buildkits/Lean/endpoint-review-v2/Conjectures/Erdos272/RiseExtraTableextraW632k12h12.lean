module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 689, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW632k12h12 : Mid.Policy := ⟨632, 689, 7, 4, 7821, 92899, false⟩

private theorem gainextraW632k12h12 : WorstPoint.Gram.checkGain false 12 24215 632 58 = true := by
  decide +kernel

private theorem tollextraW632k12h12 : WorstPoint.hitToll policyextraW632k12h12 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraW632k12h12_0 : entry false policyextraW632k12h12 12 12 254000 125163 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k12h12_1 : entry false policyextraW632k12h12 12 12 125163 92219 2 1418337 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k12h12_2 : entry false policyextraW632k12h12 12 12 92219 68739 2 1217905 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k12h12_3 : entry false policyextraW632k12h12 12 12 68739 53564 3 1051927 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k12h12_4 : entry false policyextraW632k12h12 12 12 53564 39898 3 928957 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k12h12_5 : entry false policyextraW632k12h12 12 12 39898 27894 3 802181 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k12h12_6 : entry false policyextraW632k12h12 12 12 27894 16784 3 671261 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k12h12_7 : entry false policyextraW632k12h12 12 12 16784 6296 3 521415 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k12h12_8 : entry false policyextraW632k12h12 12 12 6296 0 3 320591 0 1000000 = true := by
  decide +kernel

private theorem coverextraW632k12h12 : Covers false policyextraW632k12h12 12 12 :=
  ChainAt.cons partextraW632k12h12_0 (ChainAt.cons partextraW632k12h12_1 (ChainAt.cons partextraW632k12h12_2 (ChainAt.cons partextraW632k12h12_3 (ChainAt.cons partextraW632k12h12_4 (ChainAt.cons partextraW632k12h12_5 (ChainAt.cons partextraW632k12h12_6 (ChainAt.cons partextraW632k12h12_7 (ChainAt.endAt partextraW632k12h12_8))))))))

theorem rangeextraW632k12h12 : Section false 632 689 12 12 :=
  section_of (p:=7821) (u:=92899) (P:=24215) coverextraW632k12h12 tollextraW632k12h12 gainextraW632k12h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
