module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 631, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS575k10h11 : Mid.Policy := ⟨575, 631, 20, 10, 8452, 92580, false⟩

private theorem gainextraS575k10h11 : WorstPoint.Gram.checkGain true 10 21810 575 57 = true := by
  decide +kernel

private theorem tollextraS575k10h11 : WorstPoint.crestToll policyextraS575k10h11 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS575k10h11_0 : entry true policyextraS575k10h11 10 11 254000 119594 1 1 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_1 : entry true policyextraS575k10h11 10 11 119594 94613 2 1387297 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_2 : entry true policyextraS575k10h11 10 11 94613 77739 2 1234371 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_3 : entry true policyextraS575k10h11 10 11 77739 67413 2 1119271 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_4 : entry true policyextraS575k10h11 10 11 67413 59412 3 1042563 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_5 : entry true policyextraS575k10h11 10 11 59412 51674 3 978985 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_6 : entry true policyextraS575k10h11 10 11 51674 44371 3 913279 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_7 : entry true policyextraS575k10h11 10 11 44371 37378 3 846579 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_8 : entry true policyextraS575k10h11 10 11 37378 30625 3 777337 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_9 : entry true policyextraS575k10h11 10 11 30625 23886 3 704003 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_10 : entry true policyextraS575k10h11 10 11 23886 16991 3 622205 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_11 : entry true policyextraS575k10h11 10 11 16991 9855 3 525401 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_12 : entry true policyextraS575k10h11 10 11 9855 2207 4 401091 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k10h11_13 : entry true policyextraS575k10h11 10 11 2207 0 2 191916 0 1000000 = true := by
  decide +kernel

private theorem coverextraS575k10h11 : Covers true policyextraS575k10h11 10 11 :=
  ChainAt.cons partextraS575k10h11_0 (ChainAt.cons partextraS575k10h11_1 (ChainAt.cons partextraS575k10h11_2 (ChainAt.cons partextraS575k10h11_3 (ChainAt.cons partextraS575k10h11_4 (ChainAt.cons partextraS575k10h11_5 (ChainAt.cons partextraS575k10h11_6 (ChainAt.cons partextraS575k10h11_7 (ChainAt.cons partextraS575k10h11_8 (ChainAt.cons partextraS575k10h11_9 (ChainAt.cons partextraS575k10h11_10 (ChainAt.cons partextraS575k10h11_11 (ChainAt.cons partextraS575k10h11_12 (ChainAt.endAt partextraS575k10h11_13)))))))))))))

theorem rangeextraS575k10h11 : Section true 575 631 10 11 :=
  section_of (k:=10) (H:=11) (N:=575) (M:=631) (p:=8452) (u:=92580) (P:=21810) coverextraS575k10h11 tollextraS575k10h11 gainextraS575k10h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
