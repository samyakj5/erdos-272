module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 631, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS575k12h12 : Mid.Policy := ⟨575, 631, 24, 12, 9192, 94919, false⟩

private theorem gainextraS575k12h12 : WorstPoint.Gram.checkGain true 12 27714 575 57 = true := by
  decide +kernel

private theorem tollextraS575k12h12 : WorstPoint.crestToll policyextraS575k12h12 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS575k12h12_0 : entry true policyextraS575k12h12 12 12 254000 137121 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_1 : entry true policyextraS575k12h12 12 12 137121 109858 2 1485197 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_2 : entry true policyextraS575k12h12 12 12 109858 85725 3 1329795 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_3 : entry true policyextraS575k12h12 12 12 85725 67032 3 1175155 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_4 : entry true policyextraS575k12h12 12 12 67032 53276 3 1039623 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_5 : entry true policyextraS575k12h12 12 12 53276 43146 3 927265 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_6 : entry true policyextraS575k12h12 12 12 43146 35624 3 834867 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_7 : entry true policyextraS575k12h12 12 12 35624 28791 4 758975 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_8 : entry true policyextraS575k12h12 12 12 28791 21191 4 682719 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_9 : entry true policyextraS575k12h12 12 12 21191 12512 4 586287 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_10 : entry true policyextraS575k12h12 12 12 12512 3439 4 451431 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k12h12_11 : entry true policyextraS575k12h12 12 12 3439 0 2 238572 0 1000000 = true := by
  decide +kernel

private theorem coverextraS575k12h12 : Covers true policyextraS575k12h12 12 12 :=
  ChainAt.cons partextraS575k12h12_0 (ChainAt.cons partextraS575k12h12_1 (ChainAt.cons partextraS575k12h12_2 (ChainAt.cons partextraS575k12h12_3 (ChainAt.cons partextraS575k12h12_4 (ChainAt.cons partextraS575k12h12_5 (ChainAt.cons partextraS575k12h12_6 (ChainAt.cons partextraS575k12h12_7 (ChainAt.cons partextraS575k12h12_8 (ChainAt.cons partextraS575k12h12_9 (ChainAt.cons partextraS575k12h12_10 (ChainAt.endAt partextraS575k12h12_11)))))))))))

theorem rangeextraS575k12h12 : Section true 575 631 12 12 :=
  section_of (k:=12) (H:=12) (N:=575) (M:=631) (p:=9192) (u:=94919) (P:=27714) coverextraS575k12h12 tollextraS575k12h12 gainextraS575k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
