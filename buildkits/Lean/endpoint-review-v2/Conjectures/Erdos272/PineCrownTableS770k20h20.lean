module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 770 to 799, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS770k20h20 : Mid.Policy := ⟨770, 799, 8, 5, 9282, 100778, false⟩

private theorem gainS770k20h20 : WorstPoint.Gram.checkGain true 20 52433 770 30 = true := by
  decide +kernel

private theorem tollS770k20h20 : WorstPoint.hitToll policyS770k20h20 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS770k20h20_0 : entry true policyS770k20h20 20 20 254000 136245 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_1 : entry true policyS770k20h20 20 20 136245 115618 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_2 : entry true policyS770k20h20 20 20 115618 99534 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_3 : entry true policyS770k20h20 20 20 99534 90466 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_4 : entry true policyS770k20h20 20 20 90466 85654 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_5 : entry true policyS770k20h20 20 20 85654 82805 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_6 : entry true policyS770k20h20 20 20 82805 81381 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_7 : entry true policyS770k20h20 20 20 81381 78887 5 1248761 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_8 : entry true policyS770k20h20 20 20 78887 75490 5 1189154 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_9 : entry true policyS770k20h20 20 20 75490 70166 5 1135328 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_10 : entry true policyS770k20h20 20 20 70166 62222 5 1072658 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_11 : entry true policyS770k20h20 20 20 62222 50034 5 1000582 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_12 : entry true policyS770k20h20 20 20 50034 31006 5 897532 0 1000000 = true := by
  decide +kernel

private theorem partS770k20h20_13 : entry true policyS770k20h20 20 20 31006 0 4 707142 0 1000000 = true := by
  decide +kernel

private theorem coverS770k20h20 : Covers true policyS770k20h20 20 20 :=
  ChainAt.cons partS770k20h20_0 (ChainAt.cons partS770k20h20_1 (ChainAt.cons partS770k20h20_2 (ChainAt.cons partS770k20h20_3 (ChainAt.cons partS770k20h20_4 (ChainAt.cons partS770k20h20_5 (ChainAt.cons partS770k20h20_6 (ChainAt.cons partS770k20h20_7 (ChainAt.cons partS770k20h20_8 (ChainAt.cons partS770k20h20_9 (ChainAt.cons partS770k20h20_10 (ChainAt.cons partS770k20h20_11 (ChainAt.cons partS770k20h20_12 (ChainAt.endAt partS770k20h20_13)))))))))))))

theorem rangeS770k20h20 : Section true 770 799 20 20 :=
  section_of (p:=9282) (u:=100778) (P:=52433) coverS770k20h20 tollS770k20h20 gainS770k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
