module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 21 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k21h22 : Mid.Policy := ⟨450, 499, 36, 21, 16556, 109434, false⟩

private theorem gainS450k21h22 : WorstPoint.Gram.checkGain true 21 51975 450 50 = true := by
  decide +kernel

private theorem tollS450k21h22 : WorstPoint.crestToll policyS450k21h22 23 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k21h22_0 : entry true policyS450k21h22 21 22 254000 237779 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_1 : entry true policyS450k21h22 21 22 237779 224331 5 1955504 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_2 : entry true policyS450k21h22 21 22 224331 211848 5 1899544 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_3 : entry true policyS450k21h22 21 22 211848 203580 5 1846078 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_4 : entry true policyS450k21h22 21 22 203580 196264 5 144857954650 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_5 : entry true policyS450k21h22 21 22 196264 189474 5 168173945240 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_6 : entry true policyS450k21h22 21 22 189474 183269 5 190009936154 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_7 : entry true policyS450k21h22 21 22 183269 171704 5 210135927532 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_8 : entry true policyS450k21h22 21 22 171704 158827 5 248091910578 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_9 : entry true policyS450k21h22 21 22 158827 143427 5 291065890190 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_10 : entry true policyS450k21h22 21 22 143427 126336 5 343505863376 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_11 : entry true policyS450k21h22 21 22 126336 106010 5 1426752 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_12 : entry true policyS450k21h22 21 22 106010 66614 5 1307368 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_13 : entry true policyS450k21h22 21 22 66614 18442 5 1037388 0 1000000 = true := by
  decide +kernel

private theorem partS450k21h22_14 : entry true policyS450k21h22 21 22 18442 0 2 548206 0 1000000 = true := by
  decide +kernel

private theorem chainS450k21h22_13 : ChainAt true policyS450k21h22 21 22 66614 0 1000000 :=
  ChainAt.cons partS450k21h22_13 (ChainAt.endAt partS450k21h22_14)

private theorem coverS450k21h22 : Covers true policyS450k21h22 21 22 :=
  ChainAt.cons partS450k21h22_0 (ChainAt.cons partS450k21h22_1 (ChainAt.cons partS450k21h22_2 (ChainAt.cons partS450k21h22_3 (ChainAt.cons partS450k21h22_4 (ChainAt.cons partS450k21h22_5 (ChainAt.cons partS450k21h22_6 (ChainAt.cons partS450k21h22_7 (ChainAt.cons partS450k21h22_8 (ChainAt.cons partS450k21h22_9 (ChainAt.cons partS450k21h22_10 (ChainAt.cons partS450k21h22_11 (ChainAt.cons partS450k21h22_12 (chainS450k21h22_13)))))))))))))

theorem rangeS450k21h22 : Section true 450 499 21 22 :=
  section_of (N:=450) (M:=499) (k:=21) (H:=22) (p:=16556) (u:=109434) (P:=51975) coverS450k21h22 tollS450k21h22 gainS450k21h22
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
