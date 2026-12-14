module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k12h12 : Mid.Policy := ⟨575, 631, 8, 5, 8452, 93153, false⟩

private theorem gainW575k12h12 : WorstPoint.Gram.checkGain false 12 23255 575 57 = true := by
  decide +kernel

private theorem tollW575k12h12 : WorstPoint.crestToll policyW575k12h12 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k12h12_0 : entry false policyW575k12h12 12 12 254000 136504 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_1 : entry false policyW575k12h12 12 12 136504 107685 2 1481369 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_2 : entry false policyW575k12h12 12 12 107685 87173 2 1316127 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_3 : entry false policyW575k12h12 12 12 87173 75597 2 1184515 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_4 : entry false policyW575k12h12 12 12 75597 65722 3 1103309 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_5 : entry false policyW575k12h12 12 12 65722 56856 3 1028965 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_6 : entry false policyW575k12h12 12 12 56856 49053 3 957291 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_7 : entry false policyW575k12h12 12 12 49053 42331 3 889429 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_8 : entry false policyW575k12h12 12 12 42331 36336 3 826491 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_9 : entry false policyW575k12h12 12 12 36336 30893 3 765993 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_10 : entry false policyW575k12h12 12 12 30893 25888 3 706569 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_11 : entry false policyW575k12h12 12 12 25888 21115 3 647101 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_12 : entry false policyW575k12h12 12 12 21115 16596 3 584753 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_13 : entry false policyW575k12h12 12 12 16596 12261 3 518813 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_14 : entry false policyW575k12h12 12 12 12261 6418 4 446429 0 1000000 = true := by
  decide +kernel

private theorem partW575k12h12_15 : entry false policyW575k12h12 12 12 6418 0 3 323960 0 1000000 = true := by
  decide +kernel

private theorem chainW575k12h12_13 : ChainAt false policyW575k12h12 12 12 16596 0 1000000 :=
  ChainAt.cons partW575k12h12_13 (ChainAt.cons partW575k12h12_14 (ChainAt.endAt partW575k12h12_15))

private theorem coverW575k12h12 : Covers false policyW575k12h12 12 12 :=
  ChainAt.cons partW575k12h12_0 (ChainAt.cons partW575k12h12_1 (ChainAt.cons partW575k12h12_2 (ChainAt.cons partW575k12h12_3 (ChainAt.cons partW575k12h12_4 (ChainAt.cons partW575k12h12_5 (ChainAt.cons partW575k12h12_6 (ChainAt.cons partW575k12h12_7 (ChainAt.cons partW575k12h12_8 (ChainAt.cons partW575k12h12_9 (ChainAt.cons partW575k12h12_10 (ChainAt.cons partW575k12h12_11 (ChainAt.cons partW575k12h12_12 (chainW575k12h12_13)))))))))))))

theorem rangeW575k12h12 : Section false 575 631 12 12 :=
  section_of (p:=8452) (u:=93153) (P:=23255) coverW575k12h12 tollW575k12h12 gainW575k12h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
