module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 875 to 899, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW875k18h18 : Mid.Policy := ⟨875, 899, 7, 5, 7279, 96044, false⟩

private theorem gainW875k18h18 : WorstPoint.Gram.checkGain false 18 41321 875 25 = true := by
  decide +kernel

private theorem tollW875k18h18 : WorstPoint.hitToll policyW875k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW875k18h18_0 : entry false policyW875k18h18 18 18 254000 116763 4 999 = true := by
  decide +kernel

private theorem partW875k18h18_1 : entry false policyW875k18h18 18 18 116763 80916 4 999 = true := by
  decide +kernel

private theorem partW875k18h18_2 : entry false policyW875k18h18 18 18 80916 60656 4 999 = true := by
  decide +kernel

private theorem partW875k18h18_3 : entry false policyW875k18h18 18 18 60656 49482 5 999 = true := by
  decide +kernel

private theorem partW875k18h18_4 : entry false policyW875k18h18 18 18 49482 41742 5 999 = true := by
  decide +kernel

private theorem partW875k18h18_5 : entry false policyW875k18h18 18 18 41742 36220 5 999 = true := by
  decide +kernel

private theorem partW875k18h18_6 : entry false policyW875k18h18 18 18 36220 32088 5 999 = true := by
  decide +kernel

private theorem partW875k18h18_7 : entry false policyW875k18h18 18 18 32088 28775 5 999 = true := by
  decide +kernel

private theorem partW875k18h18_8 : entry false policyW875k18h18 18 18 28775 25848 5 999 = true := by
  decide +kernel

private theorem partW875k18h18_9 : entry false policyW875k18h18 18 18 25848 23078 4 0 = true := by
  decide +kernel

private theorem partW875k18h18_10 : entry false policyW875k18h18 18 18 23078 15654 4 0 = true := by
  decide +kernel

private theorem partW875k18h18_11 : entry false policyW875k18h18 18 18 15654 0 3 0 = true := by
  decide +kernel

private theorem coverW875k18h18 : Covers false policyW875k18h18 18 18 :=
  ChainAt.cons partW875k18h18_0 (ChainAt.cons partW875k18h18_1 (ChainAt.cons partW875k18h18_2 (ChainAt.cons partW875k18h18_3 (ChainAt.cons partW875k18h18_4 (ChainAt.cons partW875k18h18_5 (ChainAt.cons partW875k18h18_6 (ChainAt.cons partW875k18h18_7 (ChainAt.cons partW875k18h18_8 (ChainAt.cons partW875k18h18_9 (ChainAt.cons partW875k18h18_10 (ChainAt.endAt partW875k18h18_11)))))))))))

theorem rangeW875k18h18 : Section false 875 899 18 18 :=
  section_of (p:=7279) (u:=96044) (P:=41321) coverW875k18h18 tollW875k18h18 gainW875k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
