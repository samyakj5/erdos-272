module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k19h19 : Mid.Policy := ⟨950, 999, 8, 5, 7114, 95745, false⟩

private theorem gainW950k19h19 : WorstPoint.Gram.checkGain false 19 44144 950 50 = true := by
  decide +kernel

private theorem tollW950k19h19 : WorstPoint.hitToll policyW950k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k19h19_0 : entry false policyW950k19h19 19 19 254000 131048 4 999 = true := by
  decide +kernel

private theorem partW950k19h19_1 : entry false policyW950k19h19 19 19 131048 111443 4 999 = true := by
  decide +kernel

private theorem partW950k19h19_2 : entry false policyW950k19h19 19 19 111443 92624 4 999 = true := by
  decide +kernel

private theorem partW950k19h19_3 : entry false policyW950k19h19 19 19 92624 66908 4 999 = true := by
  decide +kernel

private theorem partW950k19h19_4 : entry false policyW950k19h19 19 19 66908 52274 5 999 = true := by
  decide +kernel

private theorem partW950k19h19_5 : entry false policyW950k19h19 19 19 52274 43001 5 999 = true := by
  decide +kernel

private theorem partW950k19h19_6 : entry false policyW950k19h19 19 19 43001 36848 5 999 = true := by
  decide +kernel

private theorem partW950k19h19_7 : entry false policyW950k19h19 19 19 36848 32609 5 999 = true := by
  decide +kernel

private theorem partW950k19h19_8 : entry false policyW950k19h19 19 19 32609 29563 5 999 = true := by
  decide +kernel

private theorem partW950k19h19_9 : entry false policyW950k19h19 19 19 29563 27358 5 999 = true := by
  decide +kernel

private theorem partW950k19h19_10 : entry false policyW950k19h19 19 19 27358 23335 4 0 = true := by
  decide +kernel

private theorem partW950k19h19_11 : entry false policyW950k19h19 19 19 23335 12890 4 0 = true := by
  decide +kernel

private theorem partW950k19h19_12 : entry false policyW950k19h19 19 19 12890 0 3 0 = true := by
  decide +kernel

private theorem coverW950k19h19 : Covers false policyW950k19h19 19 19 :=
  ChainAt.cons partW950k19h19_0 (ChainAt.cons partW950k19h19_1 (ChainAt.cons partW950k19h19_2 (ChainAt.cons partW950k19h19_3 (ChainAt.cons partW950k19h19_4 (ChainAt.cons partW950k19h19_5 (ChainAt.cons partW950k19h19_6 (ChainAt.cons partW950k19h19_7 (ChainAt.cons partW950k19h19_8 (ChainAt.cons partW950k19h19_9 (ChainAt.cons partW950k19h19_10 (ChainAt.cons partW950k19h19_11 (ChainAt.endAt partW950k19h19_12))))))))))))

theorem rangeW950k19h19 : Section false 950 999 19 19 :=
  section_of (p:=7114) (u:=95745) (P:=44144) coverW950k19h19 tollW950k19h19 gainW950k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
