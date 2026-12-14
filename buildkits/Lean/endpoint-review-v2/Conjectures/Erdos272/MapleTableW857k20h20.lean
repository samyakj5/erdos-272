module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 857 to 862, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW857k20h20 : Mid.Policy := ⟨857, 862, 7, 5, 7917, 97718, false⟩

private theorem gainW857k20h20 : WorstPoint.Gram.checkGain false 20 45607 857 6 = true := by
  decide +kernel

private theorem tollW857k20h20 : WorstPoint.hitToll policyW857k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW857k20h20_0 : entry false policyW857k20h20 20 20 254000 122343 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_1 : entry false policyW857k20h20 20 20 122343 93180 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_2 : entry false policyW857k20h20 20 20 93180 75117 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_3 : entry false policyW857k20h20 20 20 75117 65298 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_4 : entry false policyW857k20h20 20 20 65298 59907 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_5 : entry false policyW857k20h20 20 20 59907 56823 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_6 : entry false policyW857k20h20 20 20 56823 54947 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_7 : entry false policyW857k20h20 20 20 54947 53907 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_8 : entry false policyW857k20h20 20 20 53907 53210 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_9 : entry false policyW857k20h20 20 20 53210 52791 5 999 = true := by
  decide +kernel

private theorem partW857k20h20_10 : entry false policyW857k20h20 20 20 52791 52177 5 0 = true := by
  decide +kernel

private theorem partW857k20h20_11 : entry false policyW857k20h20 20 20 52177 51171 5 0 = true := by
  decide +kernel

private theorem partW857k20h20_12 : entry false policyW857k20h20 20 20 51171 49592 5 0 = true := by
  decide +kernel

private theorem partW857k20h20_13 : entry false policyW857k20h20 20 20 49592 46962 5 0 = true := by
  decide +kernel

private theorem partW857k20h20_14 : entry false policyW857k20h20 20 20 46962 42504 5 0 = true := by
  decide +kernel

private theorem partW857k20h20_15 : entry false policyW857k20h20 20 20 42504 34955 5 0 = true := by
  decide +kernel

private theorem partW857k20h20_16 : entry false policyW857k20h20 20 20 34955 21781 5 0 = true := by
  decide +kernel

private theorem partW857k20h20_17 : entry false policyW857k20h20 20 20 21781 0 4 0 = true := by
  decide +kernel

private theorem coverW857k20h20 : Covers false policyW857k20h20 20 20 :=
  ChainAt.cons partW857k20h20_0 (ChainAt.cons partW857k20h20_1 (ChainAt.cons partW857k20h20_2 (ChainAt.cons partW857k20h20_3 (ChainAt.cons partW857k20h20_4 (ChainAt.cons partW857k20h20_5 (ChainAt.cons partW857k20h20_6 (ChainAt.cons partW857k20h20_7 (ChainAt.cons partW857k20h20_8 (ChainAt.cons partW857k20h20_9 (ChainAt.cons partW857k20h20_10 (ChainAt.cons partW857k20h20_11 (ChainAt.cons partW857k20h20_12 (ChainAt.cons partW857k20h20_13 (ChainAt.cons partW857k20h20_14 (ChainAt.cons partW857k20h20_15 (ChainAt.cons partW857k20h20_16 (ChainAt.endAt partW857k20h20_17)))))))))))))))))

theorem rangeW857k20h20 : Section false 857 862 20 20 :=
  section_of (p:=7917) (u:=97718) (P:=45607) coverW857k20h20 tollW857k20h20 gainW857k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
