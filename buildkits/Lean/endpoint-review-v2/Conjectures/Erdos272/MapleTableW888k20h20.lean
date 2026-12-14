module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 888 to 899, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW888k20h20 : Mid.Policy := ⟨888, 899, 7, 5, 7654, 97330, false⟩

private theorem gainW888k20h20 : WorstPoint.Gram.checkGain false 20 45944 888 12 = true := by
  decide +kernel

private theorem tollW888k20h20 : WorstPoint.hitToll policyW888k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW888k20h20_0 : entry false policyW888k20h20 20 20 254000 119495 5 999 = true := by
  decide +kernel

private theorem partW888k20h20_1 : entry false policyW888k20h20 20 20 119495 87550 5 999 = true := by
  decide +kernel

private theorem partW888k20h20_2 : entry false policyW888k20h20 20 20 87550 68668 5 999 = true := by
  decide +kernel

private theorem partW888k20h20_3 : entry false policyW888k20h20 20 20 68668 58196 5 999 = true := by
  decide +kernel

private theorem partW888k20h20_4 : entry false policyW888k20h20 20 20 58196 52331 5 999 = true := by
  decide +kernel

private theorem partW888k20h20_5 : entry false policyW888k20h20 20 20 52331 48901 5 999 = true := by
  decide +kernel

private theorem partW888k20h20_6 : entry false policyW888k20h20 20 20 48901 46877 5 999 = true := by
  decide +kernel

private theorem partW888k20h20_7 : entry false policyW888k20h20 20 20 46877 44115 5 0 = true := by
  decide +kernel

private theorem partW888k20h20_8 : entry false policyW888k20h20 20 20 44115 39452 5 0 = true := by
  decide +kernel

private theorem partW888k20h20_9 : entry false policyW888k20h20 20 20 39452 31271 5 0 = true := by
  decide +kernel

private theorem partW888k20h20_10 : entry false policyW888k20h20 20 20 31271 16455 5 0 = true := by
  decide +kernel

private theorem partW888k20h20_11 : entry false policyW888k20h20 20 20 16455 0 3 0 = true := by
  decide +kernel

private theorem coverW888k20h20 : Covers false policyW888k20h20 20 20 :=
  ChainAt.cons partW888k20h20_0 (ChainAt.cons partW888k20h20_1 (ChainAt.cons partW888k20h20_2 (ChainAt.cons partW888k20h20_3 (ChainAt.cons partW888k20h20_4 (ChainAt.cons partW888k20h20_5 (ChainAt.cons partW888k20h20_6 (ChainAt.cons partW888k20h20_7 (ChainAt.cons partW888k20h20_8 (ChainAt.cons partW888k20h20_9 (ChainAt.cons partW888k20h20_10 (ChainAt.endAt partW888k20h20_11)))))))))))

theorem rangeW888k20h20 : Section false 888 899 20 20 :=
  section_of (p:=7654) (u:=97330) (P:=45944) coverW888k20h20 tollW888k20h20 gainW888k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
