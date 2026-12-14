module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 853, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k20h20 : Mid.Policy := ⟨850, 853, 7, 5, 7972, 97779, false⟩

private theorem gainW850k20h20 : WorstPoint.Gram.checkGain false 20 45392 850 4 = true := by
  decide +kernel

private theorem tollW850k20h20 : WorstPoint.hitToll policyW850k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k20h20_0 : entry false policyW850k20h20 20 20 254000 123405 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_1 : entry false policyW850k20h20 20 20 123405 94744 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_2 : entry false policyW850k20h20 20 20 94744 77021 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_3 : entry false policyW850k20h20 20 20 77021 67106 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_4 : entry false policyW850k20h20 20 20 67106 61705 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_5 : entry false policyW850k20h20 20 20 61705 58652 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_6 : entry false policyW850k20h20 20 20 58652 56819 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_7 : entry false policyW850k20h20 20 20 56819 55749 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_8 : entry false policyW850k20h20 20 20 55749 55214 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_9 : entry false policyW850k20h20 20 20 55214 54903 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_10 : entry false policyW850k20h20 20 20 54903 54762 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_11 : entry false policyW850k20h20 20 20 54762 54651 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_12 : entry false policyW850k20h20 20 20 54651 54455 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_13 : entry false policyW850k20h20 20 20 54455 54336 5 999 = true := by
  decide +kernel

private theorem partW850k20h20_14 : entry false policyW850k20h20 20 20 54336 54191 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_15 : entry false policyW850k20h20 20 20 54191 53979 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_16 : entry false policyW850k20h20 20 20 53979 53604 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_17 : entry false policyW850k20h20 20 20 53604 53029 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_18 : entry false policyW850k20h20 20 20 53029 52133 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_19 : entry false policyW850k20h20 20 20 52133 50694 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_20 : entry false policyW850k20h20 20 20 50694 48434 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_21 : entry false policyW850k20h20 20 20 48434 44485 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_22 : entry false policyW850k20h20 20 20 44485 38021 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_23 : entry false policyW850k20h20 20 20 38021 27067 5 0 = true := by
  decide +kernel

private theorem partW850k20h20_24 : entry false policyW850k20h20 20 20 27067 6610 4 0 = true := by
  decide +kernel

private theorem partW850k20h20_25 : entry false policyW850k20h20 20 20 6610 0 2 0 = true := by
  decide +kernel

private theorem coverW850k20h20 : Covers false policyW850k20h20 20 20 :=
  ChainAt.cons partW850k20h20_0 (ChainAt.cons partW850k20h20_1 (ChainAt.cons partW850k20h20_2 (ChainAt.cons partW850k20h20_3 (ChainAt.cons partW850k20h20_4 (ChainAt.cons partW850k20h20_5 (ChainAt.cons partW850k20h20_6 (ChainAt.cons partW850k20h20_7 (ChainAt.cons partW850k20h20_8 (ChainAt.cons partW850k20h20_9 (ChainAt.cons partW850k20h20_10 (ChainAt.cons partW850k20h20_11 (ChainAt.cons partW850k20h20_12 (ChainAt.cons partW850k20h20_13 (ChainAt.cons partW850k20h20_14 (ChainAt.cons partW850k20h20_15 (ChainAt.cons partW850k20h20_16 (ChainAt.cons partW850k20h20_17 (ChainAt.cons partW850k20h20_18 (ChainAt.cons partW850k20h20_19 (ChainAt.cons partW850k20h20_20 (ChainAt.cons partW850k20h20_21 (ChainAt.cons partW850k20h20_22 (ChainAt.cons partW850k20h20_23 (ChainAt.cons partW850k20h20_24 (ChainAt.endAt partW850k20h20_25)))))))))))))))))))))))))

theorem rangeW850k20h20 : Section false 850 853 20 20 :=
  section_of (p:=7972) (u:=97779) (P:=45392) coverW850k20h20 tollW850k20h20 gainW850k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
