module

public import Conjectures.Erdos272.LagoonBluff

public import Conjectures.Erdos272.LagoonChain

/-! Refined column bounds for boards 300 to 368, witness sizes 26 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.LagoonCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyW17d0n300k26h31 : Mid.Policy := ⟨300, 368, 48, 0, 29208, 99735, false⟩

private theorem gainW17d0n300k26h31 : WorstPoint.Gram.checkGain false 26 25269 300 69 = true := by
  decide +kernel

private theorem tollW17d0n300k26h31 : WorstPoint.crestToll policyW17d0n300k26h31 31 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW17d0n300k26h31_0 : entry false policyW17d0n300k26h31 26 31 254000 190747 4 1000 0 1000000 = true := by
  exact LagoonBluff.certify 0x2000000002000000020000000200000002000000020000000200000002000000020000000200000002000001120000011200000711000007f700000fff 0x0 (by decide +kernel)

private theorem partW17d0n300k26h31_1 : entry false policyW17d0n300k26h31 26 31 190747 137956 4 4578087573836646 0 1000000 = true := by
  exact LagoonBluff.certify 0x200000000200000002000000020000000200000002000000020000000200000002000000020000000200000112000001120000044400000ccc00000ccc 0x0 (by decide +kernel)

private theorem partW17d0n300k26h31_2 : entry false policyW17d0n300k26h31 26 31 137956 85362 4 4172255429743622 0 1000000 = true := by
  exact LagoonBluff.certify 0x2000000002000000020000000200000002000000020000000200000002000000020000000200000002000001120000011200000444000004cc00000ccc 0x0 (by decide +kernel)

private theorem partW17d0n300k26h31_3 : entry false policyW17d0n300k26h31 26 31 85362 23350 4 1502003005176842 0 1000000 = true := by
  exact LagoonBluff.certify 0x20000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000112000001120000044400000ccc 0x0 (by decide +kernel)

private theorem partW17d0n300k26h31_4 : entry false policyW17d0n300k26h31 26 31 23350 0 2 617898 0 1000000 = true := by
  exact LagoonBluff.certify 0x2000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000010000000d 0x0 (by decide +kernel)

private theorem coverW17d0n300k26h31 : Covers false policyW17d0n300k26h31 26 31 :=
  ChainAt.cons partW17d0n300k26h31_0 (ChainAt.cons partW17d0n300k26h31_1 (ChainAt.cons partW17d0n300k26h31_2 (ChainAt.cons partW17d0n300k26h31_3 (ChainAt.endAt partW17d0n300k26h31_4))))

theorem rangeW17d0n300k26h31 : Section false 17 0 300 368 26 31 :=
  section_of (R:=17) (δ:=0) (N:=300) (M:=368) (k:=26) (H:=31) (p:=29208) (u:=99735) (P:=25269) coverW17d0n300k26h31 tollW17d0n300k26h31 gainW17d0n300k26h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.LagoonCheck
