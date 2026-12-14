module

public import Conjectures.Erdos272.LagoonBluff

public import Conjectures.Erdos272.LagoonChain

/-! Refined column bounds for boards 300 to 368, witness sizes 26 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.LagoonCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS17d0n300k26h31 : Mid.Policy := ⟨300, 368, 48, 0, 29496, 124833, false⟩

private theorem gainS17d0n300k26h31 : WorstPoint.Gram.checkGain true 26 62213 300 69 = true := by
  decide +kernel

private theorem tollS17d0n300k26h31 : WorstPoint.crestToll policyS17d0n300k26h31 32 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS17d0n300k26h31_0 : entry true policyS17d0n300k26h31 26 31 254000 154743 4 1000 0 1000000 = true := by
  exact LagoonBluff.certify 0x200000000200000000200000002000000020000000200000002000000020000000200000002000000020000011200000112000007110000077700000fff 0x0 (by decide +kernel)

private theorem partS17d0n300k26h31_1 : entry true policyS17d0n300k26h31 26 31 154743 67191 4 4304197089772948 0 1000000 = true := by
  exact LagoonBluff.certify 0x20000000020000000020000000200000002000000020000000200000002000000020000000200000002000001120000011200000442000004cc00000ccc 0x0 (by decide +kernel)

private theorem partS17d0n300k26h31_2 : entry true policyS17d0n300k26h31 26 31 67191 1527 2 684001369044202 0 1000000 = true := by
  exact LagoonBluff.certify 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000040000000c 0x0 (by decide +kernel)

private theorem partS17d0n300k26h31_3 : entry true policyS17d0n300k26h31 26 31 1527 0 2 162976 0 1000000 = true := by
  exact LagoonBluff.certify 0x200000002000000020000000200000002000000020000000200000002000000020000000200000001000000010000000100000005 0x0 (by decide +kernel)

private theorem coverS17d0n300k26h31 : Covers true policyS17d0n300k26h31 26 31 :=
  ChainAt.cons partS17d0n300k26h31_0 (ChainAt.cons partS17d0n300k26h31_1 (ChainAt.cons partS17d0n300k26h31_2 (ChainAt.endAt partS17d0n300k26h31_3)))

theorem rangeS17d0n300k26h31 : Section true 17 0 300 368 26 31 :=
  section_of (R:=17) (δ:=0) (N:=300) (M:=368) (k:=26) (H:=31) (p:=29496) (u:=124833) (P:=62213) coverS17d0n300k26h31 tollS17d0n300k26h31 gainS17d0n300k26h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.LagoonCheck
