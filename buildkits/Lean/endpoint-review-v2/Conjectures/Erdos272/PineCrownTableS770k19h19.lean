module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 770 to 799, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS770k19h19 : Mid.Policy := ⟨770, 799, 8, 5, 8906, 99907, false⟩

private theorem gainS770k19h19 : WorstPoint.Gram.checkGain true 19 49648 770 30 = true := by
  decide +kernel

private theorem tollS770k19h19 : WorstPoint.hitToll policyS770k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS770k19h19_0 : entry true policyS770k19h19 19 19 254000 132870 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_1 : entry true policyS770k19h19 19 19 132870 110372 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_2 : entry true policyS770k19h19 19 19 110372 92020 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_3 : entry true policyS770k19h19 19 19 92020 81347 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_4 : entry true policyS770k19h19 19 19 81347 73317 5 1247661 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_5 : entry true policyS770k19h19 19 19 73317 68058 5 1107611 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_6 : entry true policyS770k19h19 19 19 68058 64389 5 1051711 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_7 : entry true policyS770k19h19 19 19 64389 61977 5 1018589 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_8 : entry true policyS770k19h19 19 19 61977 60387 5 998609 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_9 : entry true policyS770k19h19 19 19 60387 57922 5 985752 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_10 : entry true policyS770k19h19 19 19 57922 53840 5 965480 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_11 : entry true policyS770k19h19 19 19 53840 47095 5 930938 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_12 : entry true policyS770k19h19 19 19 47095 35342 5 870856 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_13 : entry true policyS770k19h19 19 19 35342 13943 5 754780 0 1000000 = true := by
  decide +kernel

private theorem partS770k19h19_14 : entry true policyS770k19h19 19 19 13943 0 2 475122 0 1000000 = true := by
  decide +kernel

private theorem chainS770k19h19_13 : ChainAt true policyS770k19h19 19 19 35342 0 1000000 :=
  ChainAt.cons partS770k19h19_13 (ChainAt.endAt partS770k19h19_14)

private theorem coverS770k19h19 : Covers true policyS770k19h19 19 19 :=
  ChainAt.cons partS770k19h19_0 (ChainAt.cons partS770k19h19_1 (ChainAt.cons partS770k19h19_2 (ChainAt.cons partS770k19h19_3 (ChainAt.cons partS770k19h19_4 (ChainAt.cons partS770k19h19_5 (ChainAt.cons partS770k19h19_6 (ChainAt.cons partS770k19h19_7 (ChainAt.cons partS770k19h19_8 (ChainAt.cons partS770k19h19_9 (ChainAt.cons partS770k19h19_10 (ChainAt.cons partS770k19h19_11 (ChainAt.cons partS770k19h19_12 (chainS770k19h19_13)))))))))))))

theorem rangeS770k19h19 : Section true 770 799 19 19 :=
  section_of (p:=8906) (u:=99907) (P:=49648) coverS770k19h19 tollS770k19h19 gainS770k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
