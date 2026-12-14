module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 661 to 689, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS661k16h16 : Mid.Policy := ⟨661, 689, 8, 5, 9436, 98619, false⟩

private theorem gainS661k16h16 : WorstPoint.Gram.checkGain true 16 39979 661 29 = true := by
  decide +kernel

private theorem tollS661k16h16 : WorstPoint.hitToll policyS661k16h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS661k16h16_0 : entry true policyS661k16h16 16 16 254000 141446 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_1 : entry true policyS661k16h16 16 16 141446 115049 4 1507575 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_2 : entry true policyS661k16h16 16 16 115049 93005 4 1359957 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_3 : entry true policyS661k16h16 16 16 93005 77773 4 1223071 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_4 : entry true policyS661k16h16 16 16 77773 67466 4 1118715 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_5 : entry true policyS661k16h16 16 16 67466 60568 4 1042171 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_6 : entry true policyS661k16h16 16 16 60568 55969 4 987625 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_7 : entry true policyS661k16h16 16 16 55969 52919 4 949513 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_8 : entry true policyS661k16h16 16 16 52919 50801 4 923367 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_9 : entry true policyS661k16h16 16 16 50801 49407 4 904765 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_10 : entry true policyS661k16h16 16 16 49407 48356 4 892309 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_11 : entry true policyS661k16h16 16 16 48356 47624 4 882801 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_12 : entry true policyS661k16h16 16 16 47624 47078 4 876119 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_13 : entry true policyS661k16h16 16 16 47078 46716 4 871101 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_14 : entry true policyS661k16h16 16 16 46716 46462 5 867757 0 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_16 : entry true policyS661k16h16 16 16 46462 43245 5 865403 0 48848 = true := by
  decide +kernel

private theorem partS661k16h16_17 : entry true policyS661k16h16 16 16 43245 40610 5 835019 0 48848 = true := by
  decide +kernel

private theorem partS661k16h16_18 : entry true policyS661k16h16 16 16 40610 36918 4 809278 0 48848 = true := by
  decide +kernel

private theorem partS661k16h16_19 : entry true policyS661k16h16 16 16 36918 29447 4 771764 0 48848 = true := by
  decide +kernel

private theorem partS661k16h16_20 : entry true policyS661k16h16 16 16 29447 13822 4 689606 0 48848 = true := by
  decide +kernel

private theorem partS661k16h16_21 : entry true policyS661k16h16 16 16 13822 0 2 473470 0 48848 = true := by
  decide +kernel

private theorem partS661k16h16_22 : entry true policyS661k16h16 16 16 46462 40829 5 702689 48848 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_23 : entry true policyS661k16h16 16 16 40829 32236 4 622456 48848 1000000 = true := by
  decide +kernel

private theorem partS661k16h16_24 : entry true policyS661k16h16 16 16 32236 12496 4 467690 48848 1000000 = true := by
  decide +kernel

private theorem chainS661k16h16_25 : ChainAt true policyS661k16h16 16 16 12496 48848 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 12496) < 48848)

private theorem chainS661k16h16_15 : ChainAt true policyS661k16h16 16 16 46462 0 1000000 :=
  ChainAt.split (mid:=48848) (ChainAt.cons partS661k16h16_16 (ChainAt.cons partS661k16h16_17 (ChainAt.cons partS661k16h16_18 (ChainAt.cons partS661k16h16_19 (ChainAt.cons partS661k16h16_20 (ChainAt.endAt partS661k16h16_21)))))) (ChainAt.cons partS661k16h16_22 (ChainAt.cons partS661k16h16_23 (ChainAt.cons partS661k16h16_24 (chainS661k16h16_25))))

private theorem chainS661k16h16_13 : ChainAt true policyS661k16h16 16 16 47078 0 1000000 :=
  ChainAt.cons partS661k16h16_13 (ChainAt.cons partS661k16h16_14 (chainS661k16h16_15))

private theorem coverS661k16h16 : Covers true policyS661k16h16 16 16 :=
  ChainAt.cons partS661k16h16_0 (ChainAt.cons partS661k16h16_1 (ChainAt.cons partS661k16h16_2 (ChainAt.cons partS661k16h16_3 (ChainAt.cons partS661k16h16_4 (ChainAt.cons partS661k16h16_5 (ChainAt.cons partS661k16h16_6 (ChainAt.cons partS661k16h16_7 (ChainAt.cons partS661k16h16_8 (ChainAt.cons partS661k16h16_9 (ChainAt.cons partS661k16h16_10 (ChainAt.cons partS661k16h16_11 (ChainAt.cons partS661k16h16_12 (chainS661k16h16_13)))))))))))))

theorem rangeS661k16h16 : Section true 661 689 16 16 :=
  section_of (p:=9436) (u:=98619) (P:=39979) coverS661k16h16 tollS661k16h16 gainS661k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
