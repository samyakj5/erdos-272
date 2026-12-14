module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 12 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k12h13 : Mid.Policy := ⟨632, 689, 8, 5, 8778, 94452, false⟩

private theorem gainS632k12h13 : WorstPoint.Gram.checkGain true 12 28494 632 58 = true := by
  decide +kernel

private theorem tollS632k12h13 : WorstPoint.hitToll policyS632k12h13 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k12h13_0 : entry true policyS632k12h13 12 13 254000 138621 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_1 : entry true policyS632k12h13 12 13 138621 113324 2 1492475 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_2 : entry true policyS632k12h13 12 13 113324 94908 3 1349747 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_3 : entry true policyS632k12h13 12 13 94908 80624 3 1235487 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_4 : entry true policyS632k12h13 12 13 80624 69721 3 1138977 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_5 : entry true policyS632k12h13 12 13 69721 61132 3 1059391 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_6 : entry true policyS632k12h13 12 13 61132 54431 3 992197 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_7 : entry true policyS632k12h13 12 13 54431 49214 3 936421 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_8 : entry true policyS632k12h13 12 13 49214 45196 3 890571 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_9 : entry true policyS632k12h13 12 13 45196 42082 3 853577 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_10 : entry true policyS632k12h13 12 13 42082 39687 3 823757 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_11 : entry true policyS632k12h13 12 13 39687 37776 3 800065 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_12 : entry true policyS632k12h13 12 13 37776 36276 3 780643 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_13 : entry true policyS632k12h13 12 13 36276 35013 3 765053 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_14 : entry true policyS632k12h13 12 13 35013 34019 3 751673 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_15 : entry true policyS632k12h13 12 13 34019 33273 3 740971 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_16 : entry true policyS632k12h13 12 13 33273 32585 3 732837 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_17 : entry true policyS632k12h13 12 13 32585 32043 3 725255 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_18 : entry true policyS632k12h13 12 13 32043 31589 3 719225 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_19 : entry true policyS632k12h13 12 13 31589 31208 3 714133 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_20 : entry true policyS632k12h13 12 13 31208 30898 3 709833 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_21 : entry true policyS632k12h13 12 13 30898 30665 3 706315 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_22 : entry true policyS632k12h13 12 13 30665 30428 4 703659 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_23 : entry true policyS632k12h13 12 13 30428 30149 4 700947 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_24 : entry true policyS632k12h13 12 13 30149 29759 4 697741 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_25 : entry true policyS632k12h13 12 13 29759 29332 4 693233 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_26 : entry true policyS632k12h13 12 13 29332 28747 4 688265 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_27 : entry true policyS632k12h13 12 13 28747 28034 4 681399 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_28 : entry true policyS632k12h13 12 13 28034 27068 4 672937 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_29 : entry true policyS632k12h13 12 13 27068 25885 4 661297 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_30 : entry true policyS632k12h13 12 13 25885 24414 4 646755 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_31 : entry true policyS632k12h13 12 13 24414 22526 4 628201 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_32 : entry true policyS632k12h13 12 13 22526 20134 4 603549 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_33 : entry true policyS632k12h13 12 13 20134 17080 4 570779 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_34 : entry true policyS632k12h13 12 13 17080 13172 4 525963 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_35 : entry true policyS632k12h13 12 13 13172 8178 4 462279 0 1000000 = true := by
  decide +kernel

private theorem partS632k12h13_36 : entry true policyS632k12h13 12 13 8178 0 3 364930 0 1000000 = true := by
  decide +kernel

private theorem chainS632k12h13_27 : ChainAt true policyS632k12h13 12 13 28747 0 1000000 :=
  ChainAt.cons partS632k12h13_27 (ChainAt.cons partS632k12h13_28 (ChainAt.cons partS632k12h13_29 (ChainAt.cons partS632k12h13_30 (ChainAt.cons partS632k12h13_31 (ChainAt.cons partS632k12h13_32 (ChainAt.cons partS632k12h13_33 (ChainAt.cons partS632k12h13_34 (ChainAt.cons partS632k12h13_35 (ChainAt.endAt partS632k12h13_36)))))))))

private theorem chainS632k12h13_13 : ChainAt true policyS632k12h13 12 13 36276 0 1000000 :=
  ChainAt.cons partS632k12h13_13 (ChainAt.cons partS632k12h13_14 (ChainAt.cons partS632k12h13_15 (ChainAt.cons partS632k12h13_16 (ChainAt.cons partS632k12h13_17 (ChainAt.cons partS632k12h13_18 (ChainAt.cons partS632k12h13_19 (ChainAt.cons partS632k12h13_20 (ChainAt.cons partS632k12h13_21 (ChainAt.cons partS632k12h13_22 (ChainAt.cons partS632k12h13_23 (ChainAt.cons partS632k12h13_24 (ChainAt.cons partS632k12h13_25 (ChainAt.cons partS632k12h13_26 (chainS632k12h13_27))))))))))))))

private theorem coverS632k12h13 : Covers true policyS632k12h13 12 13 :=
  ChainAt.cons partS632k12h13_0 (ChainAt.cons partS632k12h13_1 (ChainAt.cons partS632k12h13_2 (ChainAt.cons partS632k12h13_3 (ChainAt.cons partS632k12h13_4 (ChainAt.cons partS632k12h13_5 (ChainAt.cons partS632k12h13_6 (ChainAt.cons partS632k12h13_7 (ChainAt.cons partS632k12h13_8 (ChainAt.cons partS632k12h13_9 (ChainAt.cons partS632k12h13_10 (ChainAt.cons partS632k12h13_11 (ChainAt.cons partS632k12h13_12 (chainS632k12h13_13)))))))))))))

theorem rangeS632k12h13 : Section true 632 689 12 13 :=
  section_of (p:=8778) (u:=94452) (P:=28494) coverS632k12h13 tollS632k12h13 gainS632k12h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
