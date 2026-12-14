module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 813 to 824, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW813k17h17 : Mid.Policy := ⟨813, 824, 3, 2, 7609, 96006, false⟩

private theorem gainW813k17h17 : WorstPoint.Gram.checkGain false 17 38182 813 12 = true := by
  decide +kernel

private theorem tollW813k17h17 : WorstPoint.hitToll policyW813k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW813k17h17_0 : entry false policyW813k17h17 17 17 254000 120384 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_1 : entry false policyW813k17h17 17 17 120384 88033 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_2 : entry false policyW813k17h17 17 17 88033 66322 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_3 : entry false policyW813k17h17 17 17 66322 53385 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_4 : entry false policyW813k17h17 17 17 53385 45170 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_5 : entry false policyW813k17h17 17 17 45170 40127 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_6 : entry false policyW813k17h17 17 17 40127 36940 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_7 : entry false policyW813k17h17 17 17 36940 34915 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_8 : entry false policyW813k17h17 17 17 34915 33579 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_9 : entry false policyW813k17h17 17 17 33579 32776 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_10 : entry false policyW813k17h17 17 17 32776 32163 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_12 : entry false policyW813k17h17 17 17 32163 30037 4 1999 0 33270 = true := by
  decide +kernel

private theorem partW813k17h17_13 : entry false policyW813k17h17 17 17 30037 28895 5 1999 0 33270 = true := by
  decide +kernel

private theorem partW813k17h17_14 : entry false policyW813k17h17 17 17 28895 28061 5 1999 0 33270 = true := by
  decide +kernel

private theorem partW813k17h17_15 : entry false policyW813k17h17 17 17 28061 27256 5 1999 0 33270 = true := by
  decide +kernel

private theorem partW813k17h17_16 : entry false policyW813k17h17 17 17 27256 26686 5 1999 0 33270 = true := by
  decide +kernel

private theorem partW813k17h17_18 : entry false policyW813k17h17 17 17 26686 25252 5 1999 0 16635 = true := by
  decide +kernel

private theorem partW813k17h17_19 : entry false policyW813k17h17 17 17 25252 24231 5 1999 0 16635 = true := by
  decide +kernel

private theorem partW813k17h17_20 : entry false policyW813k17h17 17 17 24231 23207 4 1000 0 16635 = true := by
  decide +kernel

private theorem partW813k17h17_21 : entry false policyW813k17h17 17 17 23207 19768 4 1000 0 16635 = true := by
  decide +kernel

private theorem partW813k17h17_22 : entry false policyW813k17h17 17 17 19768 10665 4 1000 0 16635 = true := by
  decide +kernel

private theorem partW813k17h17_23 : entry false policyW813k17h17 17 17 10665 0 2 1000 0 16635 = true := by
  decide +kernel

private theorem partW813k17h17_24 : entry false policyW813k17h17 17 17 26686 25488 5 1999 16635 33270 = true := by
  decide +kernel

private theorem partW813k17h17_25 : entry false policyW813k17h17 17 17 25488 24658 5 1999 16635 33270 = true := by
  decide +kernel

private theorem partW813k17h17_26 : entry false policyW813k17h17 17 17 24658 23876 5 1999 16635 33270 = true := by
  decide +kernel

private theorem partW813k17h17_27 : entry false policyW813k17h17 17 17 23876 22767 4 1000 16635 33270 = true := by
  decide +kernel

private theorem partW813k17h17_28 : entry false policyW813k17h17 17 17 22767 19093 4 1000 16635 33270 = true := by
  decide +kernel

private theorem partW813k17h17_29 : entry false policyW813k17h17 17 17 19093 9275 4 1000 16635 33270 = true := by
  decide +kernel

private theorem partW813k17h17_30 : entry false policyW813k17h17 17 17 9275 0 2 1000 16635 33270 = true := by
  decide +kernel

private theorem chainW813k17h17_17 : ChainAt false policyW813k17h17 17 17 26686 0 33270 :=
  ChainAt.split (mid:=16635) (ChainAt.cons partW813k17h17_18 (ChainAt.cons partW813k17h17_19 (ChainAt.cons partW813k17h17_20 (ChainAt.cons partW813k17h17_21 (ChainAt.cons partW813k17h17_22 (ChainAt.endAt partW813k17h17_23)))))) (ChainAt.cons partW813k17h17_24 (ChainAt.cons partW813k17h17_25 (ChainAt.cons partW813k17h17_26 (ChainAt.cons partW813k17h17_27 (ChainAt.cons partW813k17h17_28 (ChainAt.cons partW813k17h17_29 (ChainAt.endAt partW813k17h17_30)))))))

private theorem chainW813k17h17_13 : ChainAt false policyW813k17h17 17 17 30037 0 33270 :=
  ChainAt.cons partW813k17h17_13 (ChainAt.cons partW813k17h17_14 (ChainAt.cons partW813k17h17_15 (ChainAt.cons partW813k17h17_16 (chainW813k17h17_17))))

private theorem partW813k17h17_31 : entry false policyW813k17h17 17 17 32163 30562 5 1999 33270 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_32 : entry false policyW813k17h17 17 17 30562 29030 5 1999 33270 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_33 : entry false policyW813k17h17 17 17 29030 27530 5 1999 33270 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_34 : entry false policyW813k17h17 17 17 27530 25915 5 1999 33270 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_35 : entry false policyW813k17h17 17 17 25915 24337 5 1999 33270 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_36 : entry false policyW813k17h17 17 17 24337 22784 5 1999 33270 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_37 : entry false policyW813k17h17 17 17 22784 18675 4 1000 33270 1000000 = true := by
  decide +kernel

private theorem partW813k17h17_38 : entry false policyW813k17h17 17 17 18675 6604 4 1000 33270 1000000 = true := by
  decide +kernel

private theorem chainW813k17h17_39 : ChainAt false policyW813k17h17 17 17 6604 33270 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 6604) < 33270)

private theorem chainW813k17h17_32 : ChainAt false policyW813k17h17 17 17 30562 33270 1000000 :=
  ChainAt.cons partW813k17h17_32 (ChainAt.cons partW813k17h17_33 (ChainAt.cons partW813k17h17_34 (ChainAt.cons partW813k17h17_35 (ChainAt.cons partW813k17h17_36 (ChainAt.cons partW813k17h17_37 (ChainAt.cons partW813k17h17_38 (chainW813k17h17_39)))))))

private theorem chainW813k17h17_11 : ChainAt false policyW813k17h17 17 17 32163 0 1000000 :=
  ChainAt.split (mid:=33270) (ChainAt.cons partW813k17h17_12 (chainW813k17h17_13)) (ChainAt.cons partW813k17h17_31 (chainW813k17h17_32))

private theorem coverW813k17h17 : Covers false policyW813k17h17 17 17 :=
  ChainAt.cons partW813k17h17_0 (ChainAt.cons partW813k17h17_1 (ChainAt.cons partW813k17h17_2 (ChainAt.cons partW813k17h17_3 (ChainAt.cons partW813k17h17_4 (ChainAt.cons partW813k17h17_5 (ChainAt.cons partW813k17h17_6 (ChainAt.cons partW813k17h17_7 (ChainAt.cons partW813k17h17_8 (ChainAt.cons partW813k17h17_9 (ChainAt.cons partW813k17h17_10 (chainW813k17h17_11)))))))))))

theorem rangeW813k17h17 : Section false 813 824 17 17 :=
  section_of (p:=7609) (u:=96006) (P:=38182) coverW813k17h17 tollW813k17h17 gainW813k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
