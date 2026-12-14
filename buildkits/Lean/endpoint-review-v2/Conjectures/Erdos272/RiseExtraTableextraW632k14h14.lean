module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 689, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW632k14h14 : Mid.Policy := ⟨632, 689, 7, 4, 8778, 94709, false⟩

private theorem gainextraW632k14h14 : WorstPoint.Gram.checkGain false 14 29204 632 58 = true := by
  decide +kernel

private theorem tollextraW632k14h14 : WorstPoint.hitToll policyextraW632k14h14 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraW632k14h14_0 : entry false policyextraW632k14h14 14 14 254000 144786 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_1 : entry false policyextraW632k14h14 14 14 144786 120638 3 1525233 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_2 : entry false policyextraW632k14h14 14 14 120638 100776 3 1392521 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_3 : entry false policyextraW632k14h14 14 14 100776 85675 3 1273011 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_4 : entry false policyextraW632k14h14 14 14 85675 75362 3 1174013 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_5 : entry false policyextraW632k14h14 14 14 75362 67976 3 1101287 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_6 : entry false policyextraW632k14h14 14 14 67976 62722 3 1046091 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_7 : entry false policyextraW632k14h14 14 14 62722 59180 3 1004977 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_8 : entry false policyextraW632k14h14 14 14 59180 56780 3 976279 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_9 : entry false policyextraW632k14h14 14 14 56780 55083 4 956345 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_10 : entry false policyextraW632k14h14 14 14 55083 53521 4 941993 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_11 : entry false policyextraW632k14h14 14 14 53521 51932 4 928587 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_12 : entry false policyextraW632k14h14 14 14 51932 50383 4 914745 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_13 : entry false policyextraW632k14h14 14 14 50383 48905 4 901049 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_14 : entry false policyextraW632k14h14 14 14 48905 47479 4 887781 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_15 : entry false policyextraW632k14h14 14 14 47479 46028 4 874789 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_16 : entry false policyextraW632k14h14 14 14 46028 44712 4 861367 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_17 : entry false policyextraW632k14h14 14 14 44712 43331 4 849011 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_18 : entry false policyextraW632k14h14 14 14 43331 42001 4 835845 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_19 : entry false policyextraW632k14h14 14 14 42001 40729 4 822967 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_20 : entry false policyextraW632k14h14 14 14 40729 39442 4 810459 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_21 : entry false policyextraW632k14h14 14 14 39442 38169 4 797603 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_22 : entry false policyextraW632k14h14 14 14 38169 36798 4 784677 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_23 : entry false policyextraW632k14h14 14 14 36798 35504 4 770515 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_24 : entry false policyextraW632k14h14 14 14 35504 34210 4 756903 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_25 : entry false policyextraW632k14h14 14 14 34210 32800 4 743039 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_26 : entry false policyextraW632k14h14 14 14 32800 31365 4 727633 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_27 : entry false policyextraW632k14h14 14 14 31365 29791 4 711609 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_28 : entry false policyextraW632k14h14 14 14 29791 28226 4 693605 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_29 : entry false policyextraW632k14h14 14 14 28226 26595 4 675225 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_30 : entry false policyextraW632k14h14 14 14 26595 24931 4 655521 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_31 : entry false policyextraW632k14h14 14 14 24931 23201 4 634785 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_32 : entry false policyextraW632k14h14 14 14 23201 21339 4 612477 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_33 : entry false policyextraW632k14h14 14 14 21339 19354 4 587517 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_34 : entry false policyextraW632k14h14 14 14 19354 17266 4 559677 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_35 : entry false policyextraW632k14h14 14 14 17266 15083 4 528803 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_36 : entry false policyextraW632k14h14 14 14 15083 11618 3 494452 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k14h14_37 : entry false policyextraW632k14h14 14 14 11618 0 3 434348 0 1000000 = true := by
  decide +kernel

private theorem chainextraW632k14h14_27 : ChainAt false policyextraW632k14h14 14 14 31365 0 1000000 :=
  ChainAt.cons partextraW632k14h14_27 (ChainAt.cons partextraW632k14h14_28 (ChainAt.cons partextraW632k14h14_29 (ChainAt.cons partextraW632k14h14_30 (ChainAt.cons partextraW632k14h14_31 (ChainAt.cons partextraW632k14h14_32 (ChainAt.cons partextraW632k14h14_33 (ChainAt.cons partextraW632k14h14_34 (ChainAt.cons partextraW632k14h14_35 (ChainAt.cons partextraW632k14h14_36 (ChainAt.endAt partextraW632k14h14_37))))))))))

private theorem chainextraW632k14h14_13 : ChainAt false policyextraW632k14h14 14 14 50383 0 1000000 :=
  ChainAt.cons partextraW632k14h14_13 (ChainAt.cons partextraW632k14h14_14 (ChainAt.cons partextraW632k14h14_15 (ChainAt.cons partextraW632k14h14_16 (ChainAt.cons partextraW632k14h14_17 (ChainAt.cons partextraW632k14h14_18 (ChainAt.cons partextraW632k14h14_19 (ChainAt.cons partextraW632k14h14_20 (ChainAt.cons partextraW632k14h14_21 (ChainAt.cons partextraW632k14h14_22 (ChainAt.cons partextraW632k14h14_23 (ChainAt.cons partextraW632k14h14_24 (ChainAt.cons partextraW632k14h14_25 (ChainAt.cons partextraW632k14h14_26 (chainextraW632k14h14_27))))))))))))))

private theorem coverextraW632k14h14 : Covers false policyextraW632k14h14 14 14 :=
  ChainAt.cons partextraW632k14h14_0 (ChainAt.cons partextraW632k14h14_1 (ChainAt.cons partextraW632k14h14_2 (ChainAt.cons partextraW632k14h14_3 (ChainAt.cons partextraW632k14h14_4 (ChainAt.cons partextraW632k14h14_5 (ChainAt.cons partextraW632k14h14_6 (ChainAt.cons partextraW632k14h14_7 (ChainAt.cons partextraW632k14h14_8 (ChainAt.cons partextraW632k14h14_9 (ChainAt.cons partextraW632k14h14_10 (ChainAt.cons partextraW632k14h14_11 (ChainAt.cons partextraW632k14h14_12 (chainextraW632k14h14_13)))))))))))))

theorem rangeextraW632k14h14 : Section false 632 689 14 14 :=
  section_of (p:=8778) (u:=94709) (P:=29204) coverextraW632k14h14 tollextraW632k14h14 gainextraW632k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
