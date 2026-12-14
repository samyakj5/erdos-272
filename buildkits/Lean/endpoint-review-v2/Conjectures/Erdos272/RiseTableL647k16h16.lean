module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 647 to 660, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL647k16h16 : Mid.Policy := ⟨647, 660, 8, 5, 9113, 99626, false⟩

private theorem gainL647k16h16 : WorstPoint.Gram.checkGain true 15 37423 647 14 = true := by
  decide +kernel

private theorem tollL647k16h16 : WorstPoint.hitToll policyL647k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL647k16h16_0 : entry false policyL647k16h16 16 16 254000 143081 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_1 : entry false policyL647k16h16 16 16 143081 119126 3 1516243 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_2 : entry false policyL647k16h16 16 16 119126 99639 4 1383787 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_3 : entry false policyL647k16h16 16 16 99639 84728 4 1265827 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_4 : entry false policyL647k16h16 16 16 84728 74084 4 1167525 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_5 : entry false policyL647k16h16 16 16 74084 66151 4 1091937 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_6 : entry false policyL647k16h16 16 16 66151 60437 4 1031995 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_7 : entry false policyL647k16h16 16 16 60437 56308 4 986559 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_8 : entry false policyL647k16h16 16 16 56308 53350 4 952375 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_9 : entry false policyL647k16h16 16 16 53350 51142 4 927107 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_10 : entry false policyL647k16h16 16 16 51142 49546 4 907785 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_11 : entry false policyL647k16h16 16 16 49546 48312 4 893559 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_12 : entry false policyL647k16h16 16 16 48312 47479 4 882401 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_13 : entry false policyL647k16h16 16 16 47479 46833 4 874789 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_14 : entry false policyL647k16h16 16 16 46833 46391 4 868839 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_15 : entry false policyL647k16h16 16 16 46391 46077 4 864745 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_16 : entry false policyL647k16h16 16 16 46077 45839 4 861825 0 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_18 : entry false policyL647k16h16 16 16 45839 42838 4 859603 0 48158 = true := by
  decide +kernel

private theorem partL647k16h16_19 : entry false policyL647k16h16 16 16 42838 40940 4 831095 0 48158 = true := by
  decide +kernel

private theorem partL647k16h16_20 : entry false policyL647k16h16 16 16 40940 39797 4 812547 0 48158 = true := by
  decide +kernel

private theorem partL647k16h16_21 : entry false policyL647k16h16 16 16 39797 38960 4 801169 0 48158 = true := by
  decide +kernel

private theorem partL647k16h16_22 : entry false policyL647k16h16 16 16 38960 38399 4 792733 0 48158 = true := by
  decide +kernel

private theorem partL647k16h16_23 : entry false policyL647k16h16 16 16 38399 38079 4 787029 0 48158 = true := by
  decide +kernel

private theorem partL647k16h16_25 : entry false policyL647k16h16 16 16 38079 36439 4 783755 0 24079 = true := by
  decide +kernel

private theorem partL647k16h16_26 : entry false policyL647k16h16 16 16 36439 34422 4 766762 0 24079 = true := by
  decide +kernel

private theorem partL647k16h16_27 : entry false policyL647k16h16 16 16 34422 30020 4 745328 0 24079 = true := by
  decide +kernel

private theorem partL647k16h16_28 : entry false policyL647k16h16 16 16 30020 20161 4 696252 0 24079 = true := by
  decide +kernel

private theorem partL647k16h16_29 : entry false policyL647k16h16 16 16 20161 0 3 571158 0 24079 = true := by
  decide +kernel

private theorem chainL647k16h16_27 : ChainAt false policyL647k16h16 16 16 34422 0 24079 :=
  ChainAt.cons partL647k16h16_27 (ChainAt.cons partL647k16h16_28 (ChainAt.endAt partL647k16h16_29))

private theorem partL647k16h16_30 : entry false policyL647k16h16 16 16 38079 35176 4 698624 24079 48158 = true := by
  decide +kernel

private theorem partL647k16h16_31 : entry false policyL647k16h16 16 16 35176 28652 4 661690 24079 48158 = true := by
  decide +kernel

private theorem partL647k16h16_32 : entry false policyL647k16h16 16 16 28652 13700 4 569162 24079 48158 = true := by
  decide +kernel

private theorem partL647k16h16_33 : entry false policyL647k16h16 16 16 13700 0 2 221322 24079 48158 = true := by
  decide +kernel

private theorem chainL647k16h16_32 : ChainAt false policyL647k16h16 16 16 28652 24079 48158 :=
  ChainAt.cons partL647k16h16_32 (ChainAt.endAt partL647k16h16_33)

private theorem chainL647k16h16_24 : ChainAt false policyL647k16h16 16 16 38079 0 48158 :=
  ChainAt.split (mid:=24079) (ChainAt.cons partL647k16h16_25 (ChainAt.cons partL647k16h16_26 (chainL647k16h16_27))) (ChainAt.cons partL647k16h16_30 (ChainAt.cons partL647k16h16_31 (chainL647k16h16_32)))

private theorem partL647k16h16_34 : entry false policyL647k16h16 16 16 45839 41857 4 697379 48158 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_35 : entry false policyL647k16h16 16 16 41857 37956 5 641481 48158 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_36 : entry false policyL647k16h16 16 16 37956 31429 4 580462 48158 1000000 = true := by
  decide +kernel

private theorem partL647k16h16_37 : entry false policyL647k16h16 16 16 31429 14966 4 455714 48158 1000000 = true := by
  decide +kernel

private theorem chainL647k16h16_38 : ChainAt false policyL647k16h16 16 16 14966 48158 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 14966) < 48158)

private theorem chainL647k16h16_17 : ChainAt false policyL647k16h16 16 16 45839 0 1000000 :=
  ChainAt.split (mid:=48158) (ChainAt.cons partL647k16h16_18 (ChainAt.cons partL647k16h16_19 (ChainAt.cons partL647k16h16_20 (ChainAt.cons partL647k16h16_21 (ChainAt.cons partL647k16h16_22 (ChainAt.cons partL647k16h16_23 (chainL647k16h16_24))))))) (ChainAt.cons partL647k16h16_34 (ChainAt.cons partL647k16h16_35 (ChainAt.cons partL647k16h16_36 (ChainAt.cons partL647k16h16_37 (chainL647k16h16_38)))))

private theorem chainL647k16h16_13 : ChainAt false policyL647k16h16 16 16 47479 0 1000000 :=
  ChainAt.cons partL647k16h16_13 (ChainAt.cons partL647k16h16_14 (ChainAt.cons partL647k16h16_15 (ChainAt.cons partL647k16h16_16 (chainL647k16h16_17))))

private theorem coverL647k16h16 : Covers false policyL647k16h16 16 16 :=
  ChainAt.cons partL647k16h16_0 (ChainAt.cons partL647k16h16_1 (ChainAt.cons partL647k16h16_2 (ChainAt.cons partL647k16h16_3 (ChainAt.cons partL647k16h16_4 (ChainAt.cons partL647k16h16_5 (ChainAt.cons partL647k16h16_6 (ChainAt.cons partL647k16h16_7 (ChainAt.cons partL647k16h16_8 (ChainAt.cons partL647k16h16_9 (ChainAt.cons partL647k16h16_10 (ChainAt.cons partL647k16h16_11 (ChainAt.cons partL647k16h16_12 (chainL647k16h16_13)))))))))))))

theorem rangeL647k16h16 : Section 647 660 16 16 :=
  section_of (p:=9113) (u:=99626) (P:=37423) coverL647k16h16 tollL647k16h16 gainL647k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
