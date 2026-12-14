module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 604 to 631, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL604k20h20 : Mid.Policy := ⟨604, 631, 8, 5, 11014, 104482, false⟩

private theorem gainL604k20h20 : WorstPoint.Gram.checkGain true 19 48099 604 28 = true := by
  decide +kernel

private theorem tollL604k20h20 : WorstPoint.crestToll policyL604k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL604k20h20_0 : entry false policyL604k20h20 20 20 254000 176081 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_1 : entry false policyL604k20h20 20 20 176081 165370 5 1681993 0 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_2 : entry false policyL604k20h20 20 20 165370 160097 5 1630141 0 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_3 : entry false policyL604k20h20 20 20 160097 157398 5 1603997 0 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_4 : entry false policyL604k20h20 20 20 157398 156031 5 1590449 0 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_5 : entry false policyL604k20h20 20 20 156031 155416 5 1583543 0 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_6 : entry false policyL604k20h20 20 20 155416 155126 5 1580425 0 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_8 : entry false policyL604k20h20 20 20 155126 145001 5 1578953 0 191984 = true := by
  decide +kernel

private theorem partL604k20h20_9 : entry false policyL604k20h20 20 20 145001 141128 5 1526671 0 191984 = true := by
  decide +kernel

private theorem partL604k20h20_10 : entry false policyL604k20h20 20 20 141128 139701 5 1506193 0 191984 = true := by
  decide +kernel

private theorem partL604k20h20_11 : entry false policyL604k20h20 20 20 139701 139216 5 1498575 0 191984 = true := by
  decide +kernel

private theorem partL604k20h20_13 : entry false policyL604k20h20 20 20 139216 132097 5 1495979 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_14 : entry false policyL604k20h20 20 20 132097 126044 5 482075939392 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_15 : entry false policyL604k20h20 20 20 126044 119758 5 504355927972 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_16 : entry false policyL604k20h20 20 20 119758 109888 5 527737915490 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_17 : entry false policyL604k20h20 20 20 109888 97745 5 564977894462 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_18 : entry false policyL604k20h20 20 20 97745 84017 5 611719865796 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_19 : entry false policyL604k20h20 20 20 84017 68687 5 665877828814 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_20 : entry false policyL604k20h20 20 20 68687 50185 5 1051840 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_21 : entry false policyL604k20h20 20 20 50185 25499 5 899592 0 95992 = true := by
  decide +kernel

private theorem partL604k20h20_22 : entry false policyL604k20h20 20 20 25499 0 3 642248 0 95992 = true := by
  decide +kernel

private theorem chainL604k20h20_13 : ChainAt false policyL604k20h20 20 20 139216 0 95992 :=
  ChainAt.cons partL604k20h20_13 (ChainAt.cons partL604k20h20_14 (ChainAt.cons partL604k20h20_15 (ChainAt.cons partL604k20h20_16 (ChainAt.cons partL604k20h20_17 (ChainAt.cons partL604k20h20_18 (ChainAt.cons partL604k20h20_19 (ChainAt.cons partL604k20h20_20 (ChainAt.cons partL604k20h20_21 (ChainAt.endAt partL604k20h20_22)))))))))

private theorem partL604k20h20_23 : entry false policyL604k20h20 20 20 139216 132032 5 1418761 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_24 : entry false policyL604k20h20 20 20 132032 128047 5 1370841 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_25 : entry false policyL604k20h20 20 20 128047 125396 5 149319492712 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_26 : entry false policyL604k20h20 20 20 125396 122601 5 158717483484 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_27 : entry false policyL604k20h20 20 20 122601 119670 5 168669473460 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_28 : entry false policyL604k20h20 20 20 119670 116304 5 179151462598 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_29 : entry false policyL604k20h20 20 20 116304 112669 5 191251449658 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_30 : entry false policyL604k20h20 20 20 112669 108591 5 204393435080 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_31 : entry false policyL604k20h20 20 20 108591 104040 5 219229417906 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_32 : entry false policyL604k20h20 20 20 104040 98156 5 1161706 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_33 : entry false policyL604k20h20 20 20 98156 90680 5 1111692 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_34 : entry false policyL604k20h20 20 20 90680 81138 5 1043906 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_35 : entry false policyL604k20h20 20 20 81138 67767 5 948576 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_36 : entry false policyL604k20h20 20 20 67767 47320 5 789796 95992 191984 = true := by
  decide +kernel

private theorem partL604k20h20_37 : entry false policyL604k20h20 20 20 47320 9046 5 455652812522 95992 191984 = true := by
  decide +kernel

private theorem chainL604k20h20_38 : ChainAt false policyL604k20h20 20 20 9046 95992 191984 :=
  ChainAt.close (by decide +kernel : min 191984 (Maple.exteriorCost 9046) < 95992)

private theorem chainL604k20h20_37 : ChainAt false policyL604k20h20 20 20 47320 95992 191984 :=
  ChainAt.cons partL604k20h20_37 (chainL604k20h20_38)

private theorem chainL604k20h20_23 : ChainAt false policyL604k20h20 20 20 139216 95992 191984 :=
  ChainAt.cons partL604k20h20_23 (ChainAt.cons partL604k20h20_24 (ChainAt.cons partL604k20h20_25 (ChainAt.cons partL604k20h20_26 (ChainAt.cons partL604k20h20_27 (ChainAt.cons partL604k20h20_28 (ChainAt.cons partL604k20h20_29 (ChainAt.cons partL604k20h20_30 (ChainAt.cons partL604k20h20_31 (ChainAt.cons partL604k20h20_32 (ChainAt.cons partL604k20h20_33 (ChainAt.cons partL604k20h20_34 (ChainAt.cons partL604k20h20_35 (ChainAt.cons partL604k20h20_36 (chainL604k20h20_37))))))))))))))

private theorem chainL604k20h20_12 : ChainAt false policyL604k20h20 20 20 139216 0 191984 :=
  ChainAt.split (mid:=95992) (chainL604k20h20_13) (chainL604k20h20_23)

private theorem partL604k20h20_39 : entry false policyL604k20h20 20 20 155126 147060 5 1433221 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_40 : entry false policyL604k20h20 20 20 147060 141230 5 1369579 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_41 : entry false policyL604k20h20 20 20 141230 136911 5 1320883 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_42 : entry false policyL604k20h20 20 20 136911 133732 5 1283101 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_43 : entry false policyL604k20h20 20 20 133732 131475 5 1254239 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_44 : entry false policyL604k20h20 20 20 131475 129659 5 1233151 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_45 : entry false policyL604k20h20 20 20 129659 128188 5 1215793 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_46 : entry false policyL604k20h20 20 20 128188 127141 5 1201463 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_47 : entry false policyL604k20h20 20 20 127141 126258 5 1191107 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_48 : entry false policyL604k20h20 20 20 126258 125625 5 1182267 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_49 : entry false policyL604k20h20 20 20 125625 125115 5 1175871 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_50 : entry false policyL604k20h20 20 20 125115 124750 5 1170679 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_51 : entry false policyL604k20h20 20 20 124750 124493 5 1166941 191984 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_53 : entry false policyL604k20h20 20 20 124493 119915 5 1164298 191984 241723 = true := by
  decide +kernel

private theorem partL604k20h20_54 : entry false policyL604k20h20 20 20 119915 114376 5 1115626 191984 241723 = true := by
  decide +kernel

private theorem partL604k20h20_55 : entry false policyL604k20h20 20 20 114376 107849 5 1051990 191984 241723 = true := by
  decide +kernel

private theorem partL604k20h20_56 : entry false policyL604k20h20 20 20 107849 99211 5 968120 191984 241723 = true := by
  decide +kernel

private theorem partL604k20h20_57 : entry false policyL604k20h20 20 20 99211 85157 5 833500 191984 241723 = true := by
  decide +kernel

private theorem chainL604k20h20_58 : ChainAt false policyL604k20h20 20 20 85157 191984 241723 :=
  ChainAt.close (by decide +kernel : min 241723 (Maple.exteriorCost 85157) < 191984)

private theorem partL604k20h20_59 : entry false policyL604k20h20 20 20 124493 118980 5 1027165 241723 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_60 : entry false policyL604k20h20 20 20 118980 109823 5 938196 241723 1000000 = true := by
  decide +kernel

private theorem partL604k20h20_61 : entry false policyL604k20h20 20 20 109823 91346 5 725922 241723 1000000 = true := by
  decide +kernel

private theorem chainL604k20h20_62 : ChainAt false policyL604k20h20 20 20 91346 241723 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 91346) < 241723)

private theorem chainL604k20h20_52 : ChainAt false policyL604k20h20 20 20 124493 191984 1000000 :=
  ChainAt.split (mid:=241723) (ChainAt.cons partL604k20h20_53 (ChainAt.cons partL604k20h20_54 (ChainAt.cons partL604k20h20_55 (ChainAt.cons partL604k20h20_56 (ChainAt.cons partL604k20h20_57 (chainL604k20h20_58)))))) (ChainAt.cons partL604k20h20_59 (ChainAt.cons partL604k20h20_60 (ChainAt.cons partL604k20h20_61 (chainL604k20h20_62))))

private theorem chainL604k20h20_44 : ChainAt false policyL604k20h20 20 20 131475 191984 1000000 :=
  ChainAt.cons partL604k20h20_44 (ChainAt.cons partL604k20h20_45 (ChainAt.cons partL604k20h20_46 (ChainAt.cons partL604k20h20_47 (ChainAt.cons partL604k20h20_48 (ChainAt.cons partL604k20h20_49 (ChainAt.cons partL604k20h20_50 (ChainAt.cons partL604k20h20_51 (chainL604k20h20_52))))))))

private theorem chainL604k20h20_7 : ChainAt false policyL604k20h20 20 20 155126 0 1000000 :=
  ChainAt.split (mid:=191984) (ChainAt.cons partL604k20h20_8 (ChainAt.cons partL604k20h20_9 (ChainAt.cons partL604k20h20_10 (ChainAt.cons partL604k20h20_11 (chainL604k20h20_12))))) (ChainAt.cons partL604k20h20_39 (ChainAt.cons partL604k20h20_40 (ChainAt.cons partL604k20h20_41 (ChainAt.cons partL604k20h20_42 (ChainAt.cons partL604k20h20_43 (chainL604k20h20_44))))))

private theorem coverL604k20h20 : Covers false policyL604k20h20 20 20 :=
  ChainAt.cons partL604k20h20_0 (ChainAt.cons partL604k20h20_1 (ChainAt.cons partL604k20h20_2 (ChainAt.cons partL604k20h20_3 (ChainAt.cons partL604k20h20_4 (ChainAt.cons partL604k20h20_5 (ChainAt.cons partL604k20h20_6 (chainL604k20h20_7)))))))

theorem rangeL604k20h20 : Section 604 631 20 20 :=
  section_of (p:=11014) (u:=104482) (P:=48099) coverL604k20h20 tollL604k20h20 gainL604k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
