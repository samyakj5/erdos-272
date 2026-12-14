module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 632 to 646, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL632k16h16 : Mid.Policy := ⟨632, 646, 8, 5, 9350, 99945, false⟩

private theorem gainL632k16h16 : WorstPoint.Gram.checkGain true 15 37486 632 15 = true := by
  decide +kernel

private theorem tollL632k16h16 : WorstPoint.hitToll policyL632k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL632k16h16_0 : entry false policyL632k16h16 16 16 254000 146278 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_1 : entry false policyL632k16h16 16 16 146278 123640 3 1533055 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_2 : entry false policyL632k16h16 16 16 123640 106320 4 1409701 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_3 : entry false policyL632k16h16 16 16 106320 92286 4 1307471 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_4 : entry false policyL632k16h16 16 16 92286 81969 4 1218347 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_5 : entry false policyL632k16h16 16 16 81969 74349 4 1148411 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_6 : entry false policyL632k16h16 16 16 74349 68854 4 1093883 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_7 : entry false policyL632k16h16 16 16 68854 64965 4 1052803 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_8 : entry false policyL632k16h16 16 16 64965 62035 4 1022731 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_9 : entry false policyL632k16h16 16 16 62035 59959 4 999475 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_10 : entry false policyL632k16h16 16 16 59959 58462 4 982663 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_11 : entry false policyL632k16h16 16 16 58462 57350 4 970359 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_12 : entry false policyL632k16h16 16 16 57350 56540 4 961117 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_13 : entry false policyL632k16h16 16 16 56540 55982 4 954327 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_14 : entry false policyL632k16h16 16 16 55982 55512 4 949623 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_15 : entry false policyL632k16h16 16 16 55512 55169 4 945641 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_16 : entry false policyL632k16h16 16 16 55169 54891 4 942725 0 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_18 : entry false policyL632k16h16 16 16 54891 51295 4 940355 0 58289 = true := by
  decide +kernel

private theorem partL632k16h16_19 : entry false policyL632k16h16 16 16 51295 49201 4 909137 0 58289 = true := by
  decide +kernel

private theorem partL632k16h16_20 : entry false policyL632k16h16 16 16 49201 47944 4 890453 0 58289 = true := by
  decide +kernel

private theorem partL632k16h16_21 : entry false policyL632k16h16 16 16 47944 47173 4 879047 0 58289 = true := by
  decide +kernel

private theorem partL632k16h16_22 : entry false policyL632k16h16 16 16 47173 46716 4 871975 0 58289 = true := by
  decide +kernel

private theorem partL632k16h16_23 : entry false policyL632k16h16 16 16 46716 46447 4 867757 0 58289 = true := by
  decide +kernel

private theorem partL632k16h16_25 : entry false policyL632k16h16 16 16 46447 44473 4 865265 0 29144 = true := by
  decide +kernel

private theorem partL632k16h16_26 : entry false policyL632k16h16 16 16 44473 43220 4 846747 0 29144 = true := by
  decide +kernel

private theorem partL632k16h16_27 : entry false policyL632k16h16 16 16 43220 42463 4 834779 0 29144 = true := by
  decide +kernel

private theorem partL632k16h16_28 : entry false policyL632k16h16 16 16 42463 41978 4 827465 0 29144 = true := by
  decide +kernel

private theorem partL632k16h16_29 : entry false policyL632k16h16 16 16 41978 41703 4 822743 0 29144 = true := by
  decide +kernel

private theorem partL632k16h16_31 : entry false policyL632k16h16 16 16 41703 40518 4 820055 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_32 : entry false policyL632k16h16 16 16 40518 39744 4 808365 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_33 : entry false policyL632k16h16 16 16 39744 39298 4 800637 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_34 : entry false policyL632k16h16 16 16 39298 39015 4 796151 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_35 : entry false policyL632k16h16 16 16 39015 38667 4 793290 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_36 : entry false policyL632k16h16 16 16 38667 37879 4 789758 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_37 : entry false policyL632k16h16 16 16 37879 36202 4 781702 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_38 : entry false policyL632k16h16 16 16 36202 32575 4 764274 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_39 : entry false policyL632k16h16 16 16 32575 24633 4 725142 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_40 : entry false policyL632k16h16 16 16 24633 6701 4 630998 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_41 : entry false policyL632k16h16 16 16 6701 0 2 330640 0 14572 = true := by
  decide +kernel

private theorem partL632k16h16_42 : entry false policyL632k16h16 16 16 41703 40459 4 774991 14572 29144 = true := by
  decide +kernel

private theorem partL632k16h16_43 : entry false policyL632k16h16 16 16 40459 39609 4 761467 14572 29144 = true := by
  decide +kernel

private theorem partL632k16h16_44 : entry false policyL632k16h16 16 16 39609 38492 4 752080 14572 29144 = true := by
  decide +kernel

private theorem partL632k16h16_45 : entry false policyL632k16h16 16 16 38492 36059 4 739554 14572 29144 = true := by
  decide +kernel

private theorem partL632k16h16_46 : entry false policyL632k16h16 16 16 36059 30763 4 711474 14572 29144 = true := by
  decide +kernel

private theorem partL632k16h16_47 : entry false policyL632k16h16 16 16 30763 18970 4 645926 14572 29144 = true := by
  decide +kernel

private theorem partL632k16h16_48 : entry false policyL632k16h16 16 16 18970 0 3 465696 14572 29144 = true := by
  decide +kernel

private theorem chainL632k16h16_30 : ChainAt false policyL632k16h16 16 16 41703 0 29144 :=
  ChainAt.split (mid:=14572) (ChainAt.cons partL632k16h16_31 (ChainAt.cons partL632k16h16_32 (ChainAt.cons partL632k16h16_33 (ChainAt.cons partL632k16h16_34 (ChainAt.cons partL632k16h16_35 (ChainAt.cons partL632k16h16_36 (ChainAt.cons partL632k16h16_37 (ChainAt.cons partL632k16h16_38 (ChainAt.cons partL632k16h16_39 (ChainAt.cons partL632k16h16_40 (ChainAt.endAt partL632k16h16_41))))))))))) (ChainAt.cons partL632k16h16_42 (ChainAt.cons partL632k16h16_43 (ChainAt.cons partL632k16h16_44 (ChainAt.cons partL632k16h16_45 (ChainAt.cons partL632k16h16_46 (ChainAt.cons partL632k16h16_47 (ChainAt.endAt partL632k16h16_48)))))))

private theorem chainL632k16h16_27 : ChainAt false policyL632k16h16 16 16 43220 0 29144 :=
  ChainAt.cons partL632k16h16_27 (ChainAt.cons partL632k16h16_28 (ChainAt.cons partL632k16h16_29 (chainL632k16h16_30)))

private theorem partL632k16h16_49 : entry false policyL632k16h16 16 16 46447 44301 4 778007 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_50 : entry false policyL632k16h16 16 16 44301 42811 4 753633 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_51 : entry false policyL632k16h16 16 16 42811 41834 4 736191 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_52 : entry false policyL632k16h16 16 16 41834 41251 4 724505 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_53 : entry false policyL632k16h16 16 16 41251 40758 4 717433 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_54 : entry false policyL632k16h16 16 16 40758 40200 4 711392 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_55 : entry false policyL632k16h16 16 16 40200 38990 4 704486 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_56 : entry false policyL632k16h16 16 16 38990 36333 4 689252 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_57 : entry false policyL632k16h16 16 16 36333 30392 4 654426 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_58 : entry false policyL632k16h16 16 16 30392 16920 4 567964 29144 58289 = true := by
  decide +kernel

private theorem partL632k16h16_59 : entry false policyL632k16h16 16 16 16920 0 2 263888 29144 58289 = true := by
  decide +kernel

private theorem chainL632k16h16_51 : ChainAt false policyL632k16h16 16 16 42811 29144 58289 :=
  ChainAt.cons partL632k16h16_51 (ChainAt.cons partL632k16h16_52 (ChainAt.cons partL632k16h16_53 (ChainAt.cons partL632k16h16_54 (ChainAt.cons partL632k16h16_55 (ChainAt.cons partL632k16h16_56 (ChainAt.cons partL632k16h16_57 (ChainAt.cons partL632k16h16_58 (ChainAt.endAt partL632k16h16_59))))))))

private theorem chainL632k16h16_24 : ChainAt false policyL632k16h16 16 16 46447 0 58289 :=
  ChainAt.split (mid:=29144) (ChainAt.cons partL632k16h16_25 (ChainAt.cons partL632k16h16_26 (chainL632k16h16_27))) (ChainAt.cons partL632k16h16_49 (ChainAt.cons partL632k16h16_50 (chainL632k16h16_51)))

private theorem partL632k16h16_60 : entry false policyL632k16h16 16 16 54891 50683 4 772111 58289 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_61 : entry false policyL632k16h16 16 16 50683 47115 4 718283 58289 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_62 : entry false policyL632k16h16 16 16 47115 44109 4 668523 58289 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_63 : entry false policyL632k16h16 16 16 44109 40579 5 622793 58289 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_64 : entry false policyL632k16h16 16 16 40579 35185 4 563110 58289 1000000 = true := by
  decide +kernel

private theorem partL632k16h16_65 : entry false policyL632k16h16 16 16 35185 21565 4 451800 58289 1000000 = true := by
  decide +kernel

private theorem chainL632k16h16_66 : ChainAt false policyL632k16h16 16 16 21565 58289 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 21565) < 58289)

private theorem chainL632k16h16_17 : ChainAt false policyL632k16h16 16 16 54891 0 1000000 :=
  ChainAt.split (mid:=58289) (ChainAt.cons partL632k16h16_18 (ChainAt.cons partL632k16h16_19 (ChainAt.cons partL632k16h16_20 (ChainAt.cons partL632k16h16_21 (ChainAt.cons partL632k16h16_22 (ChainAt.cons partL632k16h16_23 (chainL632k16h16_24))))))) (ChainAt.cons partL632k16h16_60 (ChainAt.cons partL632k16h16_61 (ChainAt.cons partL632k16h16_62 (ChainAt.cons partL632k16h16_63 (ChainAt.cons partL632k16h16_64 (ChainAt.cons partL632k16h16_65 (chainL632k16h16_66)))))))

private theorem chainL632k16h16_13 : ChainAt false policyL632k16h16 16 16 56540 0 1000000 :=
  ChainAt.cons partL632k16h16_13 (ChainAt.cons partL632k16h16_14 (ChainAt.cons partL632k16h16_15 (ChainAt.cons partL632k16h16_16 (chainL632k16h16_17))))

private theorem coverL632k16h16 : Covers false policyL632k16h16 16 16 :=
  ChainAt.cons partL632k16h16_0 (ChainAt.cons partL632k16h16_1 (ChainAt.cons partL632k16h16_2 (ChainAt.cons partL632k16h16_3 (ChainAt.cons partL632k16h16_4 (ChainAt.cons partL632k16h16_5 (ChainAt.cons partL632k16h16_6 (ChainAt.cons partL632k16h16_7 (ChainAt.cons partL632k16h16_8 (ChainAt.cons partL632k16h16_9 (ChainAt.cons partL632k16h16_10 (ChainAt.cons partL632k16h16_11 (ChainAt.cons partL632k16h16_12 (chainL632k16h16_13)))))))))))))

theorem rangeL632k16h16 : Section 632 646 16 16 :=
  section_of (p:=9350) (u:=99945) (P:=37486) coverL632k16h16 tollL632k16h16 gainL632k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
