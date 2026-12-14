module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 604 to 631, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL604k16h16 : Mid.Policy := ⟨604, 631, 29, 16, 9569, 100032, false⟩

private theorem gainextraL604k16h16 : WorstPoint.Gram.checkGain true 15 36867 604 28 = true := by
  decide +kernel

private theorem tollextraL604k16h16 : WorstPoint.crestToll policyextraL604k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL604k16h16_0 : entry false policyextraL604k16h16 16 16 254000 158647 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_1 : entry false policyextraL604k16h16 16 16 158647 137643 3 1597223 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_2 : entry false policyextraL604k16h16 16 16 137643 125954 4 1488013 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_3 : entry false policyextraL604k16h16 16 16 125954 118994 4 1423601 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_4 : entry false policyextraL604k16h16 16 16 118994 105999 4 1383823 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_5 : entry false policyextraL604k16h16 16 16 105999 95130 4 1306301 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_6 : entry false policyextraL604k16h16 16 16 95130 87243 4 1237729 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_7 : entry false policyextraL604k16h16 16 16 87243 81582 4 1185479 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_8 : entry false policyextraL604k16h16 16 16 81582 77636 4 1146505 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_9 : entry false policyextraL604k16h16 16 16 77636 74835 4 1118531 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_10 : entry false policyextraL604k16h16 16 16 74835 72920 4 1098241 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_11 : entry false policyextraL604k16h16 16 16 72920 71675 4 1084151 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_12 : entry false policyextraL604k16h16 16 16 71675 70783 4 1074889 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_13 : entry false policyextraL604k16h16 16 16 70783 70059 4 1068205 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_14 : entry false policyextraL604k16h16 16 16 70059 69533 4 1062749 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_15 : entry false policyextraL604k16h16 16 16 69533 69202 4 1058767 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_16 : entry false policyextraL604k16h16 16 16 69202 68938 4 1056253 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_18 : entry false policyextraL604k16h16 16 16 68938 64315 4 1054243 0 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_19 : entry false policyextraL604k16h16 16 16 64315 61773 4 1018419 0 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_20 : entry false policyextraL604k16h16 16 16 61773 60335 4 998169 0 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_21 : entry false policyextraL604k16h16 16 16 60335 59610 4 986529 0 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_22 : entry false policyextraL604k16h16 16 16 59610 59058 4 980609 0 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_23 : entry false policyextraL604k16h16 16 16 59058 58787 4 976077 0 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_25 : entry false policyextraL604k16h16 16 16 58787 56335 4 973843 0 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_26 : entry false policyextraL604k16h16 16 16 56335 54901 5 953401 0 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_27 : entry false policyextraL604k16h16 16 16 54901 53938 5 941241 0 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_28 : entry false policyextraL604k16h16 16 16 53938 53090 5 932985 0 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_29 : entry false policyextraL604k16h16 16 16 53090 52482 5 925653 0 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_30 : entry false policyextraL604k16h16 16 16 52482 52041 5 920361 0 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_31 : entry false policyextraL604k16h16 16 16 52041 51603 5 916501 0 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_32 : entry false policyextraL604k16h16 16 16 51603 51314 5 912653 0 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_34 : entry false policyextraL604k16h16 16 16 51314 49641 5 910105 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_35 : entry false policyextraL604k16h16 16 16 49641 48424 5 895213 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_36 : entry false policyextraL604k16h16 16 16 48424 47411 5 884221 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_37 : entry false policyextraL604k16h16 16 16 47411 46286 4 892191767154 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_38 : entry false policyextraL604k16h16 16 16 46286 44375 4 897271761838 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_39 : entry false policyextraL604k16h16 16 16 44375 41018 4 905931752546 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_40 : entry false policyextraL604k16h16 16 16 41018 35103 4 921251735368 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_41 : entry false policyextraL604k16h16 16 16 35103 24617 4 948577702008 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_42 : entry false policyextraL604k16h16 16 16 24617 5466 4 998117629710 0 18621 = true := by
  decide +kernel

private theorem partextraL604k16h16_43 : entry false policyextraL604k16h16 16 16 5466 0 2 299730 0 18621 = true := by
  decide +kernel

private theorem chainextraL604k16h16_41 : ChainAt false policyextraL604k16h16 16 16 35103 0 18621 :=
  ChainAt.cons partextraL604k16h16_41 (ChainAt.cons partextraL604k16h16_42 (ChainAt.endAt partextraL604k16h16_43))

private theorem partextraL604k16h16_44 : entry false policyextraL604k16h16 16 16 51314 49641 5 861879 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_45 : entry false policyextraL604k16h16 16 16 49641 48392 5 845405 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_46 : entry false policyextraL604k16h16 16 16 48392 47322 5 832883 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_47 : entry false policyextraL604k16h16 16 16 47322 46437 5 821995 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_48 : entry false policyextraL604k16h16 16 16 46437 45402 4 823923636794 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_49 : entry false policyextraL604k16h16 16 16 45402 43599 4 828547630612 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_50 : entry false policyextraL604k16h16 16 16 43599 40441 4 836631619494 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_51 : entry false policyextraL604k16h16 16 16 40441 34902 4 850877598854 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_52 : entry false policyextraL604k16h16 16 16 34902 24986 4 876147558366 18621 37243 = true := by
  decide +kernel

private theorem partextraL604k16h16_53 : entry false policyextraL604k16h16 16 16 24986 5376 4 543434 18621 37243 = true := by
  decide +kernel

private theorem chainextraL604k16h16_54 : ChainAt false policyextraL604k16h16 16 16 5376 18621 37243 :=
  ChainAt.close (by decide +kernel : min 37243 (Maple.exteriorCost 5376) < 18621)

private theorem chainextraL604k16h16_51 : ChainAt false policyextraL604k16h16 16 16 40441 18621 37243 :=
  ChainAt.cons partextraL604k16h16_51 (ChainAt.cons partextraL604k16h16_52 (ChainAt.cons partextraL604k16h16_53 (chainextraL604k16h16_54)))

private theorem chainextraL604k16h16_33 : ChainAt false policyextraL604k16h16 16 16 51314 0 37243 :=
  ChainAt.split (mid:=18621) (ChainAt.cons partextraL604k16h16_34 (ChainAt.cons partextraL604k16h16_35 (ChainAt.cons partextraL604k16h16_36 (ChainAt.cons partextraL604k16h16_37 (ChainAt.cons partextraL604k16h16_38 (ChainAt.cons partextraL604k16h16_39 (ChainAt.cons partextraL604k16h16_40 (chainextraL604k16h16_41)))))))) (ChainAt.cons partextraL604k16h16_44 (ChainAt.cons partextraL604k16h16_45 (ChainAt.cons partextraL604k16h16_46 (ChainAt.cons partextraL604k16h16_47 (ChainAt.cons partextraL604k16h16_48 (ChainAt.cons partextraL604k16h16_49 (ChainAt.cons partextraL604k16h16_50 (chainextraL604k16h16_51))))))))

private theorem chainextraL604k16h16_27 : ChainAt false policyextraL604k16h16 16 16 54901 0 37243 :=
  ChainAt.cons partextraL604k16h16_27 (ChainAt.cons partextraL604k16h16_28 (ChainAt.cons partextraL604k16h16_29 (ChainAt.cons partextraL604k16h16_30 (ChainAt.cons partextraL604k16h16_31 (ChainAt.cons partextraL604k16h16_32 (chainextraL604k16h16_33))))))

private theorem partextraL604k16h16_55 : entry false policyextraL604k16h16 16 16 58787 56791 5 883595 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_56 : entry false policyextraL604k16h16 16 16 56791 55198 5 863511 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_57 : entry false policyextraL604k16h16 16 16 55198 53921 5 847105 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_58 : entry false policyextraL604k16h16 16 16 53921 52855 5 833697 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_59 : entry false policyextraL604k16h16 16 16 52855 51994 5 822319 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_60 : entry false policyextraL604k16h16 16 16 51994 51180 5 813001 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_61 : entry false policyextraL604k16h16 16 16 51180 50593 5 804081 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_62 : entry false policyextraL604k16h16 16 16 50593 50117 5 797579 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_63 : entry false policyextraL604k16h16 16 16 50117 49745 5 792263 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_64 : entry false policyextraL604k16h16 16 16 49745 49472 5 788083 37243 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_66 : entry false policyextraL604k16h16 16 16 49472 47835 5 784997 37243 55864 = true := by
  decide +kernel

private theorem partextraL604k16h16_67 : entry false policyextraL604k16h16 16 16 47835 46375 5 766211 37243 55864 = true := by
  decide +kernel

private theorem partextraL604k16h16_68 : entry false policyextraL604k16h16 16 16 46375 45125 5 749013 37243 55864 = true := by
  decide +kernel

private theorem partextraL604k16h16_69 : entry false policyextraL604k16h16 16 16 45125 43703 4 757759491686 37243 55864 = true := by
  decide +kernel

private theorem partextraL604k16h16_70 : entry false policyextraL604k16h16 16 16 43703 41184 4 764057480392 37243 55864 = true := by
  decide +kernel

private theorem partextraL604k16h16_71 : entry false policyextraL604k16h16 16 16 41184 36734 4 775267459186 37243 55864 = true := by
  decide +kernel

private theorem partextraL604k16h16_72 : entry false policyextraL604k16h16 16 16 36734 28710 4 795243417188 37243 55864 = true := by
  decide +kernel

private theorem partextraL604k16h16_73 : entry false policyextraL604k16h16 16 16 28710 11729 4 487100 37243 55864 = true := by
  decide +kernel

private theorem chainextraL604k16h16_74 : ChainAt false policyextraL604k16h16 16 16 11729 37243 55864 :=
  ChainAt.close (by decide +kernel : min 55864 (Maple.exteriorCost 11729) < 37243)

private theorem chainextraL604k16h16_71 : ChainAt false policyextraL604k16h16 16 16 41184 37243 55864 :=
  ChainAt.cons partextraL604k16h16_71 (ChainAt.cons partextraL604k16h16_72 (ChainAt.cons partextraL604k16h16_73 (chainextraL604k16h16_74)))

private theorem partextraL604k16h16_75 : entry false policyextraL604k16h16 16 16 49472 46893 5 713327 55864 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_76 : entry false policyextraL604k16h16 16 16 46893 44354 5 677743 55864 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_77 : entry false policyextraL604k16h16 16 16 44354 41978 5 640359 55864 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_78 : entry false policyextraL604k16h16 16 16 41978 38195 4 700231303010 55864 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_79 : entry false policyextraL604k16h16 16 16 38195 30801 4 536076 55864 74486 = true := by
  decide +kernel

private theorem partextraL604k16h16_80 : entry false policyextraL604k16h16 16 16 30801 12829 4 357364 55864 74486 = true := by
  decide +kernel

private theorem chainextraL604k16h16_81 : ChainAt false policyextraL604k16h16 16 16 12829 55864 74486 :=
  ChainAt.close (by decide +kernel : min 74486 (Maple.exteriorCost 12829) < 55864)

private theorem chainextraL604k16h16_80 : ChainAt false policyextraL604k16h16 16 16 30801 55864 74486 :=
  ChainAt.cons partextraL604k16h16_80 (chainextraL604k16h16_81)

private theorem chainextraL604k16h16_65 : ChainAt false policyextraL604k16h16 16 16 49472 37243 74486 :=
  ChainAt.split (mid:=55864) (ChainAt.cons partextraL604k16h16_66 (ChainAt.cons partextraL604k16h16_67 (ChainAt.cons partextraL604k16h16_68 (ChainAt.cons partextraL604k16h16_69 (ChainAt.cons partextraL604k16h16_70 (chainextraL604k16h16_71)))))) (ChainAt.cons partextraL604k16h16_75 (ChainAt.cons partextraL604k16h16_76 (ChainAt.cons partextraL604k16h16_77 (ChainAt.cons partextraL604k16h16_78 (ChainAt.cons partextraL604k16h16_79 (chainextraL604k16h16_80))))))

private theorem chainextraL604k16h16_57 : ChainAt false policyextraL604k16h16 16 16 55198 37243 74486 :=
  ChainAt.cons partextraL604k16h16_57 (ChainAt.cons partextraL604k16h16_58 (ChainAt.cons partextraL604k16h16_59 (ChainAt.cons partextraL604k16h16_60 (ChainAt.cons partextraL604k16h16_61 (ChainAt.cons partextraL604k16h16_62 (ChainAt.cons partextraL604k16h16_63 (ChainAt.cons partextraL604k16h16_64 (chainextraL604k16h16_65))))))))

private theorem chainextraL604k16h16_24 : ChainAt false policyextraL604k16h16 16 16 58787 0 74486 :=
  ChainAt.split (mid:=37243) (ChainAt.cons partextraL604k16h16_25 (ChainAt.cons partextraL604k16h16_26 (chainextraL604k16h16_27))) (ChainAt.cons partextraL604k16h16_55 (ChainAt.cons partextraL604k16h16_56 (chainextraL604k16h16_57)))

private theorem partextraL604k16h16_82 : entry false policyextraL604k16h16 16 16 68938 65025 4 880513 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_83 : entry false policyextraL604k16h16 16 16 65025 62000 4 836131 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_84 : entry false policyextraL604k16h16 16 16 62000 59557 5 799739 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_85 : entry false policyextraL604k16h16 16 16 59557 57016 5 768779 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_86 : entry false policyextraL604k16h16 16 16 57016 54327 5 734833 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_87 : entry false policyextraL604k16h16 16 16 54327 51401 5 696607 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_88 : entry false policyextraL604k16h16 16 16 51401 47974 5 651693 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_89 : entry false policyextraL604k16h16 16 16 47974 43911 5 593301 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_90 : entry false policyextraL604k16h16 16 16 43911 38635 5 511973 74486 1000000 = true := by
  decide +kernel

private theorem partextraL604k16h16_91 : entry false policyextraL604k16h16 16 16 38635 26343 4 644015007854 74486 1000000 = true := by
  decide +kernel

private theorem chainextraL604k16h16_92 : ChainAt false policyextraL604k16h16 16 16 26343 74486 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 26343) < 74486)

private theorem chainextraL604k16h16_91 : ChainAt false policyextraL604k16h16 16 16 38635 74486 1000000 :=
  ChainAt.cons partextraL604k16h16_91 (chainextraL604k16h16_92)

private theorem chainextraL604k16h16_17 : ChainAt false policyextraL604k16h16 16 16 68938 0 1000000 :=
  ChainAt.split (mid:=74486) (ChainAt.cons partextraL604k16h16_18 (ChainAt.cons partextraL604k16h16_19 (ChainAt.cons partextraL604k16h16_20 (ChainAt.cons partextraL604k16h16_21 (ChainAt.cons partextraL604k16h16_22 (ChainAt.cons partextraL604k16h16_23 (chainextraL604k16h16_24))))))) (ChainAt.cons partextraL604k16h16_82 (ChainAt.cons partextraL604k16h16_83 (ChainAt.cons partextraL604k16h16_84 (ChainAt.cons partextraL604k16h16_85 (ChainAt.cons partextraL604k16h16_86 (ChainAt.cons partextraL604k16h16_87 (ChainAt.cons partextraL604k16h16_88 (ChainAt.cons partextraL604k16h16_89 (ChainAt.cons partextraL604k16h16_90 (chainextraL604k16h16_91))))))))))

private theorem chainextraL604k16h16_13 : ChainAt false policyextraL604k16h16 16 16 70783 0 1000000 :=
  ChainAt.cons partextraL604k16h16_13 (ChainAt.cons partextraL604k16h16_14 (ChainAt.cons partextraL604k16h16_15 (ChainAt.cons partextraL604k16h16_16 (chainextraL604k16h16_17))))

private theorem coverextraL604k16h16 : Covers false policyextraL604k16h16 16 16 :=
  ChainAt.cons partextraL604k16h16_0 (ChainAt.cons partextraL604k16h16_1 (ChainAt.cons partextraL604k16h16_2 (ChainAt.cons partextraL604k16h16_3 (ChainAt.cons partextraL604k16h16_4 (ChainAt.cons partextraL604k16h16_5 (ChainAt.cons partextraL604k16h16_6 (ChainAt.cons partextraL604k16h16_7 (ChainAt.cons partextraL604k16h16_8 (ChainAt.cons partextraL604k16h16_9 (ChainAt.cons partextraL604k16h16_10 (ChainAt.cons partextraL604k16h16_11 (ChainAt.cons partextraL604k16h16_12 (chainextraL604k16h16_13)))))))))))))

theorem rangeextraL604k16h16 : Section 604 631 16 16 :=
  section_of (k:=16) (H:=16) (N:=604) (M:=631) (p:=9569) (u:=100032) (P:=36867) coverextraL604k16h16 tollextraL604k16h16 gainextraL604k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
