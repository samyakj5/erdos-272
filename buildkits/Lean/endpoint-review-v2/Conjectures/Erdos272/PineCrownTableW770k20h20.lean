module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 770 to 784, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW770k20h20 : Mid.Policy := ⟨770, 784, 8, 5, 8837, 98318, false⟩

private theorem gainW770k20h20 : WorstPoint.Gram.checkGain false 20 43832 770 15 = true := by
  decide +kernel

private theorem tollW770k20h20 : WorstPoint.hitToll policyW770k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW770k20h20_0 : entry false policyW770k20h20 20 20 254000 139727 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_1 : entry false policyW770k20h20 20 20 139727 120502 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_2 : entry false policyW770k20h20 20 20 120502 105990 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_3 : entry false policyW770k20h20 20 20 105990 96629 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_4 : entry false policyW770k20h20 20 20 96629 91144 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_5 : entry false policyW770k20h20 20 20 91144 88043 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_6 : entry false policyW770k20h20 20 20 88043 86404 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_7 : entry false policyW770k20h20 20 20 86404 85206 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_8 : entry false policyW770k20h20 20 20 85206 84598 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_9 : entry false policyW770k20h20 20 20 84598 84271 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_11 : entry false policyW770k20h20 20 20 84271 79516 5 1999 0 92902 = true := by
  decide +kernel

private theorem partW770k20h20_12 : entry false policyW770k20h20 20 20 79516 75348 5 1201563 0 92902 = true := by
  decide +kernel

private theorem partW770k20h20_13 : entry false policyW770k20h20 20 20 75348 73126 5 1133399 0 92902 = true := by
  decide +kernel

private theorem partW770k20h20_14 : entry false policyW770k20h20 20 20 73126 72047 5 1105339 0 92902 = true := by
  decide +kernel

private theorem partW770k20h20_15 : entry false policyW770k20h20 20 20 72047 71486 5 1092905 0 92902 = true := by
  decide +kernel

private theorem partW770k20h20_16 : entry false policyW770k20h20 20 20 71486 71150 5 1086691 0 92902 = true := by
  decide +kernel

private theorem partW770k20h20_18 : entry false policyW770k20h20 20 20 71150 68472 5 1083043 0 46451 = true := by
  decide +kernel

private theorem partW770k20h20_19 : entry false policyW770k20h20 20 20 68472 65861 5 1055698 0 46451 = true := by
  decide +kernel

private theorem partW770k20h20_20 : entry false policyW770k20h20 20 20 65861 62031 5 1031436 0 46451 = true := by
  decide +kernel

private theorem partW770k20h20_21 : entry false policyW770k20h20 20 20 62031 56257 5 999042 0 46451 = true := by
  decide +kernel

private theorem partW770k20h20_22 : entry false policyW770k20h20 20 20 56257 47507 5 951544 0 46451 = true := by
  decide +kernel

private theorem partW770k20h20_23 : entry false policyW770k20h20 20 20 47507 33554 5 874646 0 46451 = true := by
  decide +kernel

private theorem partW770k20h20_24 : entry false policyW770k20h20 20 20 33554 9686 5 735512 0 46451 = true := by
  decide +kernel

private theorem partW770k20h20_25 : entry false policyW770k20h20 20 20 9686 0 2 396470 0 46451 = true := by
  decide +kernel

private theorem partW770k20h20_26 : entry false policyW770k20h20 20 20 71150 70409 5 1083043 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_27 : entry false policyW770k20h20 20 20 70409 69698 5 1075185 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_28 : entry false policyW770k20h20 20 20 69698 69328 5 1067863 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_29 : entry false policyW770k20h20 20 20 69328 68833 5 1064134 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_30 : entry false policyW770k20h20 20 20 68833 68029 5 1059224 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_31 : entry false policyW770k20h20 20 20 68029 66816 5 1051432 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_32 : entry false policyW770k20h20 20 20 66816 65045 5 1040074 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_33 : entry false policyW770k20h20 20 20 65045 62366 5 1024246 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_34 : entry false policyW770k20h20 20 20 62366 58231 5 1001748 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_35 : entry false policyW770k20h20 20 20 58231 51883 5 968046 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_36 : entry false policyW770k20h20 20 20 51883 41766 5 913914 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_37 : entry false policyW770k20h20 20 20 41766 24605 5 820270 46451 92902 = true := by
  decide +kernel

private theorem partW770k20h20_38 : entry false policyW770k20h20 20 20 24605 0 3 630240 46451 92902 = true := by
  decide +kernel

private theorem chainW770k20h20_35 : ChainAt false policyW770k20h20 20 20 58231 46451 92902 :=
  ChainAt.cons partW770k20h20_35 (ChainAt.cons partW770k20h20_36 (ChainAt.cons partW770k20h20_37 (ChainAt.endAt partW770k20h20_38)))

private theorem chainW770k20h20_17 : ChainAt false policyW770k20h20 20 20 71150 0 92902 :=
  ChainAt.split (mid:=46451) (ChainAt.cons partW770k20h20_18 (ChainAt.cons partW770k20h20_19 (ChainAt.cons partW770k20h20_20 (ChainAt.cons partW770k20h20_21 (ChainAt.cons partW770k20h20_22 (ChainAt.cons partW770k20h20_23 (ChainAt.cons partW770k20h20_24 (ChainAt.endAt partW770k20h20_25)))))))) (ChainAt.cons partW770k20h20_26 (ChainAt.cons partW770k20h20_27 (ChainAt.cons partW770k20h20_28 (ChainAt.cons partW770k20h20_29 (ChainAt.cons partW770k20h20_30 (ChainAt.cons partW770k20h20_31 (ChainAt.cons partW770k20h20_32 (ChainAt.cons partW770k20h20_33 (ChainAt.cons partW770k20h20_34 (chainW770k20h20_35))))))))))

private theorem chainW770k20h20_13 : ChainAt false policyW770k20h20 20 20 75348 0 92902 :=
  ChainAt.cons partW770k20h20_13 (ChainAt.cons partW770k20h20_14 (ChainAt.cons partW770k20h20_15 (ChainAt.cons partW770k20h20_16 (chainW770k20h20_17))))

private theorem partW770k20h20_39 : entry false policyW770k20h20 20 20 84271 82988 5 1999 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_40 : entry false policyW770k20h20 20 20 82988 82272 5 1999 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_41 : entry false policyW770k20h20 20 20 82272 80284 5 1286547 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_42 : entry false policyW770k20h20 20 20 80284 78653 5 1218563 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_43 : entry false policyW770k20h20 20 20 78653 77334 5 1184809 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_44 : entry false policyW770k20h20 20 20 77334 76520 5 1162395 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_45 : entry false policyW770k20h20 20 20 76520 75944 5 1149947 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_46 : entry false policyW770k20h20 20 20 75944 75577 5 1141633 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_47 : entry false policyW770k20h20 20 20 75577 75340 5 1136521 92902 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_49 : entry false policyW770k20h20 20 20 75340 73398 5 1133291 92902 128528 = true := by
  decide +kernel

private theorem partW770k20h20_50 : entry false policyW770k20h20 20 20 73398 72392 5 1108583 92902 128528 = true := by
  decide +kernel

private theorem partW770k20h20_51 : entry false policyW770k20h20 20 20 72392 71732 5 1096809 92902 128528 = true := by
  decide +kernel

private theorem partW770k20h20_52 : entry false policyW770k20h20 20 20 71732 71373 5 1089395 92902 128528 = true := by
  decide +kernel

private theorem partW770k20h20_53 : entry false policyW770k20h20 20 20 71373 71142 5 1085457 92902 128528 = true := by
  decide +kernel

private theorem partW770k20h20_55 : entry false policyW770k20h20 20 20 71142 69612 5 1082957 92902 110715 = true := by
  decide +kernel

private theorem partW770k20h20_56 : entry false policyW770k20h20 20 20 69612 68533 5 1066993 92902 110715 = true := by
  decide +kernel

private theorem partW770k20h20_57 : entry false policyW770k20h20 20 20 68533 66969 5 1056290 92902 110715 = true := by
  decide +kernel

private theorem partW770k20h20_58 : entry false policyW770k20h20 20 20 66969 64567 5 1041482 92902 110715 = true := by
  decide +kernel

private theorem partW770k20h20_59 : entry false policyW770k20h20 20 20 64567 60836 5 1020112 92902 110715 = true := by
  decide +kernel

private theorem partW770k20h20_60 : entry false policyW770k20h20 20 20 60836 54783 5 989400 92902 110715 = true := by
  decide +kernel

private theorem partW770k20h20_61 : entry false policyW770k20h20 20 20 54783 44856 5 939032 92902 110715 = true := by
  decide +kernel

private theorem partW770k20h20_62 : entry false policyW770k20h20 20 20 44856 24819 5 849970 92902 110715 = true := by
  decide +kernel

private theorem chainW770k20h20_63 : ChainAt false policyW770k20h20 20 20 24819 92902 110715 :=
  ChainAt.close (by decide +kernel : min 110715 (Maple.exteriorCost 24819) < 92902)

private theorem chainW770k20h20_55 : ChainAt false policyW770k20h20 20 20 71142 92902 110715 :=
  ChainAt.cons partW770k20h20_55 (ChainAt.cons partW770k20h20_56 (ChainAt.cons partW770k20h20_57 (ChainAt.cons partW770k20h20_58 (ChainAt.cons partW770k20h20_59 (ChainAt.cons partW770k20h20_60 (ChainAt.cons partW770k20h20_61 (ChainAt.cons partW770k20h20_62 (chainW770k20h20_63))))))))

private theorem partW770k20h20_64 : entry false policyW770k20h20 20 20 71142 69781 5 1082957 110715 128528 = true := by
  decide +kernel

private theorem partW770k20h20_65 : entry false policyW770k20h20 20 20 69781 68587 5 1068707 110715 128528 = true := by
  decide +kernel

private theorem partW770k20h20_66 : entry false policyW770k20h20 20 20 68587 66960 5 1056816 110715 128528 = true := by
  decide +kernel

private theorem partW770k20h20_67 : entry false policyW770k20h20 20 20 66960 64390 5 1041400 110715 128528 = true := by
  decide +kernel

private theorem partW770k20h20_68 : entry false policyW770k20h20 20 20 64390 60252 5 1018596 110715 128528 = true := by
  decide +kernel

private theorem partW770k20h20_69 : entry false policyW770k20h20 20 20 60252 53189 5 984652 110715 128528 = true := by
  decide +kernel

private theorem partW770k20h20_70 : entry false policyW770k20h20 20 20 53189 38704 5 925310 110715 128528 = true := by
  decide +kernel

private theorem chainW770k20h20_71 : ChainAt false policyW770k20h20 20 20 38704 110715 128528 :=
  ChainAt.close (by decide +kernel : min 128528 (Maple.exteriorCost 38704) < 110715)

private theorem chainW770k20h20_64 : ChainAt false policyW770k20h20 20 20 71142 110715 128528 :=
  ChainAt.cons partW770k20h20_64 (ChainAt.cons partW770k20h20_65 (ChainAt.cons partW770k20h20_66 (ChainAt.cons partW770k20h20_67 (ChainAt.cons partW770k20h20_68 (ChainAt.cons partW770k20h20_69 (ChainAt.cons partW770k20h20_70 (chainW770k20h20_71)))))))

private theorem chainW770k20h20_54 : ChainAt false policyW770k20h20 20 20 71142 92902 128528 :=
  ChainAt.split (mid:=110715) (chainW770k20h20_55) (chainW770k20h20_64)

private theorem partW770k20h20_72 : entry false policyW770k20h20 20 20 75340 73405 5 1133291 128528 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_73 : entry false policyW770k20h20 20 20 73405 71946 5 1108667 128528 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_74 : entry false policyW770k20h20 20 20 71946 70630 5 1091775 128528 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_75 : entry false policyW770k20h20 20 20 70630 68998 5 1077503 128528 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_76 : entry false policyW770k20h20 20 20 68998 67187 5 1060850 128528 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_77 : entry false policyW770k20h20 20 20 67187 63892 5 1043500 128528 1000000 = true := by
  decide +kernel

private theorem partW770k20h20_78 : entry false policyW770k20h20 20 20 63892 57476 5 1014368 128528 1000000 = true := by
  decide +kernel

private theorem chainW770k20h20_79 : ChainAt false policyW770k20h20 20 20 57476 128528 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 57476) < 128528)

private theorem chainW770k20h20_78 : ChainAt false policyW770k20h20 20 20 63892 128528 1000000 :=
  ChainAt.cons partW770k20h20_78 (chainW770k20h20_79)

private theorem chainW770k20h20_48 : ChainAt false policyW770k20h20 20 20 75340 92902 1000000 :=
  ChainAt.split (mid:=128528) (ChainAt.cons partW770k20h20_49 (ChainAt.cons partW770k20h20_50 (ChainAt.cons partW770k20h20_51 (ChainAt.cons partW770k20h20_52 (ChainAt.cons partW770k20h20_53 (chainW770k20h20_54)))))) (ChainAt.cons partW770k20h20_72 (ChainAt.cons partW770k20h20_73 (ChainAt.cons partW770k20h20_74 (ChainAt.cons partW770k20h20_75 (ChainAt.cons partW770k20h20_76 (ChainAt.cons partW770k20h20_77 (chainW770k20h20_78)))))))

private theorem chainW770k20h20_41 : ChainAt false policyW770k20h20 20 20 82272 92902 1000000 :=
  ChainAt.cons partW770k20h20_41 (ChainAt.cons partW770k20h20_42 (ChainAt.cons partW770k20h20_43 (ChainAt.cons partW770k20h20_44 (ChainAt.cons partW770k20h20_45 (ChainAt.cons partW770k20h20_46 (ChainAt.cons partW770k20h20_47 (chainW770k20h20_48)))))))

private theorem chainW770k20h20_10 : ChainAt false policyW770k20h20 20 20 84271 0 1000000 :=
  ChainAt.split (mid:=92902) (ChainAt.cons partW770k20h20_11 (ChainAt.cons partW770k20h20_12 (chainW770k20h20_13))) (ChainAt.cons partW770k20h20_39 (ChainAt.cons partW770k20h20_40 (chainW770k20h20_41)))

private theorem coverW770k20h20 : Covers false policyW770k20h20 20 20 :=
  ChainAt.cons partW770k20h20_0 (ChainAt.cons partW770k20h20_1 (ChainAt.cons partW770k20h20_2 (ChainAt.cons partW770k20h20_3 (ChainAt.cons partW770k20h20_4 (ChainAt.cons partW770k20h20_5 (ChainAt.cons partW770k20h20_6 (ChainAt.cons partW770k20h20_7 (ChainAt.cons partW770k20h20_8 (ChainAt.cons partW770k20h20_9 (chainW770k20h20_10))))))))))

theorem rangeW770k20h20 : Section false 770 784 20 20 :=
  section_of (p:=8837) (u:=98318) (P:=43832) coverW770k20h20 tollW770k20h20 gainW770k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
