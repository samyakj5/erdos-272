module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 475 to 499, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP475k15h15 : Mid.Policy := ⟨475, 499, 36, 15, 11793, 97997, false⟩

private theorem gainP475k15h15 : WorstPoint.Gram.checkGain false 15 29147 475 25 = true := by
  decide +kernel

private theorem tollP475k15h15 : WorstPoint.crestToll policyP475k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP475k15h15_1 : entry false policyP475k15h15 15 15 254000 238358 3 1999 0 500000 = true := by
  decide +kernel

private theorem partP475k15h15_2 : entry false policyP475k15h15 15 15 238358 234064 3 1957879 0 500000 = true := by
  decide +kernel

private theorem partP475k15h15_3 : entry false policyP475k15h15 15 15 234064 230857 3 1940209 0 500000 = true := by
  decide +kernel

private theorem partP475k15h15_4 : entry false policyP475k15h15 15 15 230857 229602 3 1926905 0 500000 = true := by
  decide +kernel

private theorem partP475k15h15_6 : entry false policyP475k15h15 15 15 229602 214547 3 1921675 0 250000 = true := by
  decide +kernel

private theorem partP475k15h15_7 : entry false policyP475k15h15 15 15 214547 200719 3 5451863221 0 250000 = true := by
  decide +kernel

private theorem partP475k15h15_8 : entry false policyP475k15h15 15 15 200719 192688 3 5251802319 0 250000 = true := by
  decide +kernel

private theorem partP475k15h15_9 : entry false policyP475k15h15 15 15 192688 188609 3 5051765901 0 250000 = true := by
  decide +kernel

private theorem partP475k15h15_10 : entry false policyP475k15h15 15 15 188609 186093 3 5051747217 0 250000 = true := by
  decide +kernel

private theorem partP475k15h15_12 : entry false policyP475k15h15 15 15 186093 172180 3 4851735391 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_13 : entry false policyP475k15h15 15 15 172180 159449 3 4649669433 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_14 : entry false policyP475k15h15 15 15 159449 149703 3 4451606695 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_15 : entry false policyP475k15h15 15 15 149703 142153 4 4451557111 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_16 : entry false policyP475k15h15 15 15 142153 135670 4 4451517579 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_17 : entry false policyP475k15h15 15 15 135670 130469 4 4451482789 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_18 : entry false policyP475k15h15 15 15 130469 125995 4 4451454271 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_19 : entry false policyP475k15h15 15 15 125995 122087 4 4451429283 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_20 : entry false policyP475k15h15 15 15 122087 113009 4 4451407091 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_21 : entry false policyP475k15h15 15 15 113009 101965 4 4451354125 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_22 : entry false policyP475k15h15 15 15 101965 93558 4 4651286931 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_23 : entry false policyP475k15h15 15 15 93558 87645 4 4673233165 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_24 : entry false policyP475k15h15 15 15 87645 82886 4 4673193869 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_25 : entry false policyP475k15h15 15 15 82886 79929 4 4673161271 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_26 : entry false policyP475k15h15 15 15 79929 77940 4 4673140543 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_27 : entry false policyP475k15h15 15 15 77940 76570 4 4673126383 0 125000 = true := by
  decide +kernel

private theorem partP475k15h15_29 : entry false policyP475k15h15 15 15 76570 69806 4 4473116325 0 62500 = true := by
  decide +kernel

private theorem partP475k15h15_30 : entry false policyP475k15h15 15 15 69806 64612 5 4473066307 0 62500 = true := by
  decide +kernel

private theorem partP475k15h15_31 : entry false policyP475k15h15 15 15 64612 60182 5 4493026249 0 62500 = true := by
  decide +kernel

private theorem partP475k15h15_32 : entry false policyP475k15h15 15 15 60182 56646 5 4492990775 0 62500 = true := by
  decide +kernel

private theorem partP475k15h15_33 : entry false policyP475k15h15 15 15 56646 54027 5 4492961511 0 62500 = true := by
  decide +kernel

private theorem partP475k15h15_34 : entry false policyP475k15h15 15 15 54027 51972 5 4494939245 0 62500 = true := by
  decide +kernel

private theorem partP475k15h15_35 : entry false policyP475k15h15 15 15 51972 50535 5 4494921391 0 62500 = true := by
  decide +kernel

private theorem partP475k15h15_36 : entry false policyP475k15h15 15 15 50535 49297 5 4494908695 0 62500 = true := by
  decide +kernel

private theorem partP475k15h15_38 : entry false policyP475k15h15 15 15 49297 45378 5 4292897411 0 31250 = true := by
  decide +kernel

private theorem partP475k15h15_39 : entry false policyP475k15h15 15 15 45378 42490 5 4292861379 0 31250 = true := by
  decide +kernel

private theorem partP475k15h15_40 : entry false policyP475k15h15 15 15 42490 40191 5 4292833819 0 31250 = true := by
  decide +kernel

private theorem partP475k15h15_41 : entry false policyP475k15h15 15 15 40191 38200 4 884651691558 0 31250 = true := by
  decide +kernel

private theorem partP475k15h15_42 : entry false policyP475k15h15 15 15 38200 34909 4 893613680406 0 31250 = true := by
  decide +kernel

private theorem partP475k15h15_43 : entry false policyP475k15h15 15 15 34909 28936 4 752360 0 31250 = true := by
  decide +kernel

private theorem partP475k15h15_44 : entry false policyP475k15h15 15 15 28936 16707 4 685424 0 31250 = true := by
  decide +kernel

private theorem partP475k15h15_45 : entry false policyP475k15h15 15 15 16707 0 3 522024 0 31250 = true := by
  decide +kernel

private theorem chainP475k15h15_41 : ChainAt false policyP475k15h15 15 15 40191 0 31250 :=
  ChainAt.cons partP475k15h15_41 (ChainAt.cons partP475k15h15_42 (ChainAt.cons partP475k15h15_43 (ChainAt.cons partP475k15h15_44 (ChainAt.endAt partP475k15h15_45))))

private theorem partP475k15h15_46 : entry false policyP475k15h15 15 15 49297 43566 5 4494808649 31250 62500 = true := by
  decide +kernel

private theorem partP475k15h15_47 : entry false policyP475k15h15 15 15 43566 39269 5 4694743733 31250 62500 = true := by
  decide +kernel

private theorem partP475k15h15_48 : entry false policyP475k15h15 15 15 39269 36093 4 685732 31250 62500 = true := by
  decide +kernel

private theorem partP475k15h15_49 : entry false policyP475k15h15 15 15 36093 29742 4 643170 31250 62500 = true := by
  decide +kernel

private theorem partP475k15h15_50 : entry false policyP475k15h15 15 15 29742 16717 4 546852 31250 62500 = true := by
  decide +kernel

private theorem partP475k15h15_51 : entry false policyP475k15h15 15 15 16717 0 3 213714 31250 62500 = true := by
  decide +kernel

private theorem chainP475k15h15_49 : ChainAt false policyP475k15h15 15 15 36093 31250 62500 :=
  ChainAt.cons partP475k15h15_49 (ChainAt.cons partP475k15h15_50 (ChainAt.endAt partP475k15h15_51))

private theorem chainP475k15h15_37 : ChainAt false policyP475k15h15 15 15 49297 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP475k15h15_38 (ChainAt.cons partP475k15h15_39 (ChainAt.cons partP475k15h15_40 (chainP475k15h15_41)))) (ChainAt.cons partP475k15h15_46 (ChainAt.cons partP475k15h15_47 (ChainAt.cons partP475k15h15_48 (chainP475k15h15_49))))

private theorem partP475k15h15_52 : entry false policyP475k15h15 15 15 76570 67798 4 4672995339 62500 125000 = true := by
  decide +kernel

private theorem partP475k15h15_53 : entry false policyP475k15h15 15 15 67798 61495 5 4874909727 62500 125000 = true := by
  decide +kernel

private theorem partP475k15h15_54 : entry false policyP475k15h15 15 15 61495 56019 5 4894841681 62500 125000 = true := by
  decide +kernel

private theorem partP475k15h15_55 : entry false policyP475k15h15 15 15 56019 50613 5 4894776713 62500 125000 = true := by
  decide +kernel

private theorem partP475k15h15_56 : entry false policyP475k15h15 15 15 50613 44702 5 4694705163 62500 125000 = true := by
  decide +kernel

private theorem partP475k15h15_57 : entry false policyP475k15h15 15 15 44702 37732 5 4694615171 62500 125000 = true := by
  decide +kernel

private theorem partP475k15h15_58 : entry false policyP475k15h15 15 15 37732 29673 4 475452 62500 125000 = true := by
  decide +kernel

private theorem chainP475k15h15_59 : ChainAt false policyP475k15h15 15 15 29673 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 29673) < 62500)

private theorem chainP475k15h15_28 : ChainAt false policyP475k15h15 15 15 76570 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP475k15h15_29 (ChainAt.cons partP475k15h15_30 (ChainAt.cons partP475k15h15_31 (ChainAt.cons partP475k15h15_32 (ChainAt.cons partP475k15h15_33 (ChainAt.cons partP475k15h15_34 (ChainAt.cons partP475k15h15_35 (ChainAt.cons partP475k15h15_36 (chainP475k15h15_37))))))))) (ChainAt.cons partP475k15h15_52 (ChainAt.cons partP475k15h15_53 (ChainAt.cons partP475k15h15_54 (ChainAt.cons partP475k15h15_55 (ChainAt.cons partP475k15h15_56 (ChainAt.cons partP475k15h15_57 (ChainAt.cons partP475k15h15_58 (chainP475k15h15_59))))))))

private theorem chainP475k15h15_27 : ChainAt false policyP475k15h15 15 15 77940 0 125000 :=
  ChainAt.cons partP475k15h15_27 (chainP475k15h15_28)

private theorem chainP475k15h15_13 : ChainAt false policyP475k15h15 15 15 172180 0 125000 :=
  ChainAt.cons partP475k15h15_13 (ChainAt.cons partP475k15h15_14 (ChainAt.cons partP475k15h15_15 (ChainAt.cons partP475k15h15_16 (ChainAt.cons partP475k15h15_17 (ChainAt.cons partP475k15h15_18 (ChainAt.cons partP475k15h15_19 (ChainAt.cons partP475k15h15_20 (ChainAt.cons partP475k15h15_21 (ChainAt.cons partP475k15h15_22 (ChainAt.cons partP475k15h15_23 (ChainAt.cons partP475k15h15_24 (ChainAt.cons partP475k15h15_25 (ChainAt.cons partP475k15h15_26 (chainP475k15h15_27))))))))))))))

private theorem partP475k15h15_60 : entry false policyP475k15h15 15 15 186093 167601 3 4851688133 125000 250000 = true := by
  decide +kernel

private theorem partP475k15h15_61 : entry false policyP475k15h15 15 15 167601 151158 3 4651580301 125000 250000 = true := by
  decide +kernel

private theorem partP475k15h15_62 : entry false policyP475k15h15 15 15 151158 134197 4 4651476627 125000 250000 = true := by
  decide +kernel

private theorem partP475k15h15_63 : entry false policyP475k15h15 15 15 134197 115654 4 4651359493 125000 250000 = true := by
  decide +kernel

private theorem partP475k15h15_64 : entry false policyP475k15h15 15 15 115654 101031 4 4851215343 125000 250000 = true := by
  decide +kernel

private theorem partP475k15h15_65 : entry false policyP475k15h15 15 15 101031 88054 4 5053084067 125000 250000 = true := by
  decide +kernel

private theorem partP475k15h15_66 : entry false policyP475k15h15 15 15 88054 75010 4 5074946635 125000 250000 = true := by
  decide +kernel

private theorem partP475k15h15_67 : entry false policyP475k15h15 15 15 75010 60377 5 4874772379 125000 250000 = true := by
  decide +kernel

private theorem partP475k15h15_68 : entry false policyP475k15h15 15 15 60377 43794 5 423917 125000 250000 = true := by
  decide +kernel

private theorem chainP475k15h15_69 : ChainAt false policyP475k15h15 15 15 43794 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 43794) < 125000)

private theorem chainP475k15h15_61 : ChainAt false policyP475k15h15 15 15 167601 125000 250000 :=
  ChainAt.cons partP475k15h15_61 (ChainAt.cons partP475k15h15_62 (ChainAt.cons partP475k15h15_63 (ChainAt.cons partP475k15h15_64 (ChainAt.cons partP475k15h15_65 (ChainAt.cons partP475k15h15_66 (ChainAt.cons partP475k15h15_67 (ChainAt.cons partP475k15h15_68 (chainP475k15h15_69))))))))

private theorem chainP475k15h15_11 : ChainAt false policyP475k15h15 15 15 186093 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP475k15h15_12 (chainP475k15h15_13)) (ChainAt.cons partP475k15h15_60 (chainP475k15h15_61))

private theorem partP475k15h15_70 : entry false policyP475k15h15 15 15 229602 204139 3 1891953 250000 500000 = true := by
  decide +kernel

private theorem partP475k15h15_71 : entry false policyP475k15h15 15 15 204139 186225 3 5451741803 250000 500000 = true := by
  decide +kernel

private theorem partP475k15h15_72 : entry false policyP475k15h15 15 15 186225 175459 3 5251619125 250000 500000 = true := by
  decide +kernel

private theorem partP475k15h15_73 : entry false policyP475k15h15 15 15 175459 155182 3 5051538325 250000 500000 = true := by
  decide +kernel

private theorem partP475k15h15_74 : entry false policyP475k15h15 15 15 155182 135818 4 1361105 250000 500000 = true := by
  decide +kernel

private theorem partP475k15h15_75 : entry false policyP475k15h15 15 15 135818 112969 4 1155455 250000 500000 = true := by
  decide +kernel

private theorem partP475k15h15_76 : entry false policyP475k15h15 15 15 112969 83845 4 744801 250000 500000 = true := by
  decide +kernel

private theorem chainP475k15h15_77 : ChainAt false policyP475k15h15 15 15 83845 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 83845) < 250000)

private theorem chainP475k15h15_5 : ChainAt false policyP475k15h15 15 15 229602 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP475k15h15_6 (ChainAt.cons partP475k15h15_7 (ChainAt.cons partP475k15h15_8 (ChainAt.cons partP475k15h15_9 (ChainAt.cons partP475k15h15_10 (chainP475k15h15_11)))))) (ChainAt.cons partP475k15h15_70 (ChainAt.cons partP475k15h15_71 (ChainAt.cons partP475k15h15_72 (ChainAt.cons partP475k15h15_73 (ChainAt.cons partP475k15h15_74 (ChainAt.cons partP475k15h15_75 (ChainAt.cons partP475k15h15_76 (chainP475k15h15_77))))))))

private theorem partP475k15h15_78 : entry false policyP475k15h15 15 15 254000 217063 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP475k15h15_79 : entry false policyP475k15h15 15 15 217063 174463 4 1692757 500000 1000000 = true := by
  decide +kernel

private theorem chainP475k15h15_80 : ChainAt false policyP475k15h15 15 15 174463 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 174463) < 500000)

private theorem chainP475k15h15_0 : ChainAt false policyP475k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP475k15h15_1 (ChainAt.cons partP475k15h15_2 (ChainAt.cons partP475k15h15_3 (ChainAt.cons partP475k15h15_4 (chainP475k15h15_5))))) (ChainAt.cons partP475k15h15_78 (ChainAt.cons partP475k15h15_79 (chainP475k15h15_80)))

private theorem coverP475k15h15 : Covers false policyP475k15h15 15 15 :=
  chainP475k15h15_0

theorem rangeP475k15h15 : Section false 475 499 15 15 :=
  section_of (N:=475) (M:=499) (k:=15) (H:=15) (p:=11793) (u:=97997) (P:=29147) coverP475k15h15 tollP475k15h15 gainP475k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
