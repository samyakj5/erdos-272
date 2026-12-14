module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 488 to 499, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP488k17h17 : Mid.Policy := ⟨488, 499, 36, 17, 12049, 100307, false⟩

private theorem gainP488k17h17 : WorstPoint.Gram.checkGain false 17 33758 488 12 = true := by
  decide +kernel

private theorem tollP488k17h17 : WorstPoint.crestToll policyP488k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP488k17h17_1 : entry false policyP488k17h17 17 17 254000 235030 4 1999 0 500000 = true := by
  decide +kernel

private theorem partP488k17h17_2 : entry false policyP488k17h17 17 17 235030 225909 4 6055950251 0 500000 = true := by
  decide +kernel

private theorem partP488k17h17_3 : entry false policyP488k17h17 17 17 225909 219543 4 6051912247 0 500000 = true := by
  decide +kernel

private theorem partP488k17h17_4 : entry false policyP488k17h17 17 17 219543 215757 4 5853885071 0 500000 = true := by
  decide +kernel

private theorem partP488k17h17_5 : entry false policyP488k17h17 17 17 215757 213634 4 5853868841 0 500000 = true := by
  decide +kernel

private theorem partP488k17h17_7 : entry false policyP488k17h17 17 17 213634 199133 4 5653859477 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_8 : entry false policyP488k17h17 17 17 199133 189836 4 5451795425 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_9 : entry false policyP488k17h17 17 17 189836 184797 4 5251753059 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_10 : entry false policyP488k17h17 17 17 184797 177653 4 5251729773 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_11 : entry false policyP488k17h17 17 17 177653 173080 4 5253696211 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_12 : entry false policyP488k17h17 17 17 173080 169108 4 5051674167 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_13 : entry false policyP488k17h17 17 17 169108 166645 4 5051654961 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_14 : entry false policyP488k17h17 17 17 166645 164979 4 5051642939 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_15 : entry false policyP488k17h17 17 17 164979 163681 4 5051634757 0 250000 = true := by
  decide +kernel

private theorem partP488k17h17_17 : entry false policyP488k17h17 17 17 163681 151422 4 4851628153 0 125000 = true := by
  decide +kernel

private theorem partP488k17h17_18 : entry false policyP488k17h17 17 17 151422 142638 4 4851566371 0 125000 = true := by
  decide +kernel

private theorem partP488k17h17_19 : entry false policyP488k17h17 17 17 142638 136580 4 4851520549 0 125000 = true := by
  decide +kernel

private theorem partP488k17h17_20 : entry false policyP488k17h17 17 17 136580 131877 4 4851488121 0 125000 = true := by
  decide +kernel

private theorem partP488k17h17_21 : entry false policyP488k17h17 17 17 131877 128223 4 4651462247 0 125000 = true := by
  decide +kernel

private theorem partP488k17h17_22 : entry false policyP488k17h17 17 17 128223 126166 4 4853442183 0 125000 = true := by
  decide +kernel

private theorem partP488k17h17_24 : entry false policyP488k17h17 17 17 126166 115851 5 4653430449 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_25 : entry false policyP488k17h17 17 17 115851 104143 5 4673371149 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_26 : entry false policyP488k17h17 17 17 104143 94121 5 4875300723 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_27 : entry false policyP488k17h17 17 17 94121 86473 5 4875237041 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_28 : entry false policyP488k17h17 17 17 86473 81190 5 4695185947 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_29 : entry false policyP488k17h17 17 17 81190 76731 5 656511801266 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_30 : entry false policyP488k17h17 17 17 76731 70743 5 674335787350 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_31 : entry false policyP488k17h17 17 17 70743 63082 5 698525767428 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_32 : entry false policyP488k17h17 17 17 63082 53497 5 729917739562 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_33 : entry false policyP488k17h17 17 17 53497 40681 5 930178 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_34 : entry false policyP488k17h17 17 17 40681 22175 4 811782 0 62500 = true := by
  decide +kernel

private theorem partP488k17h17_35 : entry false policyP488k17h17 17 17 22175 0 3 600652 0 62500 = true := by
  decide +kernel

private theorem chainP488k17h17_27 : ChainAt false policyP488k17h17 17 17 94121 0 62500 :=
  ChainAt.cons partP488k17h17_27 (ChainAt.cons partP488k17h17_28 (ChainAt.cons partP488k17h17_29 (ChainAt.cons partP488k17h17_30 (ChainAt.cons partP488k17h17_31 (ChainAt.cons partP488k17h17_32 (ChainAt.cons partP488k17h17_33 (ChainAt.cons partP488k17h17_34 (ChainAt.endAt partP488k17h17_35))))))))

private theorem partP488k17h17_36 : entry false policyP488k17h17 17 17 126166 109027 5 4873373535 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_37 : entry false policyP488k17h17 17 17 109027 95980 5 4873257397 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_38 : entry false policyP488k17h17 17 17 95980 85774 5 5075160407 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_39 : entry false policyP488k17h17 17 17 85774 78330 5 5095077439 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_40 : entry false policyP488k17h17 17 17 78330 73457 5 5095011969 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_41 : entry false policyP488k17h17 17 17 73457 70046 5 4894966123 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_42 : entry false policyP488k17h17 17 17 70046 65574 5 927724 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_43 : entry false policyP488k17h17 17 17 65574 59164 5 881538 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_44 : entry false policyP488k17h17 17 17 59164 50013 5 809890 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_45 : entry false policyP488k17h17 17 17 50013 34122 5 691992 62500 125000 = true := by
  decide +kernel

private theorem partP488k17h17_46 : entry false policyP488k17h17 17 17 34122 3623 5 378148 62500 125000 = true := by
  decide +kernel

private theorem chainP488k17h17_47 : ChainAt false policyP488k17h17 17 17 3623 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 3623) < 62500)

private theorem chainP488k17h17_39 : ChainAt false policyP488k17h17 17 17 85774 62500 125000 :=
  ChainAt.cons partP488k17h17_39 (ChainAt.cons partP488k17h17_40 (ChainAt.cons partP488k17h17_41 (ChainAt.cons partP488k17h17_42 (ChainAt.cons partP488k17h17_43 (ChainAt.cons partP488k17h17_44 (ChainAt.cons partP488k17h17_45 (ChainAt.cons partP488k17h17_46 (chainP488k17h17_47))))))))

private theorem chainP488k17h17_23 : ChainAt false policyP488k17h17 17 17 126166 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP488k17h17_24 (ChainAt.cons partP488k17h17_25 (ChainAt.cons partP488k17h17_26 (chainP488k17h17_27)))) (ChainAt.cons partP488k17h17_36 (ChainAt.cons partP488k17h17_37 (ChainAt.cons partP488k17h17_38 (chainP488k17h17_39))))

private theorem partP488k17h17_48 : entry false policyP488k17h17 17 17 163681 146732 4 5053556741 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_49 : entry false policyP488k17h17 17 17 146732 128702 4 5053447577 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_50 : entry false policyP488k17h17 17 17 128702 116131 5 5053319173 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_51 : entry false policyP488k17h17 17 17 116131 106059 5 5275219753 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_52 : entry false policyP488k17h17 17 17 106059 96873 5 5275131737 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_53 : entry false policyP488k17h17 17 17 96873 87665 5 5275042879 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_54 : entry false policyP488k17h17 17 17 87665 78613 5 5274942287 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_55 : entry false policyP488k17h17 17 17 78613 69936 5 5094826053 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_56 : entry false policyP488k17h17 17 17 69936 60619 5 681002 125000 250000 = true := by
  decide +kernel

private theorem partP488k17h17_57 : entry false policyP488k17h17 17 17 60619 40603 5 276048711060 125000 250000 = true := by
  decide +kernel

private theorem chainP488k17h17_58 : ChainAt false policyP488k17h17 17 17 40603 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 40603) < 125000)

private theorem chainP488k17h17_16 : ChainAt false policyP488k17h17 17 17 163681 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP488k17h17_17 (ChainAt.cons partP488k17h17_18 (ChainAt.cons partP488k17h17_19 (ChainAt.cons partP488k17h17_20 (ChainAt.cons partP488k17h17_21 (ChainAt.cons partP488k17h17_22 (chainP488k17h17_23))))))) (ChainAt.cons partP488k17h17_48 (ChainAt.cons partP488k17h17_49 (ChainAt.cons partP488k17h17_50 (ChainAt.cons partP488k17h17_51 (ChainAt.cons partP488k17h17_52 (ChainAt.cons partP488k17h17_53 (ChainAt.cons partP488k17h17_54 (ChainAt.cons partP488k17h17_55 (ChainAt.cons partP488k17h17_56 (ChainAt.cons partP488k17h17_57 (chainP488k17h17_58)))))))))))

private theorem chainP488k17h17_13 : ChainAt false policyP488k17h17 17 17 169108 0 250000 :=
  ChainAt.cons partP488k17h17_13 (ChainAt.cons partP488k17h17_14 (ChainAt.cons partP488k17h17_15 (chainP488k17h17_16)))

private theorem partP488k17h17_59 : entry false policyP488k17h17 17 17 213634 189890 4 1796569 250000 500000 = true := by
  decide +kernel

private theorem partP488k17h17_60 : entry false policyP488k17h17 17 17 189890 174521 4 5455645463 250000 500000 = true := by
  decide +kernel

private theorem partP488k17h17_61 : entry false policyP488k17h17 17 17 174521 156987 4 1525951 250000 500000 = true := by
  decide +kernel

private theorem partP488k17h17_62 : entry false policyP488k17h17 17 17 156987 137922 4 1377809 250000 500000 = true := by
  decide +kernel

private theorem partP488k17h17_63 : entry false policyP488k17h17 17 17 137922 117532 5 1180837 250000 500000 = true := by
  decide +kernel

private theorem partP488k17h17_64 : entry false policyP488k17h17 17 17 117532 91512 5 866267 250000 500000 = true := by
  decide +kernel

private theorem chainP488k17h17_65 : ChainAt false policyP488k17h17 17 17 91512 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 91512) < 250000)

private theorem chainP488k17h17_6 : ChainAt false policyP488k17h17 17 17 213634 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP488k17h17_7 (ChainAt.cons partP488k17h17_8 (ChainAt.cons partP488k17h17_9 (ChainAt.cons partP488k17h17_10 (ChainAt.cons partP488k17h17_11 (ChainAt.cons partP488k17h17_12 (chainP488k17h17_13))))))) (ChainAt.cons partP488k17h17_59 (ChainAt.cons partP488k17h17_60 (ChainAt.cons partP488k17h17_61 (ChainAt.cons partP488k17h17_62 (ChainAt.cons partP488k17h17_63 (ChainAt.cons partP488k17h17_64 (chainP488k17h17_65)))))))

private theorem partP488k17h17_66 : entry false policyP488k17h17 17 17 254000 213702 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP488k17h17_67 : entry false policyP488k17h17 17 17 213702 168238 4 1652483 500000 1000000 = true := by
  decide +kernel

private theorem chainP488k17h17_68 : ChainAt false policyP488k17h17 17 17 168238 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 168238) < 500000)

private theorem chainP488k17h17_0 : ChainAt false policyP488k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP488k17h17_1 (ChainAt.cons partP488k17h17_2 (ChainAt.cons partP488k17h17_3 (ChainAt.cons partP488k17h17_4 (ChainAt.cons partP488k17h17_5 (chainP488k17h17_6)))))) (ChainAt.cons partP488k17h17_66 (ChainAt.cons partP488k17h17_67 (chainP488k17h17_68)))

private theorem coverP488k17h17 : Covers false policyP488k17h17 17 17 :=
  chainP488k17h17_0

theorem rangeP488k17h17 : Section false 488 499 17 17 :=
  section_of (N:=488) (M:=499) (k:=17) (H:=17) (p:=12049) (u:=100307) (P:=33758) coverP488k17h17 tollP488k17h17 gainP488k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
