module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 661 to 689, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS661k18h18 : Mid.Policy := ⟨661, 689, 8, 5, 10134, 100651, false⟩

private theorem gainS661k18h18 : WorstPoint.Gram.checkGain true 18 45579 661 29 = true := by
  decide +kernel

private theorem tollS661k18h18 : WorstPoint.hitToll policyS661k18h18 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS661k18h18_0 : entry true policyS661k18h18 18 18 254000 149864 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_1 : entry true policyS661k18h18 18 18 149864 129317 4 1551693 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_2 : entry true policyS661k18h18 18 18 129317 119569 4 1441629 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_3 : entry true policyS661k18h18 18 18 119569 108073 5 1386353 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_4 : entry true policyS661k18h18 18 18 108073 99231 5 1318181 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_5 : entry true policyS661k18h18 18 18 99231 92898 5 1263241 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_6 : entry true policyS661k18h18 18 18 92898 88338 5 1222369 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_7 : entry true policyS661k18h18 18 18 88338 85214 5 1192071 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_8 : entry true policyS661k18h18 18 18 85214 82908 5 1170859 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_9 : entry true policyS661k18h18 18 18 82908 81211 5 1154951 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_10 : entry true policyS661k18h18 18 18 81211 80122 5 1143103 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_11 : entry true policyS661k18h18 18 18 80122 79389 5 1135435 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_12 : entry true policyS661k18h18 18 18 79389 78774 5 1130245 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_13 : entry true policyS661k18h18 18 18 78774 78338 5 1125871 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_14 : entry true policyS661k18h18 18 18 78338 78067 5 1122759 0 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_16 : entry true policyS661k18h18 18 18 78067 73326 5 1120821 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_17 : entry true policyS661k18h18 18 18 73326 70422 5 1086353 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_18 : entry true policyS661k18h18 18 18 70422 68854 5 1064687 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_19 : entry true policyS661k18h18 18 18 68854 66838 5 1052802 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_20 : entry true policyS661k18h18 18 18 66838 63874 4 1037322 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_21 : entry true policyS661k18h18 18 18 63874 59298 4 1014134 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_22 : entry true policyS661k18h18 18 18 59298 52378 4 977248 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_23 : entry true policyS661k18h18 18 18 52378 41729 4 918650 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_24 : entry true policyS661k18h18 18 18 41729 25085 4 820308 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_25 : entry true policyS661k18h18 18 18 25085 0 3 636730 0 85352 = true := by
  decide +kernel

private theorem partS661k18h18_26 : entry true policyS661k18h18 18 18 78067 72993 5 945525 85352 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_27 : entry true policyS661k18h18 18 18 72993 68791 5 890991 85352 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_28 : entry true policyS661k18h18 18 18 68791 65330 5 842471 85352 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_29 : entry true policyS661k18h18 18 18 65330 60634 5 799688 85352 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_30 : entry true policyS661k18h18 18 18 60634 52405 5 736460 85352 1000000 = true := by
  decide +kernel

private theorem partS661k18h18_31 : entry true policyS661k18h18 18 18 52405 37136 5 603794 85352 1000000 = true := by
  decide +kernel

private theorem chainS661k18h18_32 : ChainAt true policyS661k18h18 18 18 37136 85352 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 37136) < 85352)

private theorem chainS661k18h18_15 : ChainAt true policyS661k18h18 18 18 78067 0 1000000 :=
  ChainAt.split (mid:=85352) (ChainAt.cons partS661k18h18_16 (ChainAt.cons partS661k18h18_17 (ChainAt.cons partS661k18h18_18 (ChainAt.cons partS661k18h18_19 (ChainAt.cons partS661k18h18_20 (ChainAt.cons partS661k18h18_21 (ChainAt.cons partS661k18h18_22 (ChainAt.cons partS661k18h18_23 (ChainAt.cons partS661k18h18_24 (ChainAt.endAt partS661k18h18_25)))))))))) (ChainAt.cons partS661k18h18_26 (ChainAt.cons partS661k18h18_27 (ChainAt.cons partS661k18h18_28 (ChainAt.cons partS661k18h18_29 (ChainAt.cons partS661k18h18_30 (ChainAt.cons partS661k18h18_31 (chainS661k18h18_32)))))))

private theorem chainS661k18h18_13 : ChainAt true policyS661k18h18 18 18 78774 0 1000000 :=
  ChainAt.cons partS661k18h18_13 (ChainAt.cons partS661k18h18_14 (chainS661k18h18_15))

private theorem coverS661k18h18 : Covers true policyS661k18h18 18 18 :=
  ChainAt.cons partS661k18h18_0 (ChainAt.cons partS661k18h18_1 (ChainAt.cons partS661k18h18_2 (ChainAt.cons partS661k18h18_3 (ChainAt.cons partS661k18h18_4 (ChainAt.cons partS661k18h18_5 (ChainAt.cons partS661k18h18_6 (ChainAt.cons partS661k18h18_7 (ChainAt.cons partS661k18h18_8 (ChainAt.cons partS661k18h18_9 (ChainAt.cons partS661k18h18_10 (ChainAt.cons partS661k18h18_11 (ChainAt.cons partS661k18h18_12 (chainS661k18h18_13)))))))))))))

theorem rangeS661k18h18 : Section true 661 689 18 18 :=
  section_of (p:=10134) (u:=100651) (P:=45579) coverS661k18h18 tollS661k18h18 gainS661k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
