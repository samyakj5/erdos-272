module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 813 to 824, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW813k18h18 : Mid.Policy := ⟨813, 824, 3, 2, 7786, 96668, false⟩

private theorem gainW813k18h18 : WorstPoint.Gram.checkGain false 18 40362 813 12 = true := by
  decide +kernel

private theorem tollW813k18h18 : WorstPoint.hitToll policyW813k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW813k18h18_0 : entry false policyW813k18h18 18 18 254000 123145 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_1 : entry false policyW813k18h18 18 18 123145 93285 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_2 : entry false policyW813k18h18 18 18 93285 73946 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_3 : entry false policyW813k18h18 18 18 73946 63510 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_4 : entry false policyW813k18h18 18 18 63510 56843 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_5 : entry false policyW813k18h18 18 18 56843 52030 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_6 : entry false policyW813k18h18 18 18 52030 48558 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_7 : entry false policyW813k18h18 18 18 48558 46183 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_8 : entry false policyW813k18h18 18 18 46183 44428 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_9 : entry false policyW813k18h18 18 18 44428 43095 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_10 : entry false policyW813k18h18 18 18 43095 42259 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_11 : entry false policyW813k18h18 18 18 42259 41660 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_12 : entry false policyW813k18h18 18 18 41660 41189 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_14 : entry false policyW813k18h18 18 18 41189 38471 5 1999 0 43042 = true := by
  decide +kernel

private theorem partW813k18h18_15 : entry false policyW813k18h18 18 18 38471 36897 5 1999 0 43042 = true := by
  decide +kernel

private theorem partW813k18h18_16 : entry false policyW813k18h18 18 18 36897 35949 5 1999 0 43042 = true := by
  decide +kernel

private theorem partW813k18h18_17 : entry false policyW813k18h18 18 18 35949 35250 5 1999 0 43042 = true := by
  decide +kernel

private theorem partW813k18h18_19 : entry false policyW813k18h18 18 18 35250 33626 5 1999 0 21521 = true := by
  decide +kernel

private theorem partW813k18h18_20 : entry false policyW813k18h18 18 18 33626 32647 5 1999 0 21521 = true := by
  decide +kernel

private theorem partW813k18h18_21 : entry false policyW813k18h18 18 18 32647 31776 4 1000 0 21521 = true := by
  decide +kernel

private theorem partW813k18h18_22 : entry false policyW813k18h18 18 18 31776 29944 4 1000 0 21521 = true := by
  decide +kernel

private theorem partW813k18h18_23 : entry false policyW813k18h18 18 18 29944 26009 4 1000 0 21521 = true := by
  decide +kernel

private theorem partW813k18h18_24 : entry false policyW813k18h18 18 18 26009 17640 4 1000 0 21521 = true := by
  decide +kernel

private theorem partW813k18h18_25 : entry false policyW813k18h18 18 18 17640 0 4 1000 0 21521 = true := by
  decide +kernel

private theorem partW813k18h18_26 : entry false policyW813k18h18 18 18 35250 34081 5 1999 21521 43042 = true := by
  decide +kernel

private theorem partW813k18h18_27 : entry false policyW813k18h18 18 18 34081 33326 5 1999 21521 43042 = true := by
  decide +kernel

private theorem partW813k18h18_29 : entry false policyW813k18h18 18 18 33326 32291 5 1999 21521 32281 = true := by
  decide +kernel

private theorem partW813k18h18_30 : entry false policyW813k18h18 18 18 32291 31067 4 1000 21521 32281 = true := by
  decide +kernel

private theorem partW813k18h18_31 : entry false policyW813k18h18 18 18 31067 28434 4 1000 21521 32281 = true := by
  decide +kernel

private theorem partW813k18h18_32 : entry false policyW813k18h18 18 18 28434 22898 4 1000 21521 32281 = true := by
  decide +kernel

private theorem partW813k18h18_33 : entry false policyW813k18h18 18 18 22898 9594 4 1000 21521 32281 = true := by
  decide +kernel

private theorem chainW813k18h18_34 : ChainAt false policyW813k18h18 18 18 9594 21521 32281 :=
  ChainAt.close (by decide +kernel : min 32281 (Maple.exteriorCost 9594) < 21521)

private theorem partW813k18h18_35 : entry false policyW813k18h18 18 18 33326 32218 5 1999 32281 43042 = true := by
  decide +kernel

private theorem partW813k18h18_36 : entry false policyW813k18h18 18 18 32218 30922 4 1000 32281 43042 = true := by
  decide +kernel

private theorem partW813k18h18_37 : entry false policyW813k18h18 18 18 30922 28146 4 1000 32281 43042 = true := by
  decide +kernel

private theorem partW813k18h18_38 : entry false policyW813k18h18 18 18 28146 22261 4 1000 32281 43042 = true := by
  decide +kernel

private theorem partW813k18h18_39 : entry false policyW813k18h18 18 18 22261 7866 4 1000 32281 43042 = true := by
  decide +kernel

private theorem chainW813k18h18_40 : ChainAt false policyW813k18h18 18 18 7866 32281 43042 :=
  ChainAt.close (by decide +kernel : min 43042 (Maple.exteriorCost 7866) < 32281)

private theorem chainW813k18h18_28 : ChainAt false policyW813k18h18 18 18 33326 21521 43042 :=
  ChainAt.split (mid:=32281) (ChainAt.cons partW813k18h18_29 (ChainAt.cons partW813k18h18_30 (ChainAt.cons partW813k18h18_31 (ChainAt.cons partW813k18h18_32 (ChainAt.cons partW813k18h18_33 (chainW813k18h18_34)))))) (ChainAt.cons partW813k18h18_35 (ChainAt.cons partW813k18h18_36 (ChainAt.cons partW813k18h18_37 (ChainAt.cons partW813k18h18_38 (ChainAt.cons partW813k18h18_39 (chainW813k18h18_40))))))

private theorem chainW813k18h18_18 : ChainAt false policyW813k18h18 18 18 35250 0 43042 :=
  ChainAt.split (mid:=21521) (ChainAt.cons partW813k18h18_19 (ChainAt.cons partW813k18h18_20 (ChainAt.cons partW813k18h18_21 (ChainAt.cons partW813k18h18_22 (ChainAt.cons partW813k18h18_23 (ChainAt.cons partW813k18h18_24 (ChainAt.endAt partW813k18h18_25))))))) (ChainAt.cons partW813k18h18_26 (ChainAt.cons partW813k18h18_27 (chainW813k18h18_28)))

private theorem partW813k18h18_41 : entry false policyW813k18h18 18 18 41189 39268 5 1999 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_42 : entry false policyW813k18h18 18 18 39268 37747 5 1999 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_43 : entry false policyW813k18h18 18 18 37747 36411 5 1999 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_44 : entry false policyW813k18h18 18 18 36411 35193 5 1999 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_45 : entry false policyW813k18h18 18 18 35193 34167 5 1999 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_46 : entry false policyW813k18h18 18 18 34167 33288 5 1999 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_47 : entry false policyW813k18h18 18 18 33288 32556 5 1999 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_48 : entry false policyW813k18h18 18 18 32556 31806 5 1999 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_49 : entry false policyW813k18h18 18 18 31806 30452 4 1000 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_50 : entry false policyW813k18h18 18 18 30452 27284 4 1000 43042 1000000 = true := by
  decide +kernel

private theorem partW813k18h18_51 : entry false policyW813k18h18 18 18 27284 20046 4 1000 43042 1000000 = true := by
  decide +kernel

private theorem chainW813k18h18_52 : ChainAt false policyW813k18h18 18 18 20046 43042 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20046) < 43042)

private theorem chainW813k18h18_13 : ChainAt false policyW813k18h18 18 18 41189 0 1000000 :=
  ChainAt.split (mid:=43042) (ChainAt.cons partW813k18h18_14 (ChainAt.cons partW813k18h18_15 (ChainAt.cons partW813k18h18_16 (ChainAt.cons partW813k18h18_17 (chainW813k18h18_18))))) (ChainAt.cons partW813k18h18_41 (ChainAt.cons partW813k18h18_42 (ChainAt.cons partW813k18h18_43 (ChainAt.cons partW813k18h18_44 (ChainAt.cons partW813k18h18_45 (ChainAt.cons partW813k18h18_46 (ChainAt.cons partW813k18h18_47 (ChainAt.cons partW813k18h18_48 (ChainAt.cons partW813k18h18_49 (ChainAt.cons partW813k18h18_50 (ChainAt.cons partW813k18h18_51 (chainW813k18h18_52))))))))))))

private theorem coverW813k18h18 : Covers false policyW813k18h18 18 18 :=
  ChainAt.cons partW813k18h18_0 (ChainAt.cons partW813k18h18_1 (ChainAt.cons partW813k18h18_2 (ChainAt.cons partW813k18h18_3 (ChainAt.cons partW813k18h18_4 (ChainAt.cons partW813k18h18_5 (ChainAt.cons partW813k18h18_6 (ChainAt.cons partW813k18h18_7 (ChainAt.cons partW813k18h18_8 (ChainAt.cons partW813k18h18_9 (ChainAt.cons partW813k18h18_10 (ChainAt.cons partW813k18h18_11 (ChainAt.cons partW813k18h18_12 (chainW813k18h18_13)))))))))))))

theorem rangeW813k18h18 : Section false 813 824 18 18 :=
  section_of (p:=7786) (u:=96668) (P:=40362) coverW813k18h18 tollW813k18h18 gainW813k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
