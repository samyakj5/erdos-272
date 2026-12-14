module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 825 to 849, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW825k17h17 : Mid.Policy := ⟨825, 849, 3, 2, 7550, 95602, false⟩

private theorem gainW825k17h17 : WorstPoint.Gram.checkGain false 17 37811 825 25 = true := by
  decide +kernel

private theorem tollW825k17h17 : WorstPoint.hitToll policyW825k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW825k17h17_0 : entry false policyW825k17h17 17 17 254000 120618 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_1 : entry false policyW825k17h17 17 17 120618 88169 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_2 : entry false policyW825k17h17 17 17 88169 66052 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_3 : entry false policyW825k17h17 17 17 66052 53236 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_4 : entry false policyW825k17h17 17 17 53236 45235 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_5 : entry false policyW825k17h17 17 17 45235 40309 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_6 : entry false policyW825k17h17 17 17 40309 37161 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_7 : entry false policyW825k17h17 17 17 37161 35230 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_8 : entry false policyW825k17h17 17 17 35230 34008 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_9 : entry false policyW825k17h17 17 17 34008 33085 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_10 : entry false policyW825k17h17 17 17 33085 32540 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_12 : entry false policyW825k17h17 17 17 32540 30379 4 1999 0 33674 = true := by
  decide +kernel

private theorem partW825k17h17_13 : entry false policyW825k17h17 17 17 30379 29241 4 1999 0 33674 = true := by
  decide +kernel

private theorem partW825k17h17_14 : entry false policyW825k17h17 17 17 29241 28583 5 1999 0 33674 = true := by
  decide +kernel

private theorem partW825k17h17_15 : entry false policyW825k17h17 17 17 28583 28102 5 1999 0 33674 = true := by
  decide +kernel

private theorem partW825k17h17_17 : entry false policyW825k17h17 17 17 28102 26712 5 1999 0 16837 = true := by
  decide +kernel

private theorem partW825k17h17_18 : entry false policyW825k17h17 17 17 26712 25062 5 1999 0 16837 = true := by
  decide +kernel

private theorem partW825k17h17_19 : entry false policyW825k17h17 17 17 25062 23872 5 1999 0 16837 = true := by
  decide +kernel

private theorem partW825k17h17_20 : entry false policyW825k17h17 17 17 23872 22734 5 1999 0 16837 = true := by
  decide +kernel

private theorem partW825k17h17_21 : entry false policyW825k17h17 17 17 22734 20768 4 1000 0 16837 = true := by
  decide +kernel

private theorem partW825k17h17_22 : entry false policyW825k17h17 17 17 20768 15882 4 1000 0 16837 = true := by
  decide +kernel

private theorem partW825k17h17_23 : entry false policyW825k17h17 17 17 15882 1319 4 1000 0 16837 = true := by
  decide +kernel

private theorem partW825k17h17_24 : entry false policyW825k17h17 17 17 1319 0 2 1000 0 16837 = true := by
  decide +kernel

private theorem partW825k17h17_25 : entry false policyW825k17h17 17 17 28102 26956 5 1999 16837 33674 = true := by
  decide +kernel

private theorem partW825k17h17_26 : entry false policyW825k17h17 17 17 26956 25446 5 1999 16837 33674 = true := by
  decide +kernel

private theorem partW825k17h17_27 : entry false policyW825k17h17 17 17 25446 24351 5 1999 16837 33674 = true := by
  decide +kernel

private theorem partW825k17h17_28 : entry false policyW825k17h17 17 17 24351 23526 5 1999 16837 33674 = true := by
  decide +kernel

private theorem partW825k17h17_29 : entry false policyW825k17h17 17 17 23526 22748 5 1999 16837 33674 = true := by
  decide +kernel

private theorem partW825k17h17_30 : entry false policyW825k17h17 17 17 22748 21182 5 1999 16837 33674 = true := by
  decide +kernel

private theorem partW825k17h17_31 : entry false policyW825k17h17 17 17 21182 17277 4 1000 16837 33674 = true := by
  decide +kernel

private theorem partW825k17h17_32 : entry false policyW825k17h17 17 17 17277 5457 4 1000 16837 33674 = true := by
  decide +kernel

private theorem chainW825k17h17_33 : ChainAt false policyW825k17h17 17 17 5457 16837 33674 :=
  ChainAt.close (by decide +kernel : min 33674 (Maple.exteriorCost 5457) < 16837)

private theorem chainW825k17h17_16 : ChainAt false policyW825k17h17 17 17 28102 0 33674 :=
  ChainAt.split (mid:=16837) (ChainAt.cons partW825k17h17_17 (ChainAt.cons partW825k17h17_18 (ChainAt.cons partW825k17h17_19 (ChainAt.cons partW825k17h17_20 (ChainAt.cons partW825k17h17_21 (ChainAt.cons partW825k17h17_22 (ChainAt.cons partW825k17h17_23 (ChainAt.endAt partW825k17h17_24)))))))) (ChainAt.cons partW825k17h17_25 (ChainAt.cons partW825k17h17_26 (ChainAt.cons partW825k17h17_27 (ChainAt.cons partW825k17h17_28 (ChainAt.cons partW825k17h17_29 (ChainAt.cons partW825k17h17_30 (ChainAt.cons partW825k17h17_31 (ChainAt.cons partW825k17h17_32 (chainW825k17h17_33)))))))))

private theorem chainW825k17h17_13 : ChainAt false policyW825k17h17 17 17 30379 0 33674 :=
  ChainAt.cons partW825k17h17_13 (ChainAt.cons partW825k17h17_14 (ChainAt.cons partW825k17h17_15 (chainW825k17h17_16)))

private theorem partW825k17h17_34 : entry false policyW825k17h17 17 17 32540 31086 4 1999 33674 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_35 : entry false policyW825k17h17 17 17 31086 29782 5 1999 33674 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_36 : entry false policyW825k17h17 17 17 29782 28504 5 1999 33674 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_37 : entry false policyW825k17h17 17 17 28504 27197 5 1999 33674 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_38 : entry false policyW825k17h17 17 17 27197 25312 5 1999 33674 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_39 : entry false policyW825k17h17 17 17 25312 23434 5 1999 33674 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_40 : entry false policyW825k17h17 17 17 23434 21565 5 1999 33674 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_41 : entry false policyW825k17h17 17 17 21565 17587 4 1000 33674 1000000 = true := by
  decide +kernel

private theorem partW825k17h17_42 : entry false policyW825k17h17 17 17 17587 4712 4 1000 33674 1000000 = true := by
  decide +kernel

private theorem chainW825k17h17_43 : ChainAt false policyW825k17h17 17 17 4712 33674 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 4712) < 33674)

private theorem chainW825k17h17_35 : ChainAt false policyW825k17h17 17 17 31086 33674 1000000 :=
  ChainAt.cons partW825k17h17_35 (ChainAt.cons partW825k17h17_36 (ChainAt.cons partW825k17h17_37 (ChainAt.cons partW825k17h17_38 (ChainAt.cons partW825k17h17_39 (ChainAt.cons partW825k17h17_40 (ChainAt.cons partW825k17h17_41 (ChainAt.cons partW825k17h17_42 (chainW825k17h17_43))))))))

private theorem chainW825k17h17_11 : ChainAt false policyW825k17h17 17 17 32540 0 1000000 :=
  ChainAt.split (mid:=33674) (ChainAt.cons partW825k17h17_12 (chainW825k17h17_13)) (ChainAt.cons partW825k17h17_34 (chainW825k17h17_35))

private theorem coverW825k17h17 : Covers false policyW825k17h17 17 17 :=
  ChainAt.cons partW825k17h17_0 (ChainAt.cons partW825k17h17_1 (ChainAt.cons partW825k17h17_2 (ChainAt.cons partW825k17h17_3 (ChainAt.cons partW825k17h17_4 (ChainAt.cons partW825k17h17_5 (ChainAt.cons partW825k17h17_6 (ChainAt.cons partW825k17h17_7 (ChainAt.cons partW825k17h17_8 (ChainAt.cons partW825k17h17_9 (ChainAt.cons partW825k17h17_10 (chainW825k17h17_11)))))))))))

theorem rangeW825k17h17 : Section false 825 849 17 17 :=
  section_of (p:=7550) (u:=95602) (P:=37811) coverW825k17h17 tollW825k17h17 gainW825k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
