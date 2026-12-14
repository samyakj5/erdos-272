module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k22h23 : Mid.Policy := ⟨740, 799, 8, 5, 10420, 102369, false⟩

private theorem gainS740k22h23 : WorstPoint.Gram.checkGain true 22 57516 740 60 = true := by
  decide +kernel

private theorem tollS740k22h23 : WorstPoint.hitToll policyS740k22h23 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k22h23_0 : entry true policyS740k22h23 22 23 254000 167752 6 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_1 : entry true policyS740k22h23 22 23 167752 158972 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_2 : entry true policyS740k22h23 22 23 158972 155511 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_3 : entry true policyS740k22h23 22 23 155511 154062 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_4 : entry true policyS740k22h23 22 23 154062 153572 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_5 : entry true policyS740k22h23 22 23 153572 153304 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_7 : entry true policyS740k22h23 22 23 153304 143962 6 1999 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_8 : entry true policyS740k22h23 22 23 143962 137937 6 1000 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_9 : entry true policyS740k22h23 22 23 137937 132481 6 1000 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_10 : entry true policyS740k22h23 22 23 132481 127169 5 1000 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_11 : entry true policyS740k22h23 22 23 127169 122002 5 1000 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_12 : entry true policyS740k22h23 22 23 122002 111967 5 1000 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_13 : entry true policyS740k22h23 22 23 111967 99023 5 1000 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_14 : entry true policyS740k22h23 22 23 99023 83912 5 1000 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_15 : entry true policyS740k22h23 22 23 83912 66440 5 1000 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_16 : entry true policyS740k22h23 22 23 66440 40856 5 1036642 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_17 : entry true policyS740k22h23 22 23 40856 3521 5 811316 0 189040 = true := by
  decide +kernel

private theorem partS740k22h23_18 : entry true policyS740k22h23 22 23 3521 0 2 240154 0 189040 = true := by
  decide +kernel

private theorem chainS740k22h23_13 : ChainAt true policyS740k22h23 22 23 111967 0 189040 :=
  ChainAt.cons partS740k22h23_13 (ChainAt.cons partS740k22h23_14 (ChainAt.cons partS740k22h23_15 (ChainAt.cons partS740k22h23_16 (ChainAt.cons partS740k22h23_17 (ChainAt.endAt partS740k22h23_18)))))

private theorem partS740k22h23_19 : entry true policyS740k22h23 22 23 153304 148047 6 1999 189040 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_20 : entry true policyS740k22h23 22 23 148047 144014 6 1000 189040 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_21 : entry true policyS740k22h23 22 23 144014 139094 6 1000 189040 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_22 : entry true policyS740k22h23 22 23 139094 133190 5 1000 189040 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_23 : entry true policyS740k22h23 22 23 133190 126132 5 1000 189040 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_24 : entry true policyS740k22h23 22 23 126132 117464 5 1000 189040 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_25 : entry true policyS740k22h23 22 23 117464 106782 5 1000 189040 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_26 : entry true policyS740k22h23 22 23 106782 92773 5 1000 189040 1000000 = true := by
  decide +kernel

private theorem partS740k22h23_27 : entry true policyS740k22h23 22 23 92773 73092 5 1000 189040 1000000 = true := by
  decide +kernel

private theorem chainS740k22h23_28 : ChainAt true policyS740k22h23 22 23 73092 189040 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 73092) < 189040)

private theorem chainS740k22h23_25 : ChainAt true policyS740k22h23 22 23 117464 189040 1000000 :=
  ChainAt.cons partS740k22h23_25 (ChainAt.cons partS740k22h23_26 (ChainAt.cons partS740k22h23_27 (chainS740k22h23_28)))

private theorem chainS740k22h23_6 : ChainAt true policyS740k22h23 22 23 153304 0 1000000 :=
  ChainAt.split (mid:=189040) (ChainAt.cons partS740k22h23_7 (ChainAt.cons partS740k22h23_8 (ChainAt.cons partS740k22h23_9 (ChainAt.cons partS740k22h23_10 (ChainAt.cons partS740k22h23_11 (ChainAt.cons partS740k22h23_12 (chainS740k22h23_13))))))) (ChainAt.cons partS740k22h23_19 (ChainAt.cons partS740k22h23_20 (ChainAt.cons partS740k22h23_21 (ChainAt.cons partS740k22h23_22 (ChainAt.cons partS740k22h23_23 (ChainAt.cons partS740k22h23_24 (chainS740k22h23_25)))))))

private theorem coverS740k22h23 : Covers true policyS740k22h23 22 23 :=
  ChainAt.cons partS740k22h23_0 (ChainAt.cons partS740k22h23_1 (ChainAt.cons partS740k22h23_2 (ChainAt.cons partS740k22h23_3 (ChainAt.cons partS740k22h23_4 (ChainAt.cons partS740k22h23_5 (chainS740k22h23_6))))))

theorem rangeS740k22h23 : Section true 740 799 22 23 :=
  section_of (p:=10420) (u:=102369) (P:=57516) coverS740k22h23 tollS740k22h23 gainS740k22h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
