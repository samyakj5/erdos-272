module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 825 to 849, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW825k21h21 : Mid.Policy := ⟨825, 849, 3, 2, 8642, 98025, false⟩

private theorem gainW825k21h21 : WorstPoint.Gram.checkGain false 21 46038 825 25 = true := by
  decide +kernel

private theorem tollW825k21h21 : WorstPoint.hitToll policyW825k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW825k21h21_0 : entry false policyW825k21h21 21 21 254000 133775 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_1 : entry false policyW825k21h21 21 21 133775 114327 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_2 : entry false policyW825k21h21 21 21 114327 97025 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_3 : entry false policyW825k21h21 21 21 97025 87435 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_4 : entry false policyW825k21h21 21 21 87435 82515 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_5 : entry false policyW825k21h21 21 21 82515 79914 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_6 : entry false policyW825k21h21 21 21 79914 78300 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_7 : entry false policyW825k21h21 21 21 78300 77540 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_9 : entry false policyW825k21h21 21 21 77540 73179 5 1999 0 84717 = true := by
  decide +kernel

private theorem partW825k21h21_10 : entry false policyW825k21h21 21 21 73179 69885 5 1000 0 84717 = true := by
  decide +kernel

private theorem partW825k21h21_11 : entry false policyW825k21h21 21 21 69885 65343 5 1000 0 84717 = true := by
  decide +kernel

private theorem partW825k21h21_12 : entry false policyW825k21h21 21 21 65343 59098 5 1000 0 84717 = true := by
  decide +kernel

private theorem partW825k21h21_13 : entry false policyW825k21h21 21 21 59098 50437 5 1000 0 84717 = true := by
  decide +kernel

private theorem partW825k21h21_14 : entry false policyW825k21h21 21 21 50437 38222 5 1000 0 84717 = true := by
  decide +kernel

private theorem partW825k21h21_15 : entry false policyW825k21h21 21 21 38222 19523 5 1000 0 84717 = true := by
  decide +kernel

private theorem partW825k21h21_16 : entry false policyW825k21h21 21 21 19523 0 3 1000 0 84717 = true := by
  decide +kernel

private theorem chainW825k21h21_13 : ChainAt false policyW825k21h21 21 21 59098 0 84717 :=
  ChainAt.cons partW825k21h21_13 (ChainAt.cons partW825k21h21_14 (ChainAt.cons partW825k21h21_15 (ChainAt.endAt partW825k21h21_16)))

private theorem partW825k21h21_17 : entry false policyW825k21h21 21 21 77540 76057 5 1999 84717 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_18 : entry false policyW825k21h21 21 21 76057 75283 5 1999 84717 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_19 : entry false policyW825k21h21 21 21 75283 74815 5 1999 84717 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_21 : entry false policyW825k21h21 21 21 74815 72754 5 1999 84717 123808 = true := by
  decide +kernel

private theorem partW825k21h21_22 : entry false policyW825k21h21 21 21 72754 69865 5 1000 84717 123808 = true := by
  decide +kernel

private theorem partW825k21h21_23 : entry false policyW825k21h21 21 21 69865 65758 5 1000 84717 123808 = true := by
  decide +kernel

private theorem partW825k21h21_24 : entry false policyW825k21h21 21 21 65758 59983 5 1000 84717 123808 = true := by
  decide +kernel

private theorem partW825k21h21_25 : entry false policyW825k21h21 21 21 59983 51528 5 1000 84717 123808 = true := by
  decide +kernel

private theorem partW825k21h21_26 : entry false policyW825k21h21 21 21 51528 37705 5 1000 84717 123808 = true := by
  decide +kernel

private theorem chainW825k21h21_27 : ChainAt false policyW825k21h21 21 21 37705 84717 123808 :=
  ChainAt.close (by decide +kernel : min 123808 (Maple.exteriorCost 37705) < 84717)

private theorem chainW825k21h21_21 : ChainAt false policyW825k21h21 21 21 74815 84717 123808 :=
  ChainAt.cons partW825k21h21_21 (ChainAt.cons partW825k21h21_22 (ChainAt.cons partW825k21h21_23 (ChainAt.cons partW825k21h21_24 (ChainAt.cons partW825k21h21_25 (ChainAt.cons partW825k21h21_26 (chainW825k21h21_27))))))

private theorem partW825k21h21_28 : entry false policyW825k21h21 21 21 74815 72930 5 1999 123808 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_29 : entry false policyW825k21h21 21 21 72930 69966 5 1000 123808 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_30 : entry false policyW825k21h21 21 21 69966 65124 5 1000 123808 1000000 = true := by
  decide +kernel

private theorem partW825k21h21_31 : entry false policyW825k21h21 21 21 65124 56906 5 1000 123808 1000000 = true := by
  decide +kernel

private theorem chainW825k21h21_32 : ChainAt false policyW825k21h21 21 21 56906 123808 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 56906) < 123808)

private theorem chainW825k21h21_28 : ChainAt false policyW825k21h21 21 21 74815 123808 1000000 :=
  ChainAt.cons partW825k21h21_28 (ChainAt.cons partW825k21h21_29 (ChainAt.cons partW825k21h21_30 (ChainAt.cons partW825k21h21_31 (chainW825k21h21_32))))

private theorem chainW825k21h21_20 : ChainAt false policyW825k21h21 21 21 74815 84717 1000000 :=
  ChainAt.split (mid:=123808) (chainW825k21h21_21) (chainW825k21h21_28)

private theorem chainW825k21h21_8 : ChainAt false policyW825k21h21 21 21 77540 0 1000000 :=
  ChainAt.split (mid:=84717) (ChainAt.cons partW825k21h21_9 (ChainAt.cons partW825k21h21_10 (ChainAt.cons partW825k21h21_11 (ChainAt.cons partW825k21h21_12 (chainW825k21h21_13))))) (ChainAt.cons partW825k21h21_17 (ChainAt.cons partW825k21h21_18 (ChainAt.cons partW825k21h21_19 (chainW825k21h21_20))))

private theorem coverW825k21h21 : Covers false policyW825k21h21 21 21 :=
  ChainAt.cons partW825k21h21_0 (ChainAt.cons partW825k21h21_1 (ChainAt.cons partW825k21h21_2 (ChainAt.cons partW825k21h21_3 (ChainAt.cons partW825k21h21_4 (ChainAt.cons partW825k21h21_5 (ChainAt.cons partW825k21h21_6 (ChainAt.cons partW825k21h21_7 (chainW825k21h21_8))))))))

theorem rangeW825k21h21 : Section false 825 849 21 21 :=
  section_of (p:=8642) (u:=98025) (P:=46038) coverW825k21h21 tollW825k21h21 gainW825k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
