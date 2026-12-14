module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 825 to 849, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW825k20h20 : Mid.Policy := ⟨825, 849, 3, 2, 8289, 97464, false⟩

private theorem gainW825k20h20 : WorstPoint.Gram.checkGain false 20 44135 825 25 = true := by
  decide +kernel

private theorem tollW825k20h20 : WorstPoint.hitToll policyW825k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW825k20h20_0 : entry false policyW825k20h20 20 20 254000 131541 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_1 : entry false policyW825k20h20 20 20 131541 110370 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_2 : entry false policyW825k20h20 20 20 110370 90938 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_3 : entry false policyW825k20h20 20 20 90938 79918 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_4 : entry false policyW825k20h20 20 20 79918 73476 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_5 : entry false policyW825k20h20 20 20 73476 69977 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_6 : entry false policyW825k20h20 20 20 69977 67869 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_7 : entry false policyW825k20h20 20 20 67869 66566 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_8 : entry false policyW825k20h20 20 20 66566 65899 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_10 : entry false policyW825k20h20 20 20 65899 62023 5 1999 0 70930 = true := by
  decide +kernel

private theorem partW825k20h20_11 : entry false policyW825k20h20 20 20 62023 59981 5 1999 0 70930 = true := by
  decide +kernel

private theorem partW825k20h20_12 : entry false policyW825k20h20 20 20 59981 59031 5 1999 0 70930 = true := by
  decide +kernel

private theorem partW825k20h20_13 : entry false policyW825k20h20 20 20 59031 58517 5 1999 0 70930 = true := by
  decide +kernel

private theorem partW825k20h20_15 : entry false policyW825k20h20 20 20 58517 56527 5 1999 0 35465 = true := by
  decide +kernel

private theorem partW825k20h20_16 : entry false policyW825k20h20 20 20 56527 54833 5 1000 0 35465 = true := by
  decide +kernel

private theorem partW825k20h20_17 : entry false policyW825k20h20 20 20 54833 52226 5 1000 0 35465 = true := by
  decide +kernel

private theorem partW825k20h20_18 : entry false policyW825k20h20 20 20 52226 48340 5 1000 0 35465 = true := by
  decide +kernel

private theorem partW825k20h20_19 : entry false policyW825k20h20 20 20 48340 42225 5 1000 0 35465 = true := by
  decide +kernel

private theorem partW825k20h20_20 : entry false policyW825k20h20 20 20 42225 32522 5 1000 0 35465 = true := by
  decide +kernel

private theorem partW825k20h20_21 : entry false policyW825k20h20 20 20 32522 16206 5 1000 0 35465 = true := by
  decide +kernel

private theorem partW825k20h20_22 : entry false policyW825k20h20 20 20 16206 0 3 1000 0 35465 = true := by
  decide +kernel

private theorem partW825k20h20_23 : entry false policyW825k20h20 20 20 58517 57759 5 1999 35465 70930 = true := by
  decide +kernel

private theorem partW825k20h20_25 : entry false policyW825k20h20 20 20 57759 56533 5 1999 35465 53197 = true := by
  decide +kernel

private theorem partW825k20h20_26 : entry false policyW825k20h20 20 20 56533 55122 5 1000 35465 53197 = true := by
  decide +kernel

private theorem partW825k20h20_27 : entry false policyW825k20h20 20 20 55122 53039 5 1000 35465 53197 = true := by
  decide +kernel

private theorem partW825k20h20_28 : entry false policyW825k20h20 20 20 53039 49787 5 1000 35465 53197 = true := by
  decide +kernel

private theorem partW825k20h20_29 : entry false policyW825k20h20 20 20 49787 44661 5 1000 35465 53197 = true := by
  decide +kernel

private theorem partW825k20h20_30 : entry false policyW825k20h20 20 20 44661 36490 5 1000 35465 53197 = true := by
  decide +kernel

private theorem partW825k20h20_31 : entry false policyW825k20h20 20 20 36490 22671 5 1000 35465 53197 = true := by
  decide +kernel

private theorem partW825k20h20_32 : entry false policyW825k20h20 20 20 22671 0 4 1000 35465 53197 = true := by
  decide +kernel

private theorem partW825k20h20_33 : entry false policyW825k20h20 20 20 57759 56940 5 1999 53197 70930 = true := by
  decide +kernel

private theorem partW825k20h20_34 : entry false policyW825k20h20 20 20 56940 56111 5 1000 53197 70930 = true := by
  decide +kernel

private theorem partW825k20h20_35 : entry false policyW825k20h20 20 20 56111 54874 5 1000 53197 70930 = true := by
  decide +kernel

private theorem partW825k20h20_36 : entry false policyW825k20h20 20 20 54874 52863 5 1000 53197 70930 = true := by
  decide +kernel

private theorem partW825k20h20_37 : entry false policyW825k20h20 20 20 52863 49783 5 1000 53197 70930 = true := by
  decide +kernel

private theorem partW825k20h20_38 : entry false policyW825k20h20 20 20 49783 44853 5 1000 53197 70930 = true := by
  decide +kernel

private theorem partW825k20h20_39 : entry false policyW825k20h20 20 20 44853 36798 5 1000 53197 70930 = true := by
  decide +kernel

private theorem partW825k20h20_40 : entry false policyW825k20h20 20 20 36798 22698 5 1000 53197 70930 = true := by
  decide +kernel

private theorem chainW825k20h20_41 : ChainAt false policyW825k20h20 20 20 22698 53197 70930 :=
  ChainAt.close (by decide +kernel : min 70930 (Maple.exteriorCost 22698) < 53197)

private theorem chainW825k20h20_24 : ChainAt false policyW825k20h20 20 20 57759 35465 70930 :=
  ChainAt.split (mid:=53197) (ChainAt.cons partW825k20h20_25 (ChainAt.cons partW825k20h20_26 (ChainAt.cons partW825k20h20_27 (ChainAt.cons partW825k20h20_28 (ChainAt.cons partW825k20h20_29 (ChainAt.cons partW825k20h20_30 (ChainAt.cons partW825k20h20_31 (ChainAt.endAt partW825k20h20_32)))))))) (ChainAt.cons partW825k20h20_33 (ChainAt.cons partW825k20h20_34 (ChainAt.cons partW825k20h20_35 (ChainAt.cons partW825k20h20_36 (ChainAt.cons partW825k20h20_37 (ChainAt.cons partW825k20h20_38 (ChainAt.cons partW825k20h20_39 (ChainAt.cons partW825k20h20_40 (chainW825k20h20_41)))))))))

private theorem chainW825k20h20_14 : ChainAt false policyW825k20h20 20 20 58517 0 70930 :=
  ChainAt.split (mid:=35465) (ChainAt.cons partW825k20h20_15 (ChainAt.cons partW825k20h20_16 (ChainAt.cons partW825k20h20_17 (ChainAt.cons partW825k20h20_18 (ChainAt.cons partW825k20h20_19 (ChainAt.cons partW825k20h20_20 (ChainAt.cons partW825k20h20_21 (ChainAt.endAt partW825k20h20_22)))))))) (ChainAt.cons partW825k20h20_23 (chainW825k20h20_24))

private theorem chainW825k20h20_13 : ChainAt false policyW825k20h20 20 20 59031 0 70930 :=
  ChainAt.cons partW825k20h20_13 (chainW825k20h20_14)

private theorem partW825k20h20_42 : entry false policyW825k20h20 20 20 65899 64310 5 1999 70930 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_43 : entry false policyW825k20h20 20 20 64310 62976 5 1999 70930 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_44 : entry false policyW825k20h20 20 20 62976 62074 5 1999 70930 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_45 : entry false policyW825k20h20 20 20 62074 61549 5 1999 70930 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_47 : entry false policyW825k20h20 20 20 61549 59717 5 1999 70930 101356 = true := by
  decide +kernel

private theorem partW825k20h20_48 : entry false policyW825k20h20 20 20 59717 58819 5 1999 70930 101356 = true := by
  decide +kernel

private theorem partW825k20h20_49 : entry false policyW825k20h20 20 20 58819 58282 5 1999 70930 101356 = true := by
  decide +kernel

private theorem partW825k20h20_51 : entry false policyW825k20h20 20 20 58282 57273 5 1999 70930 86143 = true := by
  decide +kernel

private theorem partW825k20h20_52 : entry false policyW825k20h20 20 20 57273 56658 5 1000 70930 86143 = true := by
  decide +kernel

private theorem partW825k20h20_53 : entry false policyW825k20h20 20 20 56658 55732 5 1000 70930 86143 = true := by
  decide +kernel

private theorem partW825k20h20_54 : entry false policyW825k20h20 20 20 55732 54275 5 1000 70930 86143 = true := by
  decide +kernel

private theorem partW825k20h20_55 : entry false policyW825k20h20 20 20 54275 51904 5 1000 70930 86143 = true := by
  decide +kernel

private theorem partW825k20h20_56 : entry false policyW825k20h20 20 20 51904 48087 5 1000 70930 86143 = true := by
  decide +kernel

private theorem partW825k20h20_57 : entry false policyW825k20h20 20 20 48087 41619 5 1000 70930 86143 = true := by
  decide +kernel

private theorem partW825k20h20_58 : entry false policyW825k20h20 20 20 41619 30078 5 1000 70930 86143 = true := by
  decide +kernel

private theorem chainW825k20h20_59 : ChainAt false policyW825k20h20 20 20 30078 70930 86143 :=
  ChainAt.close (by decide +kernel : min 86143 (Maple.exteriorCost 30078) < 70930)

private theorem partW825k20h20_60 : entry false policyW825k20h20 20 20 58282 57144 5 1999 86143 101356 = true := by
  decide +kernel

private theorem partW825k20h20_61 : entry false policyW825k20h20 20 20 57144 56296 5 1000 86143 101356 = true := by
  decide +kernel

private theorem partW825k20h20_62 : entry false policyW825k20h20 20 20 56296 54972 5 1000 86143 101356 = true := by
  decide +kernel

private theorem partW825k20h20_63 : entry false policyW825k20h20 20 20 54972 52697 5 1000 86143 101356 = true := by
  decide +kernel

private theorem partW825k20h20_64 : entry false policyW825k20h20 20 20 52697 48822 5 1000 86143 101356 = true := by
  decide +kernel

private theorem partW825k20h20_65 : entry false policyW825k20h20 20 20 48822 41850 5 1000 86143 101356 = true := by
  decide +kernel

private theorem partW825k20h20_66 : entry false policyW825k20h20 20 20 41850 27721 5 1000 86143 101356 = true := by
  decide +kernel

private theorem chainW825k20h20_67 : ChainAt false policyW825k20h20 20 20 27721 86143 101356 :=
  ChainAt.close (by decide +kernel : min 101356 (Maple.exteriorCost 27721) < 86143)

private theorem chainW825k20h20_50 : ChainAt false policyW825k20h20 20 20 58282 70930 101356 :=
  ChainAt.split (mid:=86143) (ChainAt.cons partW825k20h20_51 (ChainAt.cons partW825k20h20_52 (ChainAt.cons partW825k20h20_53 (ChainAt.cons partW825k20h20_54 (ChainAt.cons partW825k20h20_55 (ChainAt.cons partW825k20h20_56 (ChainAt.cons partW825k20h20_57 (ChainAt.cons partW825k20h20_58 (chainW825k20h20_59))))))))) (ChainAt.cons partW825k20h20_60 (ChainAt.cons partW825k20h20_61 (ChainAt.cons partW825k20h20_62 (ChainAt.cons partW825k20h20_63 (ChainAt.cons partW825k20h20_64 (ChainAt.cons partW825k20h20_65 (ChainAt.cons partW825k20h20_66 (chainW825k20h20_67))))))))

private theorem partW825k20h20_68 : entry false policyW825k20h20 20 20 61549 59344 5 1999 101356 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_69 : entry false policyW825k20h20 20 20 59344 57712 5 1999 101356 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_70 : entry false policyW825k20h20 20 20 57712 56286 5 1999 101356 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_71 : entry false policyW825k20h20 20 20 56286 54361 5 1000 101356 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_72 : entry false policyW825k20h20 20 20 54361 50421 5 1000 101356 1000000 = true := by
  decide +kernel

private theorem partW825k20h20_73 : entry false policyW825k20h20 20 20 50421 42472 5 1000 101356 1000000 = true := by
  decide +kernel

private theorem chainW825k20h20_74 : ChainAt false policyW825k20h20 20 20 42472 101356 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 42472) < 101356)

private theorem chainW825k20h20_46 : ChainAt false policyW825k20h20 20 20 61549 70930 1000000 :=
  ChainAt.split (mid:=101356) (ChainAt.cons partW825k20h20_47 (ChainAt.cons partW825k20h20_48 (ChainAt.cons partW825k20h20_49 (chainW825k20h20_50)))) (ChainAt.cons partW825k20h20_68 (ChainAt.cons partW825k20h20_69 (ChainAt.cons partW825k20h20_70 (ChainAt.cons partW825k20h20_71 (ChainAt.cons partW825k20h20_72 (ChainAt.cons partW825k20h20_73 (chainW825k20h20_74)))))))

private theorem chainW825k20h20_45 : ChainAt false policyW825k20h20 20 20 62074 70930 1000000 :=
  ChainAt.cons partW825k20h20_45 (chainW825k20h20_46)

private theorem chainW825k20h20_9 : ChainAt false policyW825k20h20 20 20 65899 0 1000000 :=
  ChainAt.split (mid:=70930) (ChainAt.cons partW825k20h20_10 (ChainAt.cons partW825k20h20_11 (ChainAt.cons partW825k20h20_12 (chainW825k20h20_13)))) (ChainAt.cons partW825k20h20_42 (ChainAt.cons partW825k20h20_43 (ChainAt.cons partW825k20h20_44 (chainW825k20h20_45))))

private theorem coverW825k20h20 : Covers false policyW825k20h20 20 20 :=
  ChainAt.cons partW825k20h20_0 (ChainAt.cons partW825k20h20_1 (ChainAt.cons partW825k20h20_2 (ChainAt.cons partW825k20h20_3 (ChainAt.cons partW825k20h20_4 (ChainAt.cons partW825k20h20_5 (ChainAt.cons partW825k20h20_6 (ChainAt.cons partW825k20h20_7 (ChainAt.cons partW825k20h20_8 (chainW825k20h20_9)))))))))

theorem rangeW825k20h20 : Section false 825 849 20 20 :=
  section_of (p:=8289) (u:=97464) (P:=44135) coverW825k20h20 tollW825k20h20 gainW825k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
