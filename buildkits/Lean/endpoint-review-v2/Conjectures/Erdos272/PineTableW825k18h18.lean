module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 825 to 849, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW825k18h18 : Mid.Policy := ⟨825, 849, 3, 2, 7723, 96252, false⟩

private theorem gainW825k18h18 : WorstPoint.Gram.checkGain false 18 40019 825 25 = true := by
  decide +kernel

private theorem tollW825k18h18 : WorstPoint.hitToll policyW825k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW825k18h18_0 : entry false policyW825k18h18 18 18 254000 124309 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_1 : entry false policyW825k18h18 18 18 124309 94216 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_2 : entry false policyW825k18h18 18 18 94216 74302 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_3 : entry false policyW825k18h18 18 18 74302 63279 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_4 : entry false policyW825k18h18 18 18 63279 56499 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_5 : entry false policyW825k18h18 18 18 56499 51561 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_6 : entry false policyW825k18h18 18 18 51561 48087 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_7 : entry false policyW825k18h18 18 18 48087 45607 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_8 : entry false policyW825k18h18 18 18 45607 43842 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_9 : entry false policyW825k18h18 18 18 43842 42548 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_10 : entry false policyW825k18h18 18 18 42548 41520 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_11 : entry false policyW825k18h18 18 18 41520 40781 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_12 : entry false policyW825k18h18 18 18 40781 40288 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_14 : entry false policyW825k18h18 18 18 40288 37480 5 1999 0 42057 = true := by
  decide +kernel

private theorem partW825k18h18_15 : entry false policyW825k18h18 18 18 37480 35832 5 1999 0 42057 = true := by
  decide +kernel

private theorem partW825k18h18_16 : entry false policyW825k18h18 18 18 35832 34800 5 1999 0 42057 = true := by
  decide +kernel

private theorem partW825k18h18_17 : entry false policyW825k18h18 18 18 34800 34062 5 1999 0 42057 = true := by
  decide +kernel

private theorem partW825k18h18_19 : entry false policyW825k18h18 18 18 34062 32443 5 1999 0 21028 = true := by
  decide +kernel

private theorem partW825k18h18_20 : entry false policyW825k18h18 18 18 32443 31464 5 1999 0 21028 = true := by
  decide +kernel

private theorem partW825k18h18_21 : entry false policyW825k18h18 18 18 31464 30703 5 1999 0 21028 = true := by
  decide +kernel

private theorem partW825k18h18_22 : entry false policyW825k18h18 18 18 30703 29909 4 1000 0 21028 = true := by
  decide +kernel

private theorem partW825k18h18_23 : entry false policyW825k18h18 18 18 29909 28232 4 1000 0 21028 = true := by
  decide +kernel

private theorem partW825k18h18_24 : entry false policyW825k18h18 18 18 28232 24682 4 1000 0 21028 = true := by
  decide +kernel

private theorem partW825k18h18_25 : entry false policyW825k18h18 18 18 24682 16098 4 1000 0 21028 = true := by
  decide +kernel

private theorem partW825k18h18_26 : entry false policyW825k18h18 18 18 16098 0 3 1000 0 21028 = true := by
  decide +kernel

private theorem partW825k18h18_27 : entry false policyW825k18h18 18 18 34062 32916 5 1999 21028 42057 = true := by
  decide +kernel

private theorem partW825k18h18_28 : entry false policyW825k18h18 18 18 32916 32194 5 1999 21028 42057 = true := by
  decide +kernel

private theorem partW825k18h18_29 : entry false policyW825k18h18 18 18 32194 31736 5 1999 21028 42057 = true := by
  decide +kernel

private theorem partW825k18h18_31 : entry false policyW825k18h18 18 18 31736 30706 5 1999 21028 31542 = true := by
  decide +kernel

private theorem partW825k18h18_32 : entry false policyW825k18h18 18 18 30706 29923 5 1999 21028 31542 = true := by
  decide +kernel

private theorem partW825k18h18_33 : entry false policyW825k18h18 18 18 29923 28285 4 1000 21028 31542 = true := by
  decide +kernel

private theorem partW825k18h18_34 : entry false policyW825k18h18 18 18 28285 24822 4 1000 21028 31542 = true := by
  decide +kernel

private theorem partW825k18h18_35 : entry false policyW825k18h18 18 18 24822 16348 4 1000 21028 31542 = true := by
  decide +kernel

private theorem partW825k18h18_36 : entry false policyW825k18h18 18 18 16348 0 3 1000 21028 31542 = true := by
  decide +kernel

private theorem chainW825k18h18_35 : ChainAt false policyW825k18h18 18 18 24822 21028 31542 :=
  ChainAt.cons partW825k18h18_35 (ChainAt.endAt partW825k18h18_36)

private theorem partW825k18h18_37 : entry false policyW825k18h18 18 18 31736 30649 5 1999 31542 42057 = true := by
  decide +kernel

private theorem partW825k18h18_38 : entry false policyW825k18h18 18 18 30649 29814 5 1999 31542 42057 = true := by
  decide +kernel

private theorem partW825k18h18_39 : entry false policyW825k18h18 18 18 29814 28128 4 1000 31542 42057 = true := by
  decide +kernel

private theorem partW825k18h18_40 : entry false policyW825k18h18 18 18 28128 24489 4 1000 31542 42057 = true := by
  decide +kernel

private theorem partW825k18h18_41 : entry false policyW825k18h18 18 18 24489 15498 4 1000 31542 42057 = true := by
  decide +kernel

private theorem chainW825k18h18_42 : ChainAt false policyW825k18h18 18 18 15498 31542 42057 :=
  ChainAt.close (by decide +kernel : min 42057 (Maple.exteriorCost 15498) < 31542)

private theorem chainW825k18h18_41 : ChainAt false policyW825k18h18 18 18 24489 31542 42057 :=
  ChainAt.cons partW825k18h18_41 (chainW825k18h18_42)

private theorem chainW825k18h18_30 : ChainAt false policyW825k18h18 18 18 31736 21028 42057 :=
  ChainAt.split (mid:=31542) (ChainAt.cons partW825k18h18_31 (ChainAt.cons partW825k18h18_32 (ChainAt.cons partW825k18h18_33 (ChainAt.cons partW825k18h18_34 (chainW825k18h18_35))))) (ChainAt.cons partW825k18h18_37 (ChainAt.cons partW825k18h18_38 (ChainAt.cons partW825k18h18_39 (ChainAt.cons partW825k18h18_40 (chainW825k18h18_41)))))

private theorem chainW825k18h18_18 : ChainAt false policyW825k18h18 18 18 34062 0 42057 :=
  ChainAt.split (mid:=21028) (ChainAt.cons partW825k18h18_19 (ChainAt.cons partW825k18h18_20 (ChainAt.cons partW825k18h18_21 (ChainAt.cons partW825k18h18_22 (ChainAt.cons partW825k18h18_23 (ChainAt.cons partW825k18h18_24 (ChainAt.cons partW825k18h18_25 (ChainAt.endAt partW825k18h18_26)))))))) (ChainAt.cons partW825k18h18_27 (ChainAt.cons partW825k18h18_28 (ChainAt.cons partW825k18h18_29 (chainW825k18h18_30))))

private theorem partW825k18h18_43 : entry false policyW825k18h18 18 18 40288 38230 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_44 : entry false policyW825k18h18 18 18 38230 36619 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_45 : entry false policyW825k18h18 18 18 36619 35208 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_46 : entry false policyW825k18h18 18 18 35208 33959 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_47 : entry false policyW825k18h18 18 18 33959 32903 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_48 : entry false policyW825k18h18 18 18 32903 32017 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_49 : entry false policyW825k18h18 18 18 32017 31216 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_50 : entry false policyW825k18h18 18 18 31216 30400 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_51 : entry false policyW825k18h18 18 18 30400 29603 5 1999 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_52 : entry false policyW825k18h18 18 18 29603 27835 4 1000 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_53 : entry false policyW825k18h18 18 18 27835 23800 4 1000 42057 1000000 = true := by
  decide +kernel

private theorem partW825k18h18_54 : entry false policyW825k18h18 18 18 23800 13347 4 1000 42057 1000000 = true := by
  decide +kernel

private theorem chainW825k18h18_55 : ChainAt false policyW825k18h18 18 18 13347 42057 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 13347) < 42057)

private theorem chainW825k18h18_13 : ChainAt false policyW825k18h18 18 18 40288 0 1000000 :=
  ChainAt.split (mid:=42057) (ChainAt.cons partW825k18h18_14 (ChainAt.cons partW825k18h18_15 (ChainAt.cons partW825k18h18_16 (ChainAt.cons partW825k18h18_17 (chainW825k18h18_18))))) (ChainAt.cons partW825k18h18_43 (ChainAt.cons partW825k18h18_44 (ChainAt.cons partW825k18h18_45 (ChainAt.cons partW825k18h18_46 (ChainAt.cons partW825k18h18_47 (ChainAt.cons partW825k18h18_48 (ChainAt.cons partW825k18h18_49 (ChainAt.cons partW825k18h18_50 (ChainAt.cons partW825k18h18_51 (ChainAt.cons partW825k18h18_52 (ChainAt.cons partW825k18h18_53 (ChainAt.cons partW825k18h18_54 (chainW825k18h18_55)))))))))))))

private theorem coverW825k18h18 : Covers false policyW825k18h18 18 18 :=
  ChainAt.cons partW825k18h18_0 (ChainAt.cons partW825k18h18_1 (ChainAt.cons partW825k18h18_2 (ChainAt.cons partW825k18h18_3 (ChainAt.cons partW825k18h18_4 (ChainAt.cons partW825k18h18_5 (ChainAt.cons partW825k18h18_6 (ChainAt.cons partW825k18h18_7 (ChainAt.cons partW825k18h18_8 (ChainAt.cons partW825k18h18_9 (ChainAt.cons partW825k18h18_10 (ChainAt.cons partW825k18h18_11 (ChainAt.cons partW825k18h18_12 (chainW825k18h18_13)))))))))))))

theorem rangeW825k18h18 : Section false 825 849 18 18 :=
  section_of (p:=7723) (u:=96252) (P:=40019) coverW825k18h18 tollW825k18h18 gainW825k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
