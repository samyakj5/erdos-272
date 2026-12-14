module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 785 to 799, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW785k20h20 : Mid.Policy := ⟨785, 799, 8, 5, 8672, 98107, false⟩

private theorem gainW785k20h20 : WorstPoint.Gram.checkGain false 20 43897 785 15 = true := by
  decide +kernel

private theorem tollW785k20h20 : WorstPoint.hitToll policyW785k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW785k20h20_0 : entry false policyW785k20h20 20 20 254000 135998 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_1 : entry false policyW785k20h20 20 20 135998 115521 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_2 : entry false policyW785k20h20 20 20 115521 99324 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_3 : entry false policyW785k20h20 20 20 99324 89757 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_4 : entry false policyW785k20h20 20 20 89757 84445 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_5 : entry false policyW785k20h20 20 20 84445 81332 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_6 : entry false policyW785k20h20 20 20 81332 77889 5 1247179 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_7 : entry false policyW785k20h20 20 20 77889 75589 5 1171441 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_8 : entry false policyW785k20h20 20 20 75589 73996 5 1136685 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_9 : entry false policyW785k20h20 20 20 73996 73090 5 1115887 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_10 : entry false policyW785k20h20 20 20 73090 72600 5 1104913 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_11 : entry false policyW785k20h20 20 20 72600 72259 5 1099193 0 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_13 : entry false policyW785k20h20 20 20 72259 68197 5 1095295 0 78407 = true := by
  decide +kernel

private theorem partW785k20h20_14 : entry false policyW785k20h20 20 20 68197 65786 5 1053043 0 78407 = true := by
  decide +kernel

private theorem partW785k20h20_15 : entry false policyW785k20h20 20 20 65786 63876 5 1030768 0 78407 = true := by
  decide +kernel

private theorem partW785k20h20_16 : entry false policyW785k20h20 20 20 63876 61016 5 1014232 0 78407 = true := by
  decide +kernel

private theorem partW785k20h20_17 : entry false policyW785k20h20 20 20 61016 56681 5 990858 0 78407 = true := by
  decide +kernel

private theorem partW785k20h20_18 : entry false policyW785k20h20 20 20 56681 50042 5 955112 0 78407 = true := by
  decide +kernel

private theorem partW785k20h20_19 : entry false policyW785k20h20 20 20 50042 39488 5 897604 0 78407 = true := by
  decide +kernel

private theorem partW785k20h20_20 : entry false policyW785k20h20 20 20 39488 21888 5 797664 0 78407 = true := by
  decide +kernel

private theorem partW785k20h20_21 : entry false policyW785k20h20 20 20 21888 0 3 594584 0 78407 = true := by
  decide +kernel

private theorem chainW785k20h20_13 : ChainAt false policyW785k20h20 20 20 72259 0 78407 :=
  ChainAt.cons partW785k20h20_13 (ChainAt.cons partW785k20h20_14 (ChainAt.cons partW785k20h20_15 (ChainAt.cons partW785k20h20_16 (ChainAt.cons partW785k20h20_17 (ChainAt.cons partW785k20h20_18 (ChainAt.cons partW785k20h20_19 (ChainAt.cons partW785k20h20_20 (ChainAt.endAt partW785k20h20_21))))))))

private theorem partW785k20h20_22 : entry false policyW785k20h20 20 20 72259 70849 5 1095295 78407 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_23 : entry false policyW785k20h20 20 20 70849 69865 5 1079821 78407 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_24 : entry false policyW785k20h20 20 20 69865 69163 5 1069565 78407 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_25 : entry false policyW785k20h20 20 20 69163 68413 5 1062487 78407 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_26 : entry false policyW785k20h20 20 20 68413 67881 5 1055127 78407 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_27 : entry false policyW785k20h20 20 20 67881 67553 5 1050023 78407 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_28 : entry false policyW785k20h20 20 20 67553 67229 5 1046923 78407 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_29 : entry false policyW785k20h20 20 20 67229 67000 5 1043893 78407 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_31 : entry false policyW785k20h20 20 20 67000 65221 5 1041769 78407 111419 = true := by
  decide +kernel

private theorem partW785k20h20_32 : entry false policyW785k20h20 20 20 65221 63169 5 1025782 78407 111419 = true := by
  decide +kernel

private theorem partW785k20h20_33 : entry false policyW785k20h20 20 20 63169 60022 5 1008326 78407 111419 = true := by
  decide +kernel

private theorem partW785k20h20_34 : entry false policyW785k20h20 20 20 60022 54964 5 982776 78407 111419 = true := by
  decide +kernel

private theorem partW785k20h20_35 : entry false policyW785k20h20 20 20 54964 46821 5 940578 78407 111419 = true := by
  decide +kernel

private theorem partW785k20h20_36 : entry false policyW785k20h20 20 20 46821 31990 5 868328 78407 111419 = true := by
  decide +kernel

private theorem chainW785k20h20_37 : ChainAt false policyW785k20h20 20 20 31990 78407 111419 :=
  ChainAt.close (by decide +kernel : min 111419 (Maple.exteriorCost 31990) < 78407)

private theorem chainW785k20h20_36 : ChainAt false policyW785k20h20 20 20 46821 78407 111419 :=
  ChainAt.cons partW785k20h20_36 (chainW785k20h20_37)

private theorem partW785k20h20_38 : entry false policyW785k20h20 20 20 67000 65007 5 1041769 111419 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_39 : entry false policyW785k20h20 20 20 65007 62324 5 1023916 111419 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_40 : entry false policyW785k20h20 20 20 62324 57561 5 1001408 111419 1000000 = true := by
  decide +kernel

private theorem partW785k20h20_41 : entry false policyW785k20h20 20 20 57561 48375 5 962476 111419 1000000 = true := by
  decide +kernel

private theorem chainW785k20h20_42 : ChainAt false policyW785k20h20 20 20 48375 111419 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 48375) < 111419)

private theorem chainW785k20h20_30 : ChainAt false policyW785k20h20 20 20 67000 78407 1000000 :=
  ChainAt.split (mid:=111419) (ChainAt.cons partW785k20h20_31 (ChainAt.cons partW785k20h20_32 (ChainAt.cons partW785k20h20_33 (ChainAt.cons partW785k20h20_34 (ChainAt.cons partW785k20h20_35 (chainW785k20h20_36)))))) (ChainAt.cons partW785k20h20_38 (ChainAt.cons partW785k20h20_39 (ChainAt.cons partW785k20h20_40 (ChainAt.cons partW785k20h20_41 (chainW785k20h20_42)))))

private theorem chainW785k20h20_22 : ChainAt false policyW785k20h20 20 20 72259 78407 1000000 :=
  ChainAt.cons partW785k20h20_22 (ChainAt.cons partW785k20h20_23 (ChainAt.cons partW785k20h20_24 (ChainAt.cons partW785k20h20_25 (ChainAt.cons partW785k20h20_26 (ChainAt.cons partW785k20h20_27 (ChainAt.cons partW785k20h20_28 (ChainAt.cons partW785k20h20_29 (chainW785k20h20_30))))))))

private theorem chainW785k20h20_12 : ChainAt false policyW785k20h20 20 20 72259 0 1000000 :=
  ChainAt.split (mid:=78407) (chainW785k20h20_13) (chainW785k20h20_22)

private theorem coverW785k20h20 : Covers false policyW785k20h20 20 20 :=
  ChainAt.cons partW785k20h20_0 (ChainAt.cons partW785k20h20_1 (ChainAt.cons partW785k20h20_2 (ChainAt.cons partW785k20h20_3 (ChainAt.cons partW785k20h20_4 (ChainAt.cons partW785k20h20_5 (ChainAt.cons partW785k20h20_6 (ChainAt.cons partW785k20h20_7 (ChainAt.cons partW785k20h20_8 (ChainAt.cons partW785k20h20_9 (ChainAt.cons partW785k20h20_10 (ChainAt.cons partW785k20h20_11 (chainW785k20h20_12))))))))))))

theorem rangeW785k20h20 : Section false 785 799 20 20 :=
  section_of (p:=8672) (u:=98107) (P:=43897) coverW785k20h20 tollW785k20h20 gainW785k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
