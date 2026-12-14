module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k22h23 : Mid.Policy := ⟨575, 631, 8, 5, 13019, 100693, false⟩

private theorem gainW575k22h23 : WorstPoint.Gram.checkGain false 22 42286 575 57 = true := by
  decide +kernel

private theorem tollW575k22h23 : WorstPoint.crestToll policyW575k22h23 23 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k22h23_0 : entry false policyW575k22h23 22 23 254000 201280 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_1 : entry false policyW575k22h23 22 23 201280 199381 5 209074007152 0 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_2 : entry false policyW575k22h23 22 23 199381 198057 5 215264004856 0 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_3 : entry false policyW575k22h23 22 23 198057 197128 5 219588003240 0 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_4 : entry false policyW575k22h23 22 23 197128 196473 5 222626002098 0 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_5 : entry false policyW575k22h23 22 23 196473 196009 5 224772001292 0 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_6 : entry false policyW575k22h23 22 23 196009 195679 5 226292000718 0 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_7 : entry false policyW575k22h23 22 23 195679 195445 5 227374000308 0 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_9 : entry false policyW575k22h23 22 23 195445 180477 5 228142000018 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_10 : entry false policyW575k22h23 22 23 180477 167888 5 277751980564 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_11 : entry false policyW575k22h23 22 23 167888 158553 5 320287962762 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_12 : entry false policyW575k22h23 22 23 158553 151470 5 352333948592 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_13 : entry false policyW575k22h23 22 23 151470 145955 5 376949937224 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_14 : entry false policyW575k22h23 22 23 145955 141683 5 396299927972 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_15 : entry false policyW575k22h23 22 23 141683 138404 5 411403920546 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_16 : entry false policyW575k22h23 22 23 138404 135951 5 423065914682 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_17 : entry false policyW575k22h23 22 23 135951 134009 5 431827910198 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_18 : entry false policyW575k22h23 22 23 134009 132473 5 438791906590 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_19 : entry false policyW575k22h23 22 23 132473 131371 5 444313903696 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_20 : entry false policyW575k22h23 22 23 131371 130541 5 448283901598 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_21 : entry false policyW575k22h23 22 23 130541 129901 5 451279900008 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_22 : entry false policyW575k22h23 22 23 129901 129432 5 453591898772 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_23 : entry false policyW575k22h23 22 23 129432 129097 5 455287897864 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_24 : entry false policyW575k22h23 22 23 129097 128790 5 456499897212 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_25 : entry false policyW575k22h23 22 23 128790 128437 5 457611896614 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_26 : entry false policyW575k22h23 22 23 128437 128189 5 458889895924 0 266430 = true := by
  decide +kernel

private theorem partW575k22h23_28 : entry false policyW575k22h23 22 23 128189 111666 5 459789895438 0 133215 = true := by
  decide +kernel

private theorem partW575k22h23_29 : entry false policyW575k22h23 22 23 111666 90264 5 520521860690 0 133215 = true := by
  decide +kernel

private theorem partW575k22h23_30 : entry false policyW575k22h23 22 23 90264 68095 5 1205270 0 133215 = true := by
  decide +kernel

private theorem partW575k22h23_31 : entry false policyW575k22h23 22 23 68095 42577 5 1047312 0 133215 = true := by
  decide +kernel

private theorem partW575k22h23_32 : entry false policyW575k22h23 22 23 42577 8017 5 828878 0 133215 = true := by
  decide +kernel

private theorem partW575k22h23_33 : entry false policyW575k22h23 22 23 8017 0 2 361662 0 133215 = true := by
  decide +kernel

private theorem partW575k22h23_34 : entry false policyW575k22h23 22 23 128189 114928 5 1297700 133215 266430 = true := by
  decide +kernel

private theorem partW575k22h23_35 : entry false policyW575k22h23 22 23 114928 101802 5 28717217414 133215 266430 = true := by
  decide +kernel

private theorem partW575k22h23_36 : entry false policyW575k22h23 22 23 101802 81225 5 1066244 133215 266430 = true := by
  decide +kernel

private theorem partW575k22h23_37 : entry false policyW575k22h23 22 23 81225 53217 5 822086 133215 266430 = true := by
  decide +kernel

private theorem chainW575k22h23_38 : ChainAt false policyW575k22h23 22 23 53217 133215 266430 :=
  ChainAt.close (by decide +kernel : min 266430 (Maple.exteriorCost 53217) < 133215)

private theorem chainW575k22h23_27 : ChainAt false policyW575k22h23 22 23 128189 0 266430 :=
  ChainAt.split (mid:=133215) (ChainAt.cons partW575k22h23_28 (ChainAt.cons partW575k22h23_29 (ChainAt.cons partW575k22h23_30 (ChainAt.cons partW575k22h23_31 (ChainAt.cons partW575k22h23_32 (ChainAt.endAt partW575k22h23_33)))))) (ChainAt.cons partW575k22h23_34 (ChainAt.cons partW575k22h23_35 (ChainAt.cons partW575k22h23_36 (ChainAt.cons partW575k22h23_37 (chainW575k22h23_38)))))

private theorem chainW575k22h23_13 : ChainAt false policyW575k22h23 22 23 151470 0 266430 :=
  ChainAt.cons partW575k22h23_13 (ChainAt.cons partW575k22h23_14 (ChainAt.cons partW575k22h23_15 (ChainAt.cons partW575k22h23_16 (ChainAt.cons partW575k22h23_17 (ChainAt.cons partW575k22h23_18 (ChainAt.cons partW575k22h23_19 (ChainAt.cons partW575k22h23_20 (ChainAt.cons partW575k22h23_21 (ChainAt.cons partW575k22h23_22 (ChainAt.cons partW575k22h23_23 (ChainAt.cons partW575k22h23_24 (ChainAt.cons partW575k22h23_25 (ChainAt.cons partW575k22h23_26 (chainW575k22h23_27))))))))))))))

private theorem partW575k22h23_39 : entry false policyW575k22h23 22 23 195445 191560 5 1667574 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_40 : entry false policyW575k22h23 22 23 191560 188335 5 1639756 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_41 : entry false policyW575k22h23 22 23 188335 185498 5 1616120 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_42 : entry false policyW575k22h23 22 23 185498 182898 5 1594892 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_43 : entry false policyW575k22h23 22 23 182898 178251 5 1575056 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_44 : entry false policyW575k22h23 22 23 178251 170856 5 1538626 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_45 : entry false policyW575k22h23 22 23 170856 161727 5 1477750 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_46 : entry false policyW575k22h23 22 23 161727 150648 5 1396680 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_47 : entry false policyW575k22h23 22 23 150648 136594 5 1286616 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_48 : entry false policyW575k22h23 22 23 136594 116921 5 1117752 266430 1000000 = true := by
  decide +kernel

private theorem partW575k22h23_49 : entry false policyW575k22h23 22 23 116921 81837 5 688804 266430 1000000 = true := by
  decide +kernel

private theorem chainW575k22h23_50 : ChainAt false policyW575k22h23 22 23 81837 266430 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 81837) < 266430)

private theorem chainW575k22h23_43 : ChainAt false policyW575k22h23 22 23 182898 266430 1000000 :=
  ChainAt.cons partW575k22h23_43 (ChainAt.cons partW575k22h23_44 (ChainAt.cons partW575k22h23_45 (ChainAt.cons partW575k22h23_46 (ChainAt.cons partW575k22h23_47 (ChainAt.cons partW575k22h23_48 (ChainAt.cons partW575k22h23_49 (chainW575k22h23_50)))))))

private theorem chainW575k22h23_8 : ChainAt false policyW575k22h23 22 23 195445 0 1000000 :=
  ChainAt.split (mid:=266430) (ChainAt.cons partW575k22h23_9 (ChainAt.cons partW575k22h23_10 (ChainAt.cons partW575k22h23_11 (ChainAt.cons partW575k22h23_12 (chainW575k22h23_13))))) (ChainAt.cons partW575k22h23_39 (ChainAt.cons partW575k22h23_40 (ChainAt.cons partW575k22h23_41 (ChainAt.cons partW575k22h23_42 (chainW575k22h23_43)))))

private theorem coverW575k22h23 : Covers false policyW575k22h23 22 23 :=
  ChainAt.cons partW575k22h23_0 (ChainAt.cons partW575k22h23_1 (ChainAt.cons partW575k22h23_2 (ChainAt.cons partW575k22h23_3 (ChainAt.cons partW575k22h23_4 (ChainAt.cons partW575k22h23_5 (ChainAt.cons partW575k22h23_6 (ChainAt.cons partW575k22h23_7 (chainW575k22h23_8))))))))

theorem rangeW575k22h23 : Section false 575 631 22 23 :=
  section_of (p:=13019) (u:=100693) (P:=42286) coverW575k22h23 tollW575k22h23 gainW575k22h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
