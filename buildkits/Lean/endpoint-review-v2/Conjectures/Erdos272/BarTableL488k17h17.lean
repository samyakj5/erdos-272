module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 488 to 499, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL488k17h17 : Mid.Policy := ⟨488, 499, 36, 17, 12049, 104928, false⟩

private theorem gainL488k17h17 : WorstPoint.Gram.checkGain true 16 39231 488 12 = true := by
  decide +kernel

private theorem tollL488k17h17 : WorstPoint.crestToll policyL488k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL488k17h17_1 : entry false policyL488k17h17 17 17 254000 238885 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL488k17h17_2 : entry false policyL488k17h17 17 17 238885 231542 4 6055966091 0 500000 = true := by
  decide +kernel

private theorem partL488k17h17_3 : entry false policyL488k17h17 17 17 231542 225487 4 6055935809 0 500000 = true := by
  decide +kernel

private theorem partL488k17h17_4 : entry false policyL488k17h17 17 17 225487 223341 4 6055910475 0 500000 = true := by
  decide +kernel

private theorem partL488k17h17_5 : entry false policyL488k17h17 17 17 223341 220713 4 5853901213 0 500000 = true := by
  decide +kernel

private theorem partL488k17h17_7 : entry false policyL488k17h17 17 17 220713 205677 4 5653889859 0 250000 = true := by
  decide +kernel

private theorem partL488k17h17_8 : entry false policyL488k17h17 17 17 205677 198002 4 5451824517 0 250000 = true := by
  decide +kernel

private theorem partL488k17h17_9 : entry false policyL488k17h17 17 17 198002 192959 4 5451790349 0 250000 = true := by
  decide +kernel

private theorem partL488k17h17_10 : entry false policyL488k17h17 17 17 192959 190194 4 5253767337 0 250000 = true := by
  decide +kernel

private theorem partL488k17h17_11 : entry false policyL488k17h17 17 17 190194 188279 4 5253754703 0 250000 = true := by
  decide +kernel

private theorem partL488k17h17_13 : entry false policyL488k17h17 17 17 188279 175744 4 5051745697 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_14 : entry false policyL488k17h17 17 17 175744 164609 4 4851686725 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_15 : entry false policyL488k17h17 17 17 164609 155586 4 4851632733 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_16 : entry false policyL488k17h17 17 17 155586 149869 4 4851587627 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_17 : entry false policyL488k17h17 17 17 149869 144916 4 4851558369 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_18 : entry false policyL488k17h17 17 17 144916 141409 4 4651532365 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_19 : entry false policyL488k17h17 17 17 141409 139467 4 4651513827 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_20 : entry false policyL488k17h17 17 17 139467 136932 4 4651503463 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_21 : entry false policyL488k17h17 17 17 136932 135706 4 4651489825 0 125000 = true := by
  decide +kernel

private theorem partL488k17h17_23 : entry false policyL488k17h17 17 17 135706 125959 5 4653483185 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_24 : entry false policyL488k17h17 17 17 125959 117961 5 4653429283 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_25 : entry false policyL488k17h17 17 17 117961 108086 5 4673383493 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_26 : entry false policyL488k17h17 17 17 108086 99423 5 4673324731 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_27 : entry false policyL488k17h17 17 17 99423 92488 5 4675270933 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_28 : entry false policyL488k17h17 17 17 92488 87320 5 612039833512 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_29 : entry false policyL488k17h17 17 17 87320 80193 5 632261819260 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_30 : entry false policyL488k17h17 17 17 80193 70448 5 660481798216 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_31 : entry false policyL488k17h17 17 17 70448 58120 5 699725766406 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_32 : entry false policyL488k17h17 17 17 58120 42798 5 750523719846 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_33 : entry false policyL488k17h17 17 17 42798 20902 4 832508 0 62500 = true := by
  decide +kernel

private theorem partL488k17h17_34 : entry false policyL488k17h17 17 17 20902 0 3 583302 0 62500 = true := by
  decide +kernel

private theorem chainL488k17h17_27 : ChainAt false policyL488k17h17 17 17 99423 0 62500 :=
  ChainAt.cons partL488k17h17_27 (ChainAt.cons partL488k17h17_28 (ChainAt.cons partL488k17h17_29 (ChainAt.cons partL488k17h17_30 (ChainAt.cons partL488k17h17_31 (ChainAt.cons partL488k17h17_32 (ChainAt.cons partL488k17h17_33 (ChainAt.endAt partL488k17h17_34)))))))

private theorem partL488k17h17_35 : entry false policyL488k17h17 17 17 135706 119800 5 4853433669 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_36 : entry false policyL488k17h17 17 17 119800 106482 5 4873331713 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_37 : entry false policyL488k17h17 17 17 106482 95672 5 4875239111 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_38 : entry false policyL488k17h17 17 17 95672 87327 5 4875157801 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_39 : entry false policyL488k17h17 17 17 87327 81026 5 4895090331 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_40 : entry false policyL488k17h17 17 17 81026 75752 5 424621455754 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_41 : entry false policyL488k17h17 17 17 75752 69155 5 983030 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_42 : entry false policyL488k17h17 17 17 69155 59727 5 918738 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_43 : entry false policyL488k17h17 17 17 59727 46213 5 816482 62500 125000 = true := by
  decide +kernel

private theorem partL488k17h17_44 : entry false policyL488k17h17 17 17 46213 22424 5 635008 62500 125000 = true := by
  decide +kernel

private theorem chainL488k17h17_45 : ChainAt false policyL488k17h17 17 17 22424 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 22424) < 62500)

private theorem chainL488k17h17_39 : ChainAt false policyL488k17h17 17 17 87327 62500 125000 :=
  ChainAt.cons partL488k17h17_39 (ChainAt.cons partL488k17h17_40 (ChainAt.cons partL488k17h17_41 (ChainAt.cons partL488k17h17_42 (ChainAt.cons partL488k17h17_43 (ChainAt.cons partL488k17h17_44 (chainL488k17h17_45))))))

private theorem chainL488k17h17_22 : ChainAt false policyL488k17h17 17 17 135706 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL488k17h17_23 (ChainAt.cons partL488k17h17_24 (ChainAt.cons partL488k17h17_25 (ChainAt.cons partL488k17h17_26 (chainL488k17h17_27))))) (ChainAt.cons partL488k17h17_35 (ChainAt.cons partL488k17h17_36 (ChainAt.cons partL488k17h17_37 (ChainAt.cons partL488k17h17_38 (chainL488k17h17_39)))))

private theorem chainL488k17h17_13 : ChainAt false policyL488k17h17 17 17 188279 0 125000 :=
  ChainAt.cons partL488k17h17_13 (ChainAt.cons partL488k17h17_14 (ChainAt.cons partL488k17h17_15 (ChainAt.cons partL488k17h17_16 (ChainAt.cons partL488k17h17_17 (ChainAt.cons partL488k17h17_18 (ChainAt.cons partL488k17h17_19 (ChainAt.cons partL488k17h17_20 (ChainAt.cons partL488k17h17_21 (chainL488k17h17_22)))))))))

private theorem partL488k17h17_46 : entry false policyL488k17h17 17 17 188279 170219 4 5053700527 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_47 : entry false policyL488k17h17 17 17 170219 155869 4 5053596469 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_48 : entry false policyL488k17h17 17 17 155869 143916 4 4851507411 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_49 : entry false policyL488k17h17 17 17 143916 130334 5 5053428453 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_50 : entry false policyL488k17h17 17 17 130334 119337 5 5053331429 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_51 : entry false policyL488k17h17 17 17 119337 110657 5 5075245921 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_52 : entry false policyL488k17h17 17 17 110657 103478 5 5075172771 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_53 : entry false policyL488k17h17 17 17 103478 96078 5 5075107513 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_54 : entry false policyL488k17h17 17 17 96078 88726 5 5075034509 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_55 : entry false policyL488k17h17 17 17 88726 81880 5 5074954421 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_56 : entry false policyL488k17h17 17 17 81880 74958 5 5094870489 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_57 : entry false policyL488k17h17 17 17 74958 65159 5 766692 125000 250000 = true := by
  decide +kernel

private theorem partL488k17h17_58 : entry false policyL488k17h17 17 17 65159 46116 5 258468837574 125000 250000 = true := by
  decide +kernel

private theorem chainL488k17h17_59 : ChainAt false policyL488k17h17 17 17 46116 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 46116) < 125000)

private theorem chainL488k17h17_46 : ChainAt false policyL488k17h17 17 17 188279 125000 250000 :=
  ChainAt.cons partL488k17h17_46 (ChainAt.cons partL488k17h17_47 (ChainAt.cons partL488k17h17_48 (ChainAt.cons partL488k17h17_49 (ChainAt.cons partL488k17h17_50 (ChainAt.cons partL488k17h17_51 (ChainAt.cons partL488k17h17_52 (ChainAt.cons partL488k17h17_53 (ChainAt.cons partL488k17h17_54 (ChainAt.cons partL488k17h17_55 (ChainAt.cons partL488k17h17_56 (ChainAt.cons partL488k17h17_57 (ChainAt.cons partL488k17h17_58 (chainL488k17h17_59)))))))))))))

private theorem chainL488k17h17_12 : ChainAt false policyL488k17h17 17 17 188279 0 250000 :=
  ChainAt.split (mid:=125000) (chainL488k17h17_13) (chainL488k17h17_46)

private theorem partL488k17h17_60 : entry false policyL488k17h17 17 17 220713 200939 4 1839695 250000 500000 = true := by
  decide +kernel

private theorem partL488k17h17_61 : entry false policyL488k17h17 17 17 200939 184025 4 5651721033 250000 500000 = true := by
  decide +kernel

private theorem partL488k17h17_62 : entry false policyL488k17h17 17 17 184025 169361 4 5253603141 250000 500000 = true := by
  decide +kernel

private theorem partL488k17h17_63 : entry false policyL488k17h17 17 17 169361 154354 4 1484683 250000 500000 = true := by
  decide +kernel

private theorem partL488k17h17_64 : entry false policyL488k17h17 17 17 154354 137996 5 1353333 250000 500000 = true := by
  decide +kernel

private theorem partL488k17h17_65 : entry false policyL488k17h17 17 17 137996 119810 5 1181711 250000 500000 = true := by
  decide +kernel

private theorem partL488k17h17_66 : entry false policyL488k17h17 17 17 119810 96548 5 913609 250000 500000 = true := by
  decide +kernel

private theorem chainL488k17h17_67 : ChainAt false policyL488k17h17 17 17 96548 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 96548) < 250000)

private theorem chainL488k17h17_66 : ChainAt false policyL488k17h17 17 17 119810 250000 500000 :=
  ChainAt.cons partL488k17h17_66 (chainL488k17h17_67)

private theorem chainL488k17h17_6 : ChainAt false policyL488k17h17 17 17 220713 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL488k17h17_7 (ChainAt.cons partL488k17h17_8 (ChainAt.cons partL488k17h17_9 (ChainAt.cons partL488k17h17_10 (ChainAt.cons partL488k17h17_11 (chainL488k17h17_12)))))) (ChainAt.cons partL488k17h17_60 (ChainAt.cons partL488k17h17_61 (ChainAt.cons partL488k17h17_62 (ChainAt.cons partL488k17h17_63 (ChainAt.cons partL488k17h17_64 (ChainAt.cons partL488k17h17_65 (chainL488k17h17_66)))))))

private theorem partL488k17h17_68 : entry false policyL488k17h17 17 17 254000 217557 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL488k17h17_69 : entry false policyL488k17h17 17 17 217557 174275 5 1698481 500000 1000000 = true := by
  decide +kernel

private theorem chainL488k17h17_70 : ChainAt false policyL488k17h17 17 17 174275 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 174275) < 500000)

private theorem chainL488k17h17_0 : ChainAt false policyL488k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL488k17h17_1 (ChainAt.cons partL488k17h17_2 (ChainAt.cons partL488k17h17_3 (ChainAt.cons partL488k17h17_4 (ChainAt.cons partL488k17h17_5 (chainL488k17h17_6)))))) (ChainAt.cons partL488k17h17_68 (ChainAt.cons partL488k17h17_69 (chainL488k17h17_70)))

private theorem coverL488k17h17 : Covers false policyL488k17h17 17 17 :=
  chainL488k17h17_0

theorem rangeL488k17h17 : Section 488 499 17 17 :=
  section_of (N:=488) (M:=499) (k:=17) (H:=17) (p:=12049) (u:=104928) (P:=39231) coverL488k17h17 tollL488k17h17 gainL488k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
