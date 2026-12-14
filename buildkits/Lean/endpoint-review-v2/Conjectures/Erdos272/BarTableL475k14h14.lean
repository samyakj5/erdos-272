module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 475 to 499, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL475k14h14 : Mid.Policy := ⟨475, 499, 36, 14, 11045, 100350, false⟩

private theorem gainL475k14h14 : WorstPoint.Gram.checkGain true 13 30093 475 25 = true := by
  decide +kernel

private theorem tollL475k14h14 : WorstPoint.crestToll policyL475k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL475k14h14_1 : entry false policyL475k14h14 14 14 254000 241335 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL475k14h14_2 : entry false policyL475k14h14 14 14 241335 238039 3 1970037 0 500000 = true := by
  decide +kernel

private theorem partL475k14h14_3 : entry false policyL475k14h14 14 14 238039 236825 3 1956571 0 500000 = true := by
  decide +kernel

private theorem partL475k14h14_5 : entry false policyL475k14h14 14 14 236825 221559 3 1951589 0 250000 = true := by
  decide +kernel

private theorem partL475k14h14_6 : entry false policyL475k14h14 14 14 221559 205544 3 5451893255 0 250000 = true := by
  decide +kernel

private theorem partL475k14h14_7 : entry false policyL475k14h14 14 14 205544 196589 3 5249823729 0 250000 = true := by
  decide +kernel

private theorem partL475k14h14_8 : entry false policyL475k14h14 14 14 196589 191324 3 5049783585 0 250000 = true := by
  decide +kernel

private theorem partL475k14h14_9 : entry false policyL475k14h14 14 14 191324 188858 3 5049759673 0 250000 = true := by
  decide +kernel

private theorem partL475k14h14_10 : entry false policyL475k14h14 14 14 188858 186741 3 4851748163 0 250000 = true := by
  decide +kernel

private theorem partL475k14h14_12 : entry false policyL475k14h14 14 14 186741 172518 3 4649738191 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_13 : entry false policyL475k14h14 14 14 172518 159788 3 4649671061 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_14 : entry false policyL475k14h14 14 14 159788 149393 3 4449608389 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_15 : entry false policyL475k14h14 14 14 149393 141119 3 4249555305 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_16 : entry false policyL475k14h14 14 14 141119 133758 3 4249511883 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_17 : entry false policyL475k14h14 14 14 133758 127523 3 4249472167 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_18 : entry false policyL475k14h14 14 14 127523 123062 3 4251437667 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_19 : entry false policyL475k14h14 14 14 123062 114886 3 4251412459 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_20 : entry false policyL475k14h14 14 14 114886 106136 4 4251365045 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_21 : entry false policyL475k14h14 14 14 106136 96888 4 4251312393 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_22 : entry false policyL475k14h14 14 14 96888 88958 4 4451254525 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_23 : entry false policyL475k14h14 14 14 88958 82762 4 4451202485 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_24 : entry false policyL475k14h14 14 14 82762 77692 4 4471160207 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_25 : entry false policyL475k14h14 14 14 77692 74215 4 4471124403 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_26 : entry false policyL475k14h14 14 14 74215 71686 4 4471099169 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_27 : entry false policyL475k14h14 14 14 71686 69710 4 4473080443 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_28 : entry false policyL475k14h14 14 14 69710 68492 4 4473065581 0 125000 = true := by
  decide +kernel

private theorem partL475k14h14_30 : entry false policyL475k14h14 14 14 68492 60685 4 4273056113 0 62500 = true := by
  decide +kernel

private theorem partL475k14h14_31 : entry false policyL475k14h14 14 14 60685 55507 4 4272994647 0 62500 = true := by
  decide +kernel

private theorem partL475k14h14_32 : entry false policyL475k14h14 14 14 55507 51690 4 4272951671 0 62500 = true := by
  decide +kernel

private theorem partL475k14h14_33 : entry false policyL475k14h14 14 14 51690 48971 4 4092918511 0 62500 = true := by
  decide +kernel

private theorem partL475k14h14_34 : entry false policyL475k14h14 14 14 48971 46942 4 4092894269 0 62500 = true := by
  decide +kernel

private theorem partL475k14h14_35 : entry false policyL475k14h14 14 14 46942 45430 4 4092875739 0 62500 = true := by
  decide +kernel

private theorem partL475k14h14_37 : entry false policyL475k14h14 14 14 45430 41455 4 3892861467 0 31250 = true := by
  decide +kernel

private theorem partL475k14h14_38 : entry false policyL475k14h14 14 14 41455 38728 4 3892823315 0 31250 = true := by
  decide +kernel

private theorem partL475k14h14_39 : entry false policyL475k14h14 14 14 38728 37179 4 3892796071 0 31250 = true := by
  decide +kernel

private theorem partL475k14h14_41 : entry false policyL475k14h14 14 14 37179 34858 4 3692779969 0 15625 = true := by
  decide +kernel

private theorem partL475k14h14_42 : entry false policyL475k14h14 14 14 34858 31330 4 922425674236 0 15625 = true := by
  decide +kernel

private theorem partL475k14h14_43 : entry false policyL475k14h14 14 14 31330 24597 4 938683651694 0 15625 = true := by
  decide +kernel

private theorem partL475k14h14_44 : entry false policyL475k14h14 14 14 24597 11517 4 970139602476 0 15625 = true := by
  decide +kernel

private theorem partL475k14h14_45 : entry false policyL475k14h14 14 14 11517 0 2 434270 0 15625 = true := by
  decide +kernel

private theorem chainL475k14h14_41 : ChainAt false policyL475k14h14 14 14 37179 0 15625 :=
  ChainAt.cons partL475k14h14_41 (ChainAt.cons partL475k14h14_42 (ChainAt.cons partL475k14h14_43 (ChainAt.cons partL475k14h14_44 (ChainAt.endAt partL475k14h14_45))))

private theorem partL475k14h14_46 : entry false policyL475k14h14 14 14 37179 34829 4 3892726323 15625 31250 = true := by
  decide +kernel

private theorem partL475k14h14_47 : entry false policyL475k14h14 14 14 34829 31416 4 861251555712 15625 31250 = true := by
  decide +kernel

private theorem partL475k14h14_48 : entry false policyL475k14h14 14 14 31416 24842 4 876801528382 15625 31250 = true := by
  decide +kernel

private theorem partL475k14h14_49 : entry false policyL475k14h14 14 14 24842 12050 4 907147466320 15625 31250 = true := by
  decide +kernel

private theorem partL475k14h14_50 : entry false policyL475k14h14 14 14 12050 0 2 298504 15625 31250 = true := by
  decide +kernel

private theorem chainL475k14h14_46 : ChainAt false policyL475k14h14 14 14 37179 15625 31250 :=
  ChainAt.cons partL475k14h14_46 (ChainAt.cons partL475k14h14_47 (ChainAt.cons partL475k14h14_48 (ChainAt.cons partL475k14h14_49 (ChainAt.endAt partL475k14h14_50))))

private theorem chainL475k14h14_40 : ChainAt false policyL475k14h14 14 14 37179 0 31250 :=
  ChainAt.split (mid:=15625) (chainL475k14h14_41) (chainL475k14h14_46)

private theorem partL475k14h14_51 : entry false policyL475k14h14 14 14 45430 40314 4 4092764981 31250 62500 = true := by
  decide +kernel

private theorem partL475k14h14_52 : entry false policyL475k14h14 14 14 40314 37045 4 4094703205 31250 62500 = true := by
  decide +kernel

private theorem partL475k14h14_53 : entry false policyL475k14h14 14 14 37045 35003 4 4094660345 31250 62500 = true := by
  decide +kernel

private theorem partL475k14h14_54 : entry false policyL475k14h14 14 14 35003 33685 4 4094631913 31250 62500 = true := by
  decide +kernel

private theorem partL475k14h14_55 : entry false policyL475k14h14 14 14 33685 31652 4 608672 31250 62500 = true := by
  decide +kernel

private theorem partL475k14h14_56 : entry false policyL475k14h14 14 14 31652 26847 4 577734 31250 62500 = true := by
  decide +kernel

private theorem partL475k14h14_57 : entry false policyL475k14h14 14 14 26847 14567 4 495822 31250 62500 = true := by
  decide +kernel

private theorem chainL475k14h14_58 : ChainAt false policyL475k14h14 14 14 14567 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 14567) < 31250)

private theorem chainL475k14h14_55 : ChainAt false policyL475k14h14 14 14 33685 31250 62500 :=
  ChainAt.cons partL475k14h14_55 (ChainAt.cons partL475k14h14_56 (ChainAt.cons partL475k14h14_57 (chainL475k14h14_58)))

private theorem chainL475k14h14_36 : ChainAt false policyL475k14h14 14 14 45430 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL475k14h14_37 (ChainAt.cons partL475k14h14_38 (ChainAt.cons partL475k14h14_39 (chainL475k14h14_40)))) (ChainAt.cons partL475k14h14_51 (ChainAt.cons partL475k14h14_52 (ChainAt.cons partL475k14h14_53 (ChainAt.cons partL475k14h14_54 (chainL475k14h14_55)))))

private theorem partL475k14h14_59 : entry false policyL475k14h14 14 14 68492 58649 4 4672916657 62500 125000 = true := by
  decide +kernel

private theorem partL475k14h14_60 : entry false policyL475k14h14 14 14 58649 52085 4 4674808477 62500 125000 = true := by
  decide +kernel

private theorem partL475k14h14_61 : entry false policyL475k14h14 14 14 52085 45801 4 4494725245 62500 125000 = true := by
  decide +kernel

private theorem partL475k14h14_62 : entry false policyL475k14h14 14 14 45801 39540 4 4294632735 62500 125000 = true := by
  decide +kernel

private theorem partL475k14h14_63 : entry false policyL475k14h14 14 14 39540 32536 4 4094519147 62500 125000 = true := by
  decide +kernel

private theorem partL475k14h14_64 : entry false policyL475k14h14 14 14 32536 19008 4 690493010758 62500 125000 = true := by
  decide +kernel

private theorem chainL475k14h14_65 : ChainAt false policyL475k14h14 14 14 19008 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 19008) < 62500)

private theorem chainL475k14h14_29 : ChainAt false policyL475k14h14 14 14 68492 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL475k14h14_30 (ChainAt.cons partL475k14h14_31 (ChainAt.cons partL475k14h14_32 (ChainAt.cons partL475k14h14_33 (ChainAt.cons partL475k14h14_34 (ChainAt.cons partL475k14h14_35 (chainL475k14h14_36))))))) (ChainAt.cons partL475k14h14_59 (ChainAt.cons partL475k14h14_60 (ChainAt.cons partL475k14h14_61 (ChainAt.cons partL475k14h14_62 (ChainAt.cons partL475k14h14_63 (ChainAt.cons partL475k14h14_64 (chainL475k14h14_65)))))))

private theorem chainL475k14h14_27 : ChainAt false policyL475k14h14 14 14 71686 0 125000 :=
  ChainAt.cons partL475k14h14_27 (ChainAt.cons partL475k14h14_28 (chainL475k14h14_29))

private theorem chainL475k14h14_13 : ChainAt false policyL475k14h14 14 14 172518 0 125000 :=
  ChainAt.cons partL475k14h14_13 (ChainAt.cons partL475k14h14_14 (ChainAt.cons partL475k14h14_15 (ChainAt.cons partL475k14h14_16 (ChainAt.cons partL475k14h14_17 (ChainAt.cons partL475k14h14_18 (ChainAt.cons partL475k14h14_19 (ChainAt.cons partL475k14h14_20 (ChainAt.cons partL475k14h14_21 (ChainAt.cons partL475k14h14_22 (ChainAt.cons partL475k14h14_23 (ChainAt.cons partL475k14h14_24 (ChainAt.cons partL475k14h14_25 (ChainAt.cons partL475k14h14_26 (chainL475k14h14_27))))))))))))))

private theorem partL475k14h14_66 : entry false policyL475k14h14 14 14 186741 168394 3 4851691759 125000 250000 = true := by
  decide +kernel

private theorem partL475k14h14_67 : entry false policyL475k14h14 14 14 168394 151972 3 4649585095 125000 250000 = true := by
  decide +kernel

private theorem partL475k14h14_68 : entry false policyL475k14h14 14 14 151972 134373 3 4451481767 125000 250000 = true := by
  decide +kernel

private theorem partL475k14h14_69 : entry false policyL475k14h14 14 14 134373 116250 3 4451360573 125000 250000 = true := by
  decide +kernel

private theorem partL475k14h14_70 : entry false policyL475k14h14 14 14 116250 101996 4 4651220121 125000 250000 = true := by
  decide +kernel

private theorem partL475k14h14_71 : entry false policyL475k14h14 14 14 101996 87694 4 4853093183 125000 250000 = true := by
  decide +kernel

private theorem partL475k14h14_72 : entry false policyL475k14h14 14 14 87694 72091 4 4872942225 125000 250000 = true := by
  decide +kernel

private theorem partL475k14h14_73 : entry false policyL475k14h14 14 14 72091 54662 4 4674724387 125000 250000 = true := by
  decide +kernel

private theorem chainL475k14h14_74 : ChainAt false policyL475k14h14 14 14 54662 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 54662) < 125000)

private theorem chainL475k14h14_67 : ChainAt false policyL475k14h14 14 14 168394 125000 250000 :=
  ChainAt.cons partL475k14h14_67 (ChainAt.cons partL475k14h14_68 (ChainAt.cons partL475k14h14_69 (ChainAt.cons partL475k14h14_70 (ChainAt.cons partL475k14h14_71 (ChainAt.cons partL475k14h14_72 (ChainAt.cons partL475k14h14_73 (chainL475k14h14_74)))))))

private theorem chainL475k14h14_11 : ChainAt false policyL475k14h14 14 14 186741 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL475k14h14_12 (chainL475k14h14_13)) (ChainAt.cons partL475k14h14_66 (chainL475k14h14_67))

private theorem partL475k14h14_75 : entry false policyL475k14h14 14 14 236825 206486 3 1933007 250000 500000 = true := by
  decide +kernel

private theorem partL475k14h14_76 : entry false policyL475k14h14 14 14 206486 187401 3 5451756957 250000 500000 = true := by
  decide +kernel

private theorem partL475k14h14_77 : entry false policyL475k14h14 14 14 187401 176926 3 5251627577 250000 500000 = true := by
  decide +kernel

private theorem partL475k14h14_78 : entry false policyL475k14h14 14 14 176926 155913 3 4851549475 250000 500000 = true := by
  decide +kernel

private theorem partL475k14h14_79 : entry false policyL475k14h14 14 14 155913 139136 3 1367909 250000 500000 = true := by
  decide +kernel

private theorem partL475k14h14_80 : entry false policyL475k14h14 14 14 139136 119811 4 1195057 250000 500000 = true := by
  decide +kernel

private theorem partL475k14h14_81 : entry false policyL475k14h14 14 14 119811 91966 4 913629 250000 500000 = true := by
  decide +kernel

private theorem chainL475k14h14_82 : ChainAt false policyL475k14h14 14 14 91966 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 91966) < 250000)

private theorem chainL475k14h14_4 : ChainAt false policyL475k14h14 14 14 236825 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL475k14h14_5 (ChainAt.cons partL475k14h14_6 (ChainAt.cons partL475k14h14_7 (ChainAt.cons partL475k14h14_8 (ChainAt.cons partL475k14h14_9 (ChainAt.cons partL475k14h14_10 (chainL475k14h14_11))))))) (ChainAt.cons partL475k14h14_75 (ChainAt.cons partL475k14h14_76 (ChainAt.cons partL475k14h14_77 (ChainAt.cons partL475k14h14_78 (ChainAt.cons partL475k14h14_79 (ChainAt.cons partL475k14h14_80 (ChainAt.cons partL475k14h14_81 (chainL475k14h14_82))))))))

private theorem partL475k14h14_83 : entry false policyL475k14h14 14 14 254000 217942 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL475k14h14_84 : entry false policyL475k14h14 14 14 217942 178434 3 1702907 500000 1000000 = true := by
  decide +kernel

private theorem chainL475k14h14_85 : ChainAt false policyL475k14h14 14 14 178434 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 178434) < 500000)

private theorem chainL475k14h14_0 : ChainAt false policyL475k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL475k14h14_1 (ChainAt.cons partL475k14h14_2 (ChainAt.cons partL475k14h14_3 (chainL475k14h14_4)))) (ChainAt.cons partL475k14h14_83 (ChainAt.cons partL475k14h14_84 (chainL475k14h14_85)))

private theorem coverL475k14h14 : Covers false policyL475k14h14 14 14 :=
  chainL475k14h14_0

theorem rangeL475k14h14 : Section 475 499 14 14 :=
  section_of (N:=475) (M:=499) (k:=14) (H:=14) (p:=11045) (u:=100350) (P:=30093) coverL475k14h14 tollL475k14h14 gainL475k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
