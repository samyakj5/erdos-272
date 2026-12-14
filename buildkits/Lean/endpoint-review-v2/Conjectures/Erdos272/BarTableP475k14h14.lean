module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 475 to 499, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP475k14h14 : Mid.Policy := ⟨475, 499, 36, 14, 11045, 96954, false⟩

private theorem gainP475k14h14 : WorstPoint.Gram.checkGain false 14 27066 475 25 = true := by
  decide +kernel

private theorem tollP475k14h14 : WorstPoint.crestToll policyP475k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP475k14h14_1 : entry false policyP475k14h14 14 14 254000 232920 2 1999 0 500000 = true := by
  decide +kernel

private theorem partP475k14h14_2 : entry false policyP475k14h14 14 14 232920 227466 2 1935473 0 500000 = true := by
  decide +kernel

private theorem partP475k14h14_3 : entry false policyP475k14h14 14 14 227466 224393 2 1912737 0 500000 = true := by
  decide +kernel

private theorem partP475k14h14_5 : entry false policyP475k14h14 14 14 224393 208507 3 1899807 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_6 : entry false policyP475k14h14 14 14 208507 191995 3 5249836753 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_7 : entry false policyP475k14h14 14 14 191995 183138 3 5049762739 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_8 : entry false policyP475k14h14 14 14 183138 173992 3 5049721835 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_9 : entry false policyP475k14h14 14 14 173992 166867 3 4849678343 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_10 : entry false policyP475k14h14 14 14 166867 161413 3 4649643625 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_11 : entry false policyP475k14h14 14 14 161413 156709 3 4649616699 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_12 : entry false policyP475k14h14 14 14 156709 153588 3 4649593109 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_13 : entry false policyP475k14h14 14 14 153588 151838 3 4649577263 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_14 : entry false policyP475k14h14 14 14 151838 150441 3 4649568305 0 250000 = true := by
  decide +kernel

private theorem partP475k14h14_16 : entry false policyP475k14h14 14 14 150441 136398 3 4449560919 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_17 : entry false policyP475k14h14 14 14 136398 125065 3 4249486533 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_18 : entry false policyP475k14h14 14 14 125065 115766 3 4249423831 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_19 : entry false policyP475k14h14 14 14 115766 101817 3 4251370229 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_20 : entry false policyP475k14h14 14 14 101817 89415 4 4451285803 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_21 : entry false policyP475k14h14 14 14 89415 79480 4 4451205545 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_22 : entry false policyP475k14h14 14 14 79480 72002 4 4471137159 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_23 : entry false policyP475k14h14 14 14 72002 66591 4 4471082799 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_24 : entry false policyP475k14h14 14 14 66591 63297 4 4471041681 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_25 : entry false policyP475k14h14 14 14 63297 60995 4 4673016029 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_26 : entry false policyP475k14h14 14 14 60995 59702 4 4672997561 0 125000 = true := by
  decide +kernel

private theorem partP475k14h14_28 : entry false policyP475k14h14 14 14 59702 50934 4 4272986633 0 62500 = true := by
  decide +kernel

private theorem partP475k14h14_29 : entry false policyP475k14h14 14 14 50934 44882 4 4292912037 0 62500 = true := by
  decide +kernel

private theorem partP475k14h14_30 : entry false policyP475k14h14 14 14 44882 41140 4 4292856709 0 62500 = true := by
  decide +kernel

private theorem partP475k14h14_31 : entry false policyP475k14h14 14 14 41140 38831 4 4092820413 0 62500 = true := by
  decide +kernel

private theorem partP475k14h14_32 : entry false policyP475k14h14 14 14 38831 37151 4 4092797317 0 62500 = true := by
  decide +kernel

private theorem partP475k14h14_34 : entry false policyP475k14h14 14 14 37151 33080 4 4092780077 0 31250 = true := by
  decide +kernel

private theorem partP475k14h14_35 : entry false policyP475k14h14 14 14 33080 30188 4 3892736411 0 31250 = true := by
  decide +kernel

private theorem partP475k14h14_36 : entry false policyP475k14h14 14 14 30188 28368 4 3892703881 0 31250 = true := by
  decide +kernel

private theorem partP475k14h14_38 : entry false policyP475k14h14 14 14 28368 22281 4 952449631162 0 15625 = true := by
  decide +kernel

private theorem partP475k14h14_39 : entry false policyP475k14h14 14 14 22281 10308 4 981097583170 0 15625 = true := by
  decide +kernel

private theorem partP475k14h14_40 : entry false policyP475k14h14 14 14 10308 0 2 411114 0 15625 = true := by
  decide +kernel

private theorem partP475k14h14_41 : entry false policyP475k14h14 14 14 28368 22405 4 890805501394 15625 31250 = true := by
  decide +kernel

private theorem partP475k14h14_42 : entry false policyP475k14h14 14 14 22405 10168 4 520458 15625 31250 = true := by
  decide +kernel

private theorem partP475k14h14_43 : entry false policyP475k14h14 14 14 10168 0 2 232884 15625 31250 = true := by
  decide +kernel

private theorem chainP475k14h14_37 : ChainAt false policyP475k14h14 14 14 28368 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partP475k14h14_38 (ChainAt.cons partP475k14h14_39 (ChainAt.endAt partP475k14h14_40))) (ChainAt.cons partP475k14h14_41 (ChainAt.cons partP475k14h14_42 (ChainAt.endAt partP475k14h14_43)))

private theorem partP475k14h14_44 : entry false policyP475k14h14 14 14 37151 32000 4 4294661985 31250 62500 = true := by
  decide +kernel

private theorem partP475k14h14_45 : entry false policyP475k14h14 14 14 32000 28123 4 4094587257 31250 62500 = true := by
  decide +kernel

private theorem partP475k14h14_46 : entry false policyP475k14h14 14 14 28123 21246 4 519026 31250 62500 = true := by
  decide +kernel

private theorem partP475k14h14_47 : entry false policyP475k14h14 14 14 21246 3204 4 373838 31250 62500 = true := by
  decide +kernel

private theorem chainP475k14h14_48 : ChainAt false policyP475k14h14 14 14 3204 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 3204) < 31250)

private theorem chainP475k14h14_33 : ChainAt false policyP475k14h14 14 14 37151 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP475k14h14_34 (ChainAt.cons partP475k14h14_35 (ChainAt.cons partP475k14h14_36 (chainP475k14h14_37)))) (ChainAt.cons partP475k14h14_44 (ChainAt.cons partP475k14h14_45 (ChainAt.cons partP475k14h14_46 (ChainAt.cons partP475k14h14_47 (chainP475k14h14_48)))))

private theorem partP475k14h14_49 : entry false policyP475k14h14 14 14 59702 49813 4 4672820865 62500 125000 = true := by
  decide +kernel

private theorem partP475k14h14_50 : entry false policyP475k14h14 14 14 49813 40434 4 4494693631 62500 125000 = true := by
  decide +kernel

private theorem partP475k14h14_51 : entry false policyP475k14h14 14 14 40434 30785 4 4294537495 62500 125000 = true := by
  decide +kernel

private theorem partP475k14h14_52 : entry false policyP475k14h14 14 14 30785 16597 4 698250918722 62500 125000 = true := by
  decide +kernel

private theorem chainP475k14h14_53 : ChainAt false policyP475k14h14 14 14 16597 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 16597) < 62500)

private theorem chainP475k14h14_27 : ChainAt false policyP475k14h14 14 14 59702 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP475k14h14_28 (ChainAt.cons partP475k14h14_29 (ChainAt.cons partP475k14h14_30 (ChainAt.cons partP475k14h14_31 (ChainAt.cons partP475k14h14_32 (chainP475k14h14_33)))))) (ChainAt.cons partP475k14h14_49 (ChainAt.cons partP475k14h14_50 (ChainAt.cons partP475k14h14_51 (ChainAt.cons partP475k14h14_52 (chainP475k14h14_53)))))

private theorem partP475k14h14_54 : entry false policyP475k14h14 14 14 150441 136104 3 1467255 125000 250000 = true := by
  decide +kernel

private theorem partP475k14h14_55 : entry false policyP475k14h14 14 14 136104 113171 3 4651373279 125000 250000 = true := by
  decide +kernel

private theorem partP475k14h14_56 : entry false policyP475k14h14 14 14 113171 94978 4 4651194123 125000 250000 = true := by
  decide +kernel

private theorem partP475k14h14_57 : entry false policyP475k14h14 14 14 94978 76594 4 5053023041 125000 250000 = true := by
  decide +kernel

private theorem partP475k14h14_58 : entry false policyP475k14h14 14 14 76594 56577 4 4874796537 125000 250000 = true := by
  decide +kernel

private theorem chainP475k14h14_59 : ChainAt false policyP475k14h14 14 14 56577 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 56577) < 125000)

private theorem chainP475k14h14_15 : ChainAt false policyP475k14h14 14 14 150441 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP475k14h14_16 (ChainAt.cons partP475k14h14_17 (ChainAt.cons partP475k14h14_18 (ChainAt.cons partP475k14h14_19 (ChainAt.cons partP475k14h14_20 (ChainAt.cons partP475k14h14_21 (ChainAt.cons partP475k14h14_22 (ChainAt.cons partP475k14h14_23 (ChainAt.cons partP475k14h14_24 (ChainAt.cons partP475k14h14_25 (ChainAt.cons partP475k14h14_26 (chainP475k14h14_27)))))))))))) (ChainAt.cons partP475k14h14_54 (ChainAt.cons partP475k14h14_55 (ChainAt.cons partP475k14h14_56 (ChainAt.cons partP475k14h14_57 (ChainAt.cons partP475k14h14_58 (chainP475k14h14_59))))))

private theorem chainP475k14h14_13 : ChainAt false policyP475k14h14 14 14 153588 0 250000 :=
  ChainAt.cons partP475k14h14_13 (ChainAt.cons partP475k14h14_14 (chainP475k14h14_15))

private theorem partP475k14h14_60 : entry false policyP475k14h14 14 14 224393 196996 3 1861575 250000 500000 = true := by
  decide +kernel

private theorem partP475k14h14_61 : entry false policyP475k14h14 14 14 196996 176938 3 5451694485 250000 500000 = true := by
  decide +kernel

private theorem partP475k14h14_62 : entry false policyP475k14h14 14 14 176938 158852 3 1544717 250000 500000 = true := by
  decide +kernel

private theorem partP475k14h14_63 : entry false policyP475k14h14 14 14 158852 136877 3 1394739 250000 500000 = true := by
  decide +kernel

private theorem partP475k14h14_64 : entry false policyP475k14h14 14 14 136877 114316 3 1168351 250000 500000 = true := by
  decide +kernel

private theorem partP475k14h14_65 : entry false policyP475k14h14 14 14 114316 79692 4 786171 250000 500000 = true := by
  decide +kernel

private theorem chainP475k14h14_66 : ChainAt false policyP475k14h14 14 14 79692 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 79692) < 250000)

private theorem chainP475k14h14_4 : ChainAt false policyP475k14h14 14 14 224393 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP475k14h14_5 (ChainAt.cons partP475k14h14_6 (ChainAt.cons partP475k14h14_7 (ChainAt.cons partP475k14h14_8 (ChainAt.cons partP475k14h14_9 (ChainAt.cons partP475k14h14_10 (ChainAt.cons partP475k14h14_11 (ChainAt.cons partP475k14h14_12 (chainP475k14h14_13))))))))) (ChainAt.cons partP475k14h14_60 (ChainAt.cons partP475k14h14_61 (ChainAt.cons partP475k14h14_62 (ChainAt.cons partP475k14h14_63 (ChainAt.cons partP475k14h14_64 (ChainAt.cons partP475k14h14_65 (chainP475k14h14_66)))))))

private theorem partP475k14h14_67 : entry false policyP475k14h14 14 14 254000 212098 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP475k14h14_68 : entry false policyP475k14h14 14 14 212098 166522 3 1632351 500000 1000000 = true := by
  decide +kernel

private theorem chainP475k14h14_69 : ChainAt false policyP475k14h14 14 14 166522 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166522) < 500000)

private theorem chainP475k14h14_0 : ChainAt false policyP475k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP475k14h14_1 (ChainAt.cons partP475k14h14_2 (ChainAt.cons partP475k14h14_3 (chainP475k14h14_4)))) (ChainAt.cons partP475k14h14_67 (ChainAt.cons partP475k14h14_68 (chainP475k14h14_69)))

private theorem coverP475k14h14 : Covers false policyP475k14h14 14 14 :=
  chainP475k14h14_0

theorem rangeP475k14h14 : Section false 475 499 14 14 :=
  section_of (N:=475) (M:=499) (k:=14) (H:=14) (p:=11045) (u:=96954) (P:=27066) coverP475k14h14 tollP475k14h14 gainP475k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
