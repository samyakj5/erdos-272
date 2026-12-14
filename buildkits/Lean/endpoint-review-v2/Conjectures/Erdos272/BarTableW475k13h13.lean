module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 475 to 499, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW475k13h13 : Mid.Policy := ⟨475, 499, 36, 13, 10692, 95842, false⟩

private theorem gainW475k13h13 : WorstPoint.Gram.checkGain false 13 24845 475 25 = true := by
  decide +kernel

private theorem tollW475k13h13 : WorstPoint.crestToll policyW475k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW475k13h13_1 : entry false policyW475k13h13 13 13 254000 234197 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW475k13h13_2 : entry false policyW475k13h13 13 13 234197 228711 2 1940759 0 500000 = true := by
  decide +kernel

private theorem partW475k13h13_3 : entry false policyW475k13h13 13 13 228711 226811 2 1917951 0 500000 = true := by
  decide +kernel

private theorem partW475k13h13_4 : entry false policyW475k13h13 13 13 226811 225334 2 1909989 0 500000 = true := by
  decide +kernel

private theorem partW475k13h13_6 : entry false policyW475k13h13 13 13 225334 213274 2 1903777 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_7 : entry false policyW475k13h13 13 13 213274 205222 2 5049857313 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_8 : entry false policyW475k13h13 13 13 205222 198324 2 5049822107 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_9 : entry false policyW475k13h13 13 13 198324 192218 2 5049791393 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_10 : entry false policyW475k13h13 13 13 192218 187404 2 5049763757 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_11 : entry false policyW475k13h13 13 13 187404 185558 2 5049741657 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_12 : entry false policyW475k13h13 13 13 185558 184203 2 5049733107 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_13 : entry false policyW475k13h13 13 13 184203 179184 2 4849726605 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_14 : entry false policyW475k13h13 13 13 179184 176726 2 4849703055 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_15 : entry false policyW475k13h13 13 13 176726 174972 2 4849691401 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_16 : entry false policyW475k13h13 13 13 174972 172938 2 4649682837 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_17 : entry false policyW475k13h13 13 13 172938 171711 2 4649673083 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_18 : entry false policyW475k13h13 13 13 171711 170375 2 4649667171 0 250000 = true := by
  decide +kernel

private theorem partW475k13h13_20 : entry false policyW475k13h13 13 13 170375 159059 3 4449660511 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_21 : entry false policyW475k13h13 13 13 159059 149035 3 4249604539 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_22 : entry false policyW475k13h13 13 13 149035 141267 3 4249553453 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_23 : entry false policyW475k13h13 13 13 141267 134041 3 4249512671 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_24 : entry false policyW475k13h13 13 13 134041 127372 3 4249473715 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_25 : entry false policyW475k13h13 13 13 127372 122002 3 4249436819 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_26 : entry false policyW475k13h13 13 13 122002 111553 3 4249406401 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_27 : entry false policyW475k13h13 13 13 111553 99632 3 4251345235 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_28 : entry false policyW475k13h13 13 13 99632 90777 3 4251271833 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_29 : entry false policyW475k13h13 13 13 90777 83955 3 4251214421 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_30 : entry false policyW475k13h13 13 13 83955 79513 3 4251168251 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_31 : entry false policyW475k13h13 13 13 79513 76659 3 4051136973 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_32 : entry false policyW475k13h13 13 13 76659 74839 3 4071116567 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_33 : entry false policyW475k13h13 13 13 74839 73602 4 4071103341 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_34 : entry false policyW475k13h13 13 13 73602 72020 4 4271094459 0 125000 = true := by
  decide +kernel

private theorem partW475k13h13_36 : entry false policyW475k13h13 13 13 72020 62503 4 4071082533 0 62500 = true := by
  decide +kernel

private theorem partW475k13h13_37 : entry false policyW475k13h13 13 13 62503 55138 4 4071009095 0 62500 = true := by
  decide +kernel

private theorem partW475k13h13_38 : entry false policyW475k13h13 13 13 55138 49273 4 4070948331 0 62500 = true := by
  decide +kernel

private theorem partW475k13h13_39 : entry false policyW475k13h13 13 13 49273 44815 4 4072896975 0 62500 = true := by
  decide +kernel

private theorem partW475k13h13_40 : entry false policyW475k13h13 13 13 44815 41410 4 4072855857 0 62500 = true := by
  decide +kernel

private theorem partW475k13h13_41 : entry false policyW475k13h13 13 13 41410 38883 4 4092823071 0 62500 = true := by
  decide +kernel

private theorem partW475k13h13_42 : entry false policyW475k13h13 13 13 38883 37171 4 4092797845 0 62500 = true := by
  decide +kernel

private theorem partW475k13h13_43 : entry false policyW475k13h13 13 13 37171 35931 4 4092780285 0 62500 = true := by
  decide +kernel

private theorem partW475k13h13_45 : entry false policyW475k13h13 13 13 35931 31099 4 3892767113 0 31250 = true := by
  decide +kernel

private theorem partW475k13h13_46 : entry false policyW475k13h13 13 13 31099 27738 4 3892714291 0 31250 = true := by
  decide +kernel

private theorem partW475k13h13_47 : entry false policyW475k13h13 13 13 27738 25567 4 3892675083 0 31250 = true := by
  decide +kernel

private theorem partW475k13h13_48 : entry false policyW475k13h13 13 13 25567 24136 4 3692648281 0 31250 = true := by
  decide +kernel

private theorem partW475k13h13_50 : entry false policyW475k13h13 13 13 24136 21458 4 3692630125 0 15625 = true := by
  decide +kernel

private theorem partW475k13h13_51 : entry false policyW475k13h13 13 13 21458 19834 4 3692594635 0 15625 = true := by
  decide +kernel

private theorem partW475k13h13_52 : entry false policyW475k13h13 13 13 19834 17567 4 999513567846 0 15625 = true := by
  decide +kernel

private theorem partW475k13h13_53 : entry false policyW475k13h13 13 13 17567 12676 3 1062903598066 0 15625 = true := by
  decide +kernel

private theorem partW475k13h13_54 : entry false policyW475k13h13 13 13 12676 0 3 455352 0 15625 = true := by
  decide +kernel

private theorem partW475k13h13_55 : entry false policyW475k13h13 13 13 24136 20955 4 3692551953 15625 31250 = true := by
  decide +kernel

private theorem partW475k13h13_56 : entry false policyW475k13h13 13 13 20955 18077 4 932005427882 15625 31250 = true := by
  decide +kernel

private theorem partW475k13h13_57 : entry false policyW475k13h13 13 13 18077 10084 3 442710 15625 31250 = true := by
  decide +kernel

private theorem partW475k13h13_58 : entry false policyW475k13h13 13 13 10084 0 2 229436 15625 31250 = true := by
  decide +kernel

private theorem chainW475k13h13_49 : ChainAt false policyW475k13h13 13 13 24136 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partW475k13h13_50 (ChainAt.cons partW475k13h13_51 (ChainAt.cons partW475k13h13_52 (ChainAt.cons partW475k13h13_53 (ChainAt.endAt partW475k13h13_54))))) (ChainAt.cons partW475k13h13_55 (ChainAt.cons partW475k13h13_56 (ChainAt.cons partW475k13h13_57 (ChainAt.endAt partW475k13h13_58))))

private theorem partW475k13h13_59 : entry false policyW475k13h13 13 13 35931 29816 4 4092645007 31250 62500 = true := by
  decide +kernel

private theorem partW475k13h13_60 : entry false policyW475k13h13 13 13 29816 25292 4 4094552181 31250 62500 = true := by
  decide +kernel

private theorem partW475k13h13_61 : entry false policyW475k13h13 13 13 25292 20553 4 3892469613 31250 62500 = true := by
  decide +kernel

private theorem partW475k13h13_62 : entry false policyW475k13h13 13 13 20553 10826 3 355172 31250 62500 = true := by
  decide +kernel

private theorem chainW475k13h13_63 : ChainAt false policyW475k13h13 13 13 10826 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 10826) < 31250)

private theorem chainW475k13h13_44 : ChainAt false policyW475k13h13 13 13 35931 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partW475k13h13_45 (ChainAt.cons partW475k13h13_46 (ChainAt.cons partW475k13h13_47 (ChainAt.cons partW475k13h13_48 (chainW475k13h13_49))))) (ChainAt.cons partW475k13h13_59 (ChainAt.cons partW475k13h13_60 (ChainAt.cons partW475k13h13_61 (ChainAt.cons partW475k13h13_62 (chainW475k13h13_63)))))

private theorem chainW475k13h13_41 : ChainAt false policyW475k13h13 13 13 41410 0 62500 :=
  ChainAt.cons partW475k13h13_41 (ChainAt.cons partW475k13h13_42 (ChainAt.cons partW475k13h13_43 (chainW475k13h13_44)))

private theorem partW475k13h13_64 : entry false policyW475k13h13 13 13 72020 60470 4 4472951753 62500 125000 = true := by
  decide +kernel

private theorem partW475k13h13_65 : entry false policyW475k13h13 13 13 60470 51508 4 4672829761 62500 125000 = true := by
  decide +kernel

private theorem partW475k13h13_66 : entry false policyW475k13h13 13 13 51508 41822 4 4474717359 62500 125000 = true := by
  decide +kernel

private theorem partW475k13h13_67 : entry false policyW475k13h13 13 13 41822 31177 4 4494564353 62500 125000 = true := by
  decide +kernel

private theorem partW475k13h13_68 : entry false policyW475k13h13 13 13 31177 17288 4 4094254333 62500 125000 = true := by
  decide +kernel

private theorem chainW475k13h13_69 : ChainAt false policyW475k13h13 13 13 17288 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 17288) < 62500)

private theorem chainW475k13h13_35 : ChainAt false policyW475k13h13 13 13 72020 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW475k13h13_36 (ChainAt.cons partW475k13h13_37 (ChainAt.cons partW475k13h13_38 (ChainAt.cons partW475k13h13_39 (ChainAt.cons partW475k13h13_40 (chainW475k13h13_41)))))) (ChainAt.cons partW475k13h13_64 (ChainAt.cons partW475k13h13_65 (ChainAt.cons partW475k13h13_66 (ChainAt.cons partW475k13h13_67 (ChainAt.cons partW475k13h13_68 (chainW475k13h13_69))))))

private theorem chainW475k13h13_27 : ChainAt false policyW475k13h13 13 13 111553 0 125000 :=
  ChainAt.cons partW475k13h13_27 (ChainAt.cons partW475k13h13_28 (ChainAt.cons partW475k13h13_29 (ChainAt.cons partW475k13h13_30 (ChainAt.cons partW475k13h13_31 (ChainAt.cons partW475k13h13_32 (ChainAt.cons partW475k13h13_33 (ChainAt.cons partW475k13h13_34 (chainW475k13h13_35))))))))

private theorem partW475k13h13_70 : entry false policyW475k13h13 13 13 170375 153534 3 4449596799 125000 250000 = true := by
  decide +kernel

private theorem partW475k13h13_71 : entry false policyW475k13h13 13 13 153534 135881 3 4449491945 125000 250000 = true := by
  decide +kernel

private theorem partW475k13h13_72 : entry false policyW475k13h13 13 13 135881 115124 3 4451371475 125000 250000 = true := by
  decide +kernel

private theorem partW475k13h13_73 : entry false policyW475k13h13 13 13 115124 98325 3 4451210495 125000 250000 = true := by
  decide +kernel

private theorem partW475k13h13_74 : entry false policyW475k13h13 13 13 98325 84075 3 4451056759 125000 250000 = true := by
  decide +kernel

private theorem partW475k13h13_75 : entry false policyW475k13h13 13 13 84075 68675 4 4652898167 125000 250000 = true := by
  decide +kernel

private theorem partW475k13h13_76 : entry false policyW475k13h13 13 13 68675 48636 4 4674661297 125000 250000 = true := by
  decide +kernel

private theorem chainW475k13h13_77 : ChainAt false policyW475k13h13 13 13 48636 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 48636) < 125000)

private theorem chainW475k13h13_19 : ChainAt false policyW475k13h13 13 13 170375 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW475k13h13_20 (ChainAt.cons partW475k13h13_21 (ChainAt.cons partW475k13h13_22 (ChainAt.cons partW475k13h13_23 (ChainAt.cons partW475k13h13_24 (ChainAt.cons partW475k13h13_25 (ChainAt.cons partW475k13h13_26 (chainW475k13h13_27)))))))) (ChainAt.cons partW475k13h13_70 (ChainAt.cons partW475k13h13_71 (ChainAt.cons partW475k13h13_72 (ChainAt.cons partW475k13h13_73 (ChainAt.cons partW475k13h13_74 (ChainAt.cons partW475k13h13_75 (ChainAt.cons partW475k13h13_76 (chainW475k13h13_77))))))))

private theorem chainW475k13h13_13 : ChainAt false policyW475k13h13 13 13 184203 0 250000 :=
  ChainAt.cons partW475k13h13_13 (ChainAt.cons partW475k13h13_14 (ChainAt.cons partW475k13h13_15 (ChainAt.cons partW475k13h13_16 (ChainAt.cons partW475k13h13_17 (ChainAt.cons partW475k13h13_18 (chainW475k13h13_19))))))

private theorem partW475k13h13_78 : entry false policyW475k13h13 13 13 225334 204338 3 1867113 250000 500000 = true := by
  decide +kernel

private theorem partW475k13h13_79 : entry false policyW475k13h13 13 13 204338 194398 3 1737645 250000 500000 = true := by
  decide +kernel

private theorem partW475k13h13_80 : entry false policyW475k13h13 13 13 194398 184521 3 5049676399 250000 500000 = true := by
  decide +kernel

private theorem partW475k13h13_81 : entry false policyW475k13h13 13 13 184521 171193 3 5049606561 250000 500000 = true := by
  decide +kernel

private theorem partW475k13h13_82 : entry false policyW475k13h13 13 13 171193 148946 3 4851504381 250000 500000 = true := by
  decide +kernel

private theorem partW475k13h13_83 : entry false policyW475k13h13 13 13 148946 130613 3 1300701 250000 500000 = true := by
  decide +kernel

private theorem partW475k13h13_84 : entry false policyW475k13h13 13 13 130613 109519 3 1087933 250000 500000 = true := by
  decide +kernel

private theorem partW475k13h13_85 : entry false policyW475k13h13 13 13 109519 73034 4 553003 250000 500000 = true := by
  decide +kernel

private theorem chainW475k13h13_86 : ChainAt false policyW475k13h13 13 13 73034 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 73034) < 250000)

private theorem chainW475k13h13_85 : ChainAt false policyW475k13h13 13 13 109519 250000 500000 :=
  ChainAt.cons partW475k13h13_85 (chainW475k13h13_86)

private theorem chainW475k13h13_5 : ChainAt false policyW475k13h13 13 13 225334 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW475k13h13_6 (ChainAt.cons partW475k13h13_7 (ChainAt.cons partW475k13h13_8 (ChainAt.cons partW475k13h13_9 (ChainAt.cons partW475k13h13_10 (ChainAt.cons partW475k13h13_11 (ChainAt.cons partW475k13h13_12 (chainW475k13h13_13)))))))) (ChainAt.cons partW475k13h13_78 (ChainAt.cons partW475k13h13_79 (ChainAt.cons partW475k13h13_80 (ChainAt.cons partW475k13h13_81 (ChainAt.cons partW475k13h13_82 (ChainAt.cons partW475k13h13_83 (ChainAt.cons partW475k13h13_84 (chainW475k13h13_85))))))))

private theorem partW475k13h13_87 : entry false policyW475k13h13 13 13 254000 215841 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW475k13h13_88 : entry false policyW475k13h13 13 13 215841 175713 3 1678393 500000 1000000 = true := by
  decide +kernel

private theorem chainW475k13h13_89 : ChainAt false policyW475k13h13 13 13 175713 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 175713) < 500000)

private theorem chainW475k13h13_0 : ChainAt false policyW475k13h13 13 13 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW475k13h13_1 (ChainAt.cons partW475k13h13_2 (ChainAt.cons partW475k13h13_3 (ChainAt.cons partW475k13h13_4 (chainW475k13h13_5))))) (ChainAt.cons partW475k13h13_87 (ChainAt.cons partW475k13h13_88 (chainW475k13h13_89)))

private theorem coverW475k13h13 : Covers false policyW475k13h13 13 13 :=
  chainW475k13h13_0

theorem rangeW475k13h13 : Section false 475 499 13 13 :=
  section_of (N:=475) (M:=499) (k:=13) (H:=13) (p:=10692) (u:=95842) (P:=24845) coverW475k13h13 tollW475k13h13 gainW475k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
