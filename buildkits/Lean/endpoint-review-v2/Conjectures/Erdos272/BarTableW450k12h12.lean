module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 474, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k12h12 : Mid.Policy := ⟨450, 474, 36, 12, 10369, 95074, false⟩

private theorem gainW450k12h12 : WorstPoint.Gram.checkGain false 12 22405 450 25 = true := by
  decide +kernel

private theorem tollW450k12h12 : WorstPoint.crestToll policyW450k12h12 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k12h12_1 : entry false policyW450k12h12 12 12 254000 237570 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW450k12h12_2 : entry false policyW450k12h12 12 12 237570 233335 2 1954649 0 500000 = true := by
  decide +kernel

private theorem partW450k12h12_3 : entry false policyW450k12h12 12 12 233335 231552 2 1937193 0 500000 = true := by
  decide +kernel

private theorem partW450k12h12_5 : entry false policyW450k12h12 12 12 231552 218229 2 1929797 0 250000 = true := by
  decide +kernel

private theorem partW450k12h12_6 : entry false policyW450k12h12 12 12 218229 211432 2 1873601 0 250000 = true := by
  decide +kernel

private theorem partW450k12h12_7 : entry false policyW450k12h12 12 12 211432 209252 2 1844271 0 250000 = true := by
  decide +kernel

private theorem partW450k12h12_8 : entry false policyW450k12h12 12 12 209252 207822 2 1834765 0 250000 = true := by
  decide +kernel

private theorem partW450k12h12_10 : entry false policyW450k12h12 12 12 207822 192041 2 4849833349 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_11 : entry false policyW450k12h12 12 12 192041 176136 2 4849762749 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_12 : entry false policyW450k12h12 12 12 176136 164008 2 4649688393 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_13 : entry false policyW450k12h12 12 12 164008 153628 2 4449629367 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_14 : entry false policyW450k12h12 12 12 153628 144808 2 4249577067 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_15 : entry false policyW450k12h12 12 12 144808 139950 2 4249531395 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_16 : entry false policyW450k12h12 12 12 139950 135274 2 4049505445 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_17 : entry false policyW450k12h12 12 12 135274 132930 2 4049480235 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_18 : entry false policyW450k12h12 12 12 132930 131246 2 4049467433 0 125000 = true := by
  decide +kernel

private theorem partW450k12h12_20 : entry false policyW450k12h12 12 12 131246 120359 3 3849457965 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_21 : entry false policyW450k12h12 12 12 120359 106440 3 3849396561 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_22 : entry false policyW450k12h12 12 12 106440 91441 3 3849313855 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_23 : entry false policyW450k12h12 12 12 91441 78751 3 4051218621 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_24 : entry false policyW450k12h12 12 12 78751 69102 3 4051131557 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_25 : entry false policyW450k12h12 12 12 69102 61726 3 3871060363 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_26 : entry false policyW450k12h12 12 12 61726 57072 3 3871002661 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_27 : entry false policyW450k12h12 12 12 57072 53718 3 3670964261 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_28 : entry false policyW450k12h12 12 12 53718 50444 4 3870935957 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_29 : entry false policyW450k12h12 12 12 50444 47785 4 3870907261 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_30 : entry false policyW450k12h12 12 12 47785 45384 4 3870883263 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_31 : entry false policyW450k12h12 12 12 45384 43242 4 3870861013 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_32 : entry false policyW450k12h12 12 12 43242 41453 4 3870840661 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_33 : entry false policyW450k12h12 12 12 41453 39722 4 3870823273 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_34 : entry false policyW450k12h12 12 12 39722 38318 4 3870806087 0 62500 = true := by
  decide +kernel

private theorem partW450k12h12_36 : entry false policyW450k12h12 12 12 38318 33113 4 3870791871 0 31250 = true := by
  decide +kernel

private theorem partW450k12h12_37 : entry false policyW450k12h12 12 12 33113 28265 4 3890736771 0 31250 = true := by
  decide +kernel

private theorem partW450k12h12_38 : entry false policyW450k12h12 12 12 28265 24138 4 3890681379 0 31250 = true := by
  decide +kernel

private theorem partW450k12h12_39 : entry false policyW450k12h12 12 12 24138 21104 4 3892630351 0 31250 = true := by
  decide +kernel

private theorem partW450k12h12_40 : entry false policyW450k12h12 12 12 21104 18573 4 3690589781 0 31250 = true := by
  decide +kernel

private theorem partW450k12h12_41 : entry false policyW450k12h12 12 12 18573 16678 4 3692553825 0 31250 = true := by
  decide +kernel

private theorem partW450k12h12_42 : entry false policyW450k12h12 12 12 16678 15437 4 3692525267 0 31250 = true := by
  decide +kernel

private theorem partW450k12h12_44 : entry false policyW450k12h12 12 12 15437 12578 4 3490505475 0 15625 = true := by
  decide +kernel

private theorem partW450k12h12_45 : entry false policyW450k12h12 12 12 12578 8780 3 453608 0 15625 = true := by
  decide +kernel

private theorem partW450k12h12_46 : entry false policyW450k12h12 12 12 8780 0 3 379808 0 15625 = true := by
  decide +kernel

private theorem partW450k12h12_47 : entry false policyW450k12h12 12 12 15437 10868 3 386920 15625 31250 = true := by
  decide +kernel

private theorem partW450k12h12_48 : entry false policyW450k12h12 12 12 10868 0 2 259554 15625 31250 = true := by
  decide +kernel

private theorem chainW450k12h12_43 : ChainAt false policyW450k12h12 12 12 15437 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partW450k12h12_44 (ChainAt.cons partW450k12h12_45 (ChainAt.endAt partW450k12h12_46))) (ChainAt.cons partW450k12h12_47 (ChainAt.endAt partW450k12h12_48))

private theorem chainW450k12h12_41 : ChainAt false policyW450k12h12 12 12 18573 0 31250 :=
  ChainAt.cons partW450k12h12_41 (ChainAt.cons partW450k12h12_42 (chainW450k12h12_43))

private theorem partW450k12h12_49 : entry false policyW450k12h12 12 12 38318 31238 4 4272677575 31250 62500 = true := by
  decide +kernel

private theorem partW450k12h12_50 : entry false policyW450k12h12 12 12 31238 25016 4 4294575497 31250 62500 = true := by
  decide +kernel

private theorem partW450k12h12_51 : entry false policyW450k12h12 12 12 25016 17417 4 4092464229 31250 62500 = true := by
  decide +kernel

private theorem partW450k12h12_52 : entry false policyW450k12h12 12 12 17417 6807 3 942947190942 31250 62500 = true := by
  decide +kernel

private theorem chainW450k12h12_53 : ChainAt false policyW450k12h12 12 12 6807 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 6807) < 31250)

private theorem chainW450k12h12_35 : ChainAt false policyW450k12h12 12 12 38318 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partW450k12h12_36 (ChainAt.cons partW450k12h12_37 (ChainAt.cons partW450k12h12_38 (ChainAt.cons partW450k12h12_39 (ChainAt.cons partW450k12h12_40 (chainW450k12h12_41)))))) (ChainAt.cons partW450k12h12_49 (ChainAt.cons partW450k12h12_50 (ChainAt.cons partW450k12h12_51 (ChainAt.cons partW450k12h12_52 (chainW450k12h12_53)))))

private theorem chainW450k12h12_27 : ChainAt false policyW450k12h12 12 12 57072 0 62500 :=
  ChainAt.cons partW450k12h12_27 (ChainAt.cons partW450k12h12_28 (ChainAt.cons partW450k12h12_29 (ChainAt.cons partW450k12h12_30 (ChainAt.cons partW450k12h12_31 (ChainAt.cons partW450k12h12_32 (ChainAt.cons partW450k12h12_33 (ChainAt.cons partW450k12h12_34 (chainW450k12h12_35))))))))

private theorem partW450k12h12_54 : entry false policyW450k12h12 12 12 131246 111283 3 4049405097 62500 125000 = true := by
  decide +kernel

private theorem partW450k12h12_55 : entry false policyW450k12h12 12 12 111283 92848 3 4251272739 62500 125000 = true := by
  decide +kernel

private theorem partW450k12h12_56 : entry false policyW450k12h12 12 12 92848 77274 3 4251134849 62500 125000 = true := by
  decide +kernel

private theorem partW450k12h12_57 : entry false policyW450k12h12 12 12 77274 66132 3 4251001437 62500 125000 = true := by
  decide +kernel

private theorem partW450k12h12_58 : entry false policyW450k12h12 12 12 66132 58570 3 4270891727 62500 125000 = true := by
  decide +kernel

private theorem partW450k12h12_59 : entry false policyW450k12h12 12 12 58570 52537 4 4270807135 62500 125000 = true := by
  decide +kernel

private theorem partW450k12h12_60 : entry false policyW450k12h12 12 12 52537 44492 4 4472731313 62500 125000 = true := by
  decide +kernel

private theorem partW450k12h12_61 : entry false policyW450k12h12 12 12 44492 33890 4 4472611441 62500 125000 = true := by
  decide +kernel

private theorem partW450k12h12_62 : entry false policyW450k12h12 12 12 33890 18760 4 4294374847 62500 125000 = true := by
  decide +kernel

private theorem chainW450k12h12_63 : ChainAt false policyW450k12h12 12 12 18760 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 18760) < 62500)

private theorem chainW450k12h12_61 : ChainAt false policyW450k12h12 12 12 44492 62500 125000 :=
  ChainAt.cons partW450k12h12_61 (ChainAt.cons partW450k12h12_62 (chainW450k12h12_63))

private theorem chainW450k12h12_19 : ChainAt false policyW450k12h12 12 12 131246 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW450k12h12_20 (ChainAt.cons partW450k12h12_21 (ChainAt.cons partW450k12h12_22 (ChainAt.cons partW450k12h12_23 (ChainAt.cons partW450k12h12_24 (ChainAt.cons partW450k12h12_25 (ChainAt.cons partW450k12h12_26 (chainW450k12h12_27)))))))) (ChainAt.cons partW450k12h12_54 (ChainAt.cons partW450k12h12_55 (ChainAt.cons partW450k12h12_56 (ChainAt.cons partW450k12h12_57 (ChainAt.cons partW450k12h12_58 (ChainAt.cons partW450k12h12_59 (ChainAt.cons partW450k12h12_60 (chainW450k12h12_61))))))))

private theorem chainW450k12h12_13 : ChainAt false policyW450k12h12 12 12 164008 0 125000 :=
  ChainAt.cons partW450k12h12_13 (ChainAt.cons partW450k12h12_14 (ChainAt.cons partW450k12h12_15 (ChainAt.cons partW450k12h12_16 (ChainAt.cons partW450k12h12_17 (ChainAt.cons partW450k12h12_18 (chainW450k12h12_19))))))

private theorem partW450k12h12_64 : entry false policyW450k12h12 12 12 207822 192183 2 4849805053 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_65 : entry false policyW450k12h12 12 12 192183 177272 2 4849721845 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_66 : entry false policyW450k12h12 12 12 177272 163686 2 4649637639 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_67 : entry false policyW450k12h12 12 12 163686 151958 2 4449556167 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_68 : entry false policyW450k12h12 12 12 151958 139681 2 4249481473 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_69 : entry false policyW450k12h12 12 12 139681 124484 3 4249398283 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_70 : entry false policyW450k12h12 12 12 124484 110246 3 4451286215 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_71 : entry false policyW450k12h12 12 12 110246 96192 3 4451168537 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_72 : entry false policyW450k12h12 12 12 96192 81846 3 4451035063 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_73 : entry false policyW450k12h12 12 12 81846 67693 3 4450869399 125000 250000 = true := by
  decide +kernel

private theorem partW450k12h12_74 : entry false policyW450k12h12 12 12 67693 49050 4 4674641235 125000 250000 = true := by
  decide +kernel

private theorem chainW450k12h12_75 : ChainAt false policyW450k12h12 12 12 49050 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 49050) < 125000)

private theorem chainW450k12h12_67 : ChainAt false policyW450k12h12 12 12 163686 125000 250000 :=
  ChainAt.cons partW450k12h12_67 (ChainAt.cons partW450k12h12_68 (ChainAt.cons partW450k12h12_69 (ChainAt.cons partW450k12h12_70 (ChainAt.cons partW450k12h12_71 (ChainAt.cons partW450k12h12_72 (ChainAt.cons partW450k12h12_73 (ChainAt.cons partW450k12h12_74 (chainW450k12h12_75))))))))

private theorem chainW450k12h12_9 : ChainAt false policyW450k12h12 12 12 207822 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW450k12h12_10 (ChainAt.cons partW450k12h12_11 (ChainAt.cons partW450k12h12_12 (chainW450k12h12_13)))) (ChainAt.cons partW450k12h12_64 (ChainAt.cons partW450k12h12_65 (ChainAt.cons partW450k12h12_66 (chainW450k12h12_67))))

private theorem partW450k12h12_76 : entry false policyW450k12h12 12 12 231552 209208 2 1903155 250000 500000 = true := by
  decide +kernel

private theorem partW450k12h12_77 : entry false policyW450k12h12 12 12 209208 204237 2 1768857 250000 500000 = true := by
  decide +kernel

private theorem partW450k12h12_78 : entry false policyW450k12h12 12 12 204237 202457 2 1736989 250000 500000 = true := by
  decide +kernel

private theorem partW450k12h12_80 : entry false policyW450k12h12 12 12 202457 185949 2 4849730223 250000 375000 = true := by
  decide +kernel

private theorem partW450k12h12_81 : entry false policyW450k12h12 12 12 185949 170473 2 4849616731 250000 375000 = true := by
  decide +kernel

private theorem partW450k12h12_82 : entry false policyW450k12h12 12 12 170473 148678 2 4449498171 250000 375000 = true := by
  decide +kernel

private theorem partW450k12h12_83 : entry false policyW450k12h12 12 12 148678 126753 3 4449302449 250000 375000 = true := by
  decide +kernel

private theorem partW450k12h12_84 : entry false policyW450k12h12 12 12 126753 107369 3 1032305 250000 375000 = true := by
  decide +kernel

private theorem chainW450k12h12_85 : ChainAt false policyW450k12h12 12 12 107369 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 107369) < 250000)

private theorem chainW450k12h12_84 : ChainAt false policyW450k12h12 12 12 126753 250000 375000 :=
  ChainAt.cons partW450k12h12_84 (chainW450k12h12_85)

private theorem partW450k12h12_86 : entry false policyW450k12h12 12 12 202457 188210 3 1650441 375000 500000 = true := by
  decide +kernel

private theorem partW450k12h12_87 : entry false policyW450k12h12 12 12 188210 171428 3 1512537 375000 500000 = true := by
  decide +kernel

private theorem partW450k12h12_88 : entry false policyW450k12h12 12 12 171428 147293 3 1307585 375000 500000 = true := by
  decide +kernel

private theorem chainW450k12h12_89 : ChainAt false policyW450k12h12 12 12 147293 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 147293) < 375000)

private theorem chainW450k12h12_79 : ChainAt false policyW450k12h12 12 12 202457 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partW450k12h12_80 (ChainAt.cons partW450k12h12_81 (ChainAt.cons partW450k12h12_82 (ChainAt.cons partW450k12h12_83 (chainW450k12h12_84))))) (ChainAt.cons partW450k12h12_86 (ChainAt.cons partW450k12h12_87 (ChainAt.cons partW450k12h12_88 (chainW450k12h12_89))))

private theorem chainW450k12h12_4 : ChainAt false policyW450k12h12 12 12 231552 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW450k12h12_5 (ChainAt.cons partW450k12h12_6 (ChainAt.cons partW450k12h12_7 (ChainAt.cons partW450k12h12_8 (chainW450k12h12_9))))) (ChainAt.cons partW450k12h12_76 (ChainAt.cons partW450k12h12_77 (ChainAt.cons partW450k12h12_78 (chainW450k12h12_79))))

private theorem partW450k12h12_90 : entry false policyW450k12h12 12 12 254000 216737 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW450k12h12_91 : entry false policyW450k12h12 12 12 216737 187661 2 1688955 500000 1000000 = true := by
  decide +kernel

private theorem partW450k12h12_92 : entry false policyW450k12h12 12 12 187661 138744 3 1055757 500000 1000000 = true := by
  decide +kernel

private theorem chainW450k12h12_93 : ChainAt false policyW450k12h12 12 12 138744 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 138744) < 500000)

private theorem chainW450k12h12_0 : ChainAt false policyW450k12h12 12 12 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW450k12h12_1 (ChainAt.cons partW450k12h12_2 (ChainAt.cons partW450k12h12_3 (chainW450k12h12_4)))) (ChainAt.cons partW450k12h12_90 (ChainAt.cons partW450k12h12_91 (ChainAt.cons partW450k12h12_92 (chainW450k12h12_93))))

private theorem coverW450k12h12 : Covers false policyW450k12h12 12 12 :=
  chainW450k12h12_0

theorem rangeW450k12h12 : Section false 450 474 12 12 :=
  section_of (N:=450) (M:=474) (k:=12) (H:=12) (p:=10369) (u:=95074) (P:=22405) coverW450k12h12 tollW450k12h12 gainW450k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
