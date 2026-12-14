module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 519 to 537, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW519k11h11 : Mid.Policy := ⟨519, 537, 37, 11, 8510, 93208, false⟩

private theorem gainW519k11h11 : WorstPoint.Gram.checkGain false 11 20683 519 19 = true := by
  decide +kernel

private theorem tollW519k11h11 : WorstPoint.crestToll policyW519k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW519k11h11_0 : entry false policyW519k11h11 11 11 254000 238856 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_1 : entry false policyW519k11h11 11 11 238856 222892 2 1959917 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_2 : entry false policyW519k11h11 11 11 222892 209317 2 1893459 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_3 : entry false policyW519k11h11 11 11 209317 199005 2 1835049 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_4 : entry false policyW519k11h11 11 11 199005 191690 2 1789401 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_5 : entry false policyW519k11h11 11 11 191690 186794 2 1756299 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_6 : entry false policyW519k11h11 11 11 186794 182988 2 1733789 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_7 : entry false policyW519k11h11 11 11 182988 176187 2 1716085 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_8 : entry false policyW519k11h11 11 11 176187 170678 2 1683987 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_9 : entry false policyW519k11h11 11 11 170678 165953 2 1657529 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_10 : entry false policyW519k11h11 11 11 165953 162558 2 1634495 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_11 : entry false policyW519k11h11 11 11 162558 159695 2 1617741 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_12 : entry false policyW519k11h11 11 11 159695 157321 2 1603477 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_13 : entry false policyW519k11h11 11 11 157321 155308 2 1591551 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_14 : entry false policyW519k11h11 11 11 155308 153056 2 1581367 0 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_16 : entry false policyW519k11h11 11 11 153056 139252 2 1569897 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_17 : entry false policyW519k11h11 11 11 139252 129109 2 1497661 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_18 : entry false policyW519k11h11 11 11 129109 122689 2 1442271 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_19 : entry false policyW519k11h11 11 11 122689 110017 2 1406081 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_20 : entry false policyW519k11h11 11 11 110017 98940 2 1331755 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_21 : entry false policyW519k11h11 11 11 98940 92352 2 1263191 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_22 : entry false policyW519k11h11 11 11 92352 88600 2 1220581 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_23 : entry false policyW519k11h11 11 11 88600 85674 3 1195633 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_24 : entry false policyW519k11h11 11 11 85674 83230 3 1175807 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_25 : entry false policyW519k11h11 11 11 83230 80030 3 1158987 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_26 : entry false policyW519k11h11 11 11 80030 76089 3 1136585 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_27 : entry false policyW519k11h11 11 11 76089 71615 3 1108371 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_28 : entry false policyW519k11h11 11 11 71615 66872 3 1075441 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_29 : entry false policyW519k11h11 11 11 66872 61815 3 1039387 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_30 : entry false policyW519k11h11 11 11 61815 56775 3 999507 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_31 : entry false policyW519k11h11 11 11 56775 51274 3 958103 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_32 : entry false policyW519k11h11 11 11 51274 46259 3 910753 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_33 : entry false policyW519k11h11 11 11 46259 41818 3 865319 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_34 : entry false policyW519k11h11 11 11 41818 37985 3 822979 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_35 : entry false policyW519k11h11 11 11 37985 34548 3 784591 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_36 : entry false policyW519k11h11 11 11 34548 31425 3 748485 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_37 : entry false policyW519k11h11 11 11 31425 28569 3 714085 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_38 : entry false policyW519k11h11 11 11 28569 26252 3 681097 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_39 : entry false policyW519k11h11 11 11 26252 24038 3 653101 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_40 : entry false policyW519k11h11 11 11 24038 22240 3 625169 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_41 : entry false policyW519k11h11 11 11 22240 20573 3 601525 0 188642 = true := by
  decide +kernel

private theorem partW519k11h11_43 : entry false policyW519k11h11 11 11 20573 17387 3 578733 0 21015 = true := by
  decide +kernel

private theorem partW519k11h11_44 : entry false policyW519k11h11 11 11 17387 15406 3 532441 0 21015 = true := by
  decide +kernel

private theorem partW519k11h11_46 : entry false policyW519k11h11 11 11 15406 13362 3 501485 0 10507 = true := by
  decide +kernel

private theorem partW519k11h11_48 : entry false policyW519k11h11 11 11 13362 11786 3 467379 0 5253 = true := by
  decide +kernel

private theorem partW519k11h11_49 : entry false policyW519k11h11 11 11 11786 9865 4 439255 0 5253 = true := by
  decide +kernel

private theorem partW519k11h11_50 : entry false policyW519k11h11 11 11 9865 7346 4 402293 0 5253 = true := by
  decide +kernel

private theorem partW519k11h11_51 : entry false policyW519k11h11 11 11 7346 0 3 1148843496678 0 5253 = true := by
  decide +kernel

private theorem partW519k11h11_52 : entry false policyW519k11h11 11 11 13362 11225 4 430091 5253 10507 = true := by
  decide +kernel

private theorem partW519k11h11_53 : entry false policyW519k11h11 11 11 11225 8204 4 386569 5253 10507 = true := by
  decide +kernel

private theorem partW519k11h11_54 : entry false policyW519k11h11 11 11 8204 0 3 1122691437112 5253 10507 = true := by
  decide +kernel

private theorem chainW519k11h11_47 : ChainAt false policyW519k11h11 11 11 13362 0 10507 :=
  ChainAt.split (mid:=5253) (ChainAt.cons partW519k11h11_48 (ChainAt.cons partW519k11h11_49 (ChainAt.cons partW519k11h11_50 (ChainAt.endAt partW519k11h11_51)))) (ChainAt.cons partW519k11h11_52 (ChainAt.cons partW519k11h11_53 (ChainAt.endAt partW519k11h11_54)))

private theorem partW519k11h11_55 : entry false policyW519k11h11 11 11 15406 12981 3 429601 10507 21015 = true := by
  decide +kernel

private theorem partW519k11h11_56 : entry false policyW519k11h11 11 11 12981 10243 4 378269 10507 21015 = true := by
  decide +kernel

private theorem partW519k11h11_57 : entry false policyW519k11h11 11 11 10243 4449 3 1090557399896 10507 21015 = true := by
  decide +kernel

private theorem chainW519k11h11_58 : ChainAt false policyW519k11h11 11 11 4449 10507 21015 :=
  ChainAt.close (by decide +kernel : min 21015 (Maple.exteriorCost 4449) < 10507)

private theorem chainW519k11h11_45 : ChainAt false policyW519k11h11 11 11 15406 0 21015 :=
  ChainAt.split (mid:=10507) (ChainAt.cons partW519k11h11_46 (chainW519k11h11_47)) (ChainAt.cons partW519k11h11_55 (ChainAt.cons partW519k11h11_56 (ChainAt.cons partW519k11h11_57 (chainW519k11h11_58))))

private theorem partW519k11h11_59 : entry false policyW519k11h11 11 11 20573 15431 3 450535 21015 188642 = true := by
  decide +kernel

private theorem partW519k11h11_60 : entry false policyW519k11h11 11 11 15431 8525 4 330833 21015 188642 = true := by
  decide +kernel

private theorem chainW519k11h11_61 : ChainAt false policyW519k11h11 11 11 8525 21015 188642 :=
  ChainAt.close (by decide +kernel : min 188642 (Maple.exteriorCost 8525) < 21015)

private theorem chainW519k11h11_42 : ChainAt false policyW519k11h11 11 11 20573 0 188642 :=
  ChainAt.split (mid:=21015) (ChainAt.cons partW519k11h11_43 (ChainAt.cons partW519k11h11_44 (chainW519k11h11_45))) (ChainAt.cons partW519k11h11_59 (ChainAt.cons partW519k11h11_60 (chainW519k11h11_61)))

private theorem chainW519k11h11_41 : ChainAt false policyW519k11h11 11 11 22240 0 188642 :=
  ChainAt.cons partW519k11h11_41 (chainW519k11h11_42)

private theorem chainW519k11h11_27 : ChainAt false policyW519k11h11 11 11 76089 0 188642 :=
  ChainAt.cons partW519k11h11_27 (ChainAt.cons partW519k11h11_28 (ChainAt.cons partW519k11h11_29 (ChainAt.cons partW519k11h11_30 (ChainAt.cons partW519k11h11_31 (ChainAt.cons partW519k11h11_32 (ChainAt.cons partW519k11h11_33 (ChainAt.cons partW519k11h11_34 (ChainAt.cons partW519k11h11_35 (ChainAt.cons partW519k11h11_36 (ChainAt.cons partW519k11h11_37 (ChainAt.cons partW519k11h11_38 (ChainAt.cons partW519k11h11_39 (ChainAt.cons partW519k11h11_40 (chainW519k11h11_41))))))))))))))

private theorem partW519k11h11_62 : entry false policyW519k11h11 11 11 153056 125961 2 1422527 188642 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_63 : entry false policyW519k11h11 11 11 125961 101453 2 1187633 188642 1000000 = true := by
  decide +kernel

private theorem partW519k11h11_64 : entry false policyW519k11h11 11 11 101453 70532 3 888701 188642 1000000 = true := by
  decide +kernel

private theorem chainW519k11h11_65 : ChainAt false policyW519k11h11 11 11 70532 188642 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 70532) < 188642)

private theorem chainW519k11h11_15 : ChainAt false policyW519k11h11 11 11 153056 0 1000000 :=
  ChainAt.split (mid:=188642) (ChainAt.cons partW519k11h11_16 (ChainAt.cons partW519k11h11_17 (ChainAt.cons partW519k11h11_18 (ChainAt.cons partW519k11h11_19 (ChainAt.cons partW519k11h11_20 (ChainAt.cons partW519k11h11_21 (ChainAt.cons partW519k11h11_22 (ChainAt.cons partW519k11h11_23 (ChainAt.cons partW519k11h11_24 (ChainAt.cons partW519k11h11_25 (ChainAt.cons partW519k11h11_26 (chainW519k11h11_27)))))))))))) (ChainAt.cons partW519k11h11_62 (ChainAt.cons partW519k11h11_63 (ChainAt.cons partW519k11h11_64 (chainW519k11h11_65))))

private theorem chainW519k11h11_13 : ChainAt false policyW519k11h11 11 11 157321 0 1000000 :=
  ChainAt.cons partW519k11h11_13 (ChainAt.cons partW519k11h11_14 (chainW519k11h11_15))

private theorem coverW519k11h11 : Covers false policyW519k11h11 11 11 :=
  ChainAt.cons partW519k11h11_0 (ChainAt.cons partW519k11h11_1 (ChainAt.cons partW519k11h11_2 (ChainAt.cons partW519k11h11_3 (ChainAt.cons partW519k11h11_4 (ChainAt.cons partW519k11h11_5 (ChainAt.cons partW519k11h11_6 (ChainAt.cons partW519k11h11_7 (ChainAt.cons partW519k11h11_8 (ChainAt.cons partW519k11h11_9 (ChainAt.cons partW519k11h11_10 (ChainAt.cons partW519k11h11_11 (ChainAt.cons partW519k11h11_12 (chainW519k11h11_13)))))))))))))

theorem rangeW519k11h11 : Section false 519 537 11 11 :=
  section_of (N:=519) (M:=537) (k:=11) (H:=11) (p:=8510) (u:=93208) (P:=20683) coverW519k11h11 tollW519k11h11 gainW519k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
