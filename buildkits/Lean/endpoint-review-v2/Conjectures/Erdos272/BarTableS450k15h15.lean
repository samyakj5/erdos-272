module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 462, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k15h15 : Mid.Policy := ⟨450, 462, 36, 15, 12480, 102527, false⟩

private theorem gainS450k15h15 : WorstPoint.Gram.checkGain true 15 35742 450 13 = true := by
  decide +kernel

private theorem tollS450k15h15 : WorstPoint.crestToll policyS450k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k15h15_1 : entry true policyS450k15h15 15 15 254000 245207 4 1999 0 500000 = true := by
  decide +kernel

private theorem partS450k15h15_3 : entry true policyS450k15h15 15 15 245207 229381 4 1985737 0 250000 = true := by
  decide +kernel

private theorem partS450k15h15_4 : entry true policyS450k15h15 15 15 229381 214434 4 5651926401 0 250000 = true := by
  decide +kernel

private theorem partS450k15h15_5 : entry true policyS450k15h15 15 15 214434 205845 4 5451862733 0 250000 = true := by
  decide +kernel

private theorem partS450k15h15_6 : entry true policyS450k15h15 15 15 205845 201399 4 5251825057 0 250000 = true := by
  decide +kernel

private theorem partS450k15h15_7 : entry true policyS450k15h15 15 15 201399 199407 4 5251805351 0 250000 = true := by
  decide +kernel

private theorem partS450k15h15_9 : entry true policyS450k15h15 15 15 199407 187136 4 5051796253 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_10 : entry true policyS450k15h15 15 15 187136 178179 4 5051740421 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_11 : entry true policyS450k15h15 15 15 178179 168595 4 4851698303 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_12 : entry true policyS450k15h15 15 15 168595 161833 4 4851652265 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_13 : entry true policyS450k15h15 15 15 161833 155615 4 4651618791 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_14 : entry true policyS450k15h15 15 15 155615 150642 4 4651587575 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_15 : entry true policyS450k15h15 15 15 150642 146521 4 4651562157 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_16 : entry true policyS450k15h15 15 15 146521 142621 4 4651540775 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_17 : entry true policyS450k15h15 15 15 142621 140001 4 4651520259 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_18 : entry true policyS450k15h15 15 15 140001 137905 4 4651506321 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_19 : entry true policyS450k15h15 15 15 137905 136393 4 4651495075 0 125000 = true := by
  decide +kernel

private theorem partS450k15h15_21 : entry true policyS450k15h15 15 15 136393 125636 4 4451486709 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_22 : entry true policyS450k15h15 15 15 125636 117896 4 4451427259 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_23 : entry true policyS450k15h15 15 15 117896 109238 4 4471382911 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_24 : entry true policyS450k15h15 15 15 109238 101694 4 4473331521 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_25 : entry true policyS450k15h15 15 15 101694 95554 5 4473285053 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_26 : entry true policyS450k15h15 15 15 95554 89744 5 4473245947 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_27 : entry true policyS450k15h15 15 15 89744 85541 5 4473207767 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_28 : entry true policyS450k15h15 15 15 85541 82276 5 4673179569 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_29 : entry true policyS450k15h15 15 15 82276 79681 5 4673157025 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_30 : entry true policyS450k15h15 15 15 79681 77651 5 4493138607 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_31 : entry true policyS450k15h15 15 15 77651 75980 5 4493124131 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_32 : entry true policyS450k15h15 15 15 75980 74518 5 4493112073 0 62500 = true := by
  decide +kernel

private theorem partS450k15h15_34 : entry true policyS450k15h15 15 15 74518 69897 4 725333822252 0 31250 = true := by
  decide +kernel

private theorem partS450k15h15_35 : entry true policyS450k15h15 15 15 69897 63099 4 744469806990 0 31250 = true := by
  decide +kernel

private theorem partS450k15h15_36 : entry true policyS450k15h15 15 15 63099 53367 4 772973782754 0 31250 = true := by
  decide +kernel

private theorem partS450k15h15_37 : entry true policyS450k15h15 15 15 53367 39398 4 814543743594 0 31250 = true := by
  decide +kernel

private theorem partS450k15h15_38 : entry true policyS450k15h15 15 15 39398 19408 4 875897674854 0 31250 = true := by
  decide +kernel

private theorem partS450k15h15_39 : entry true policyS450k15h15 15 15 19408 0 3 562252 0 31250 = true := by
  decide +kernel

private theorem partS450k15h15_40 : entry true policyS450k15h15 15 15 74518 69251 5 4695044921 31250 62500 = true := by
  decide +kernel

private theorem partS450k15h15_41 : entry true policyS450k15h15 15 15 69251 64278 4 628539624436 31250 62500 = true := by
  decide +kernel

private theorem partS450k15h15_42 : entry true policyS450k15h15 15 15 64278 57378 4 648999601006 31250 62500 = true := by
  decide +kernel

private theorem partS450k15h15_43 : entry true policyS450k15h15 15 15 57378 47687 4 677749564978 31250 62500 = true := by
  decide +kernel

private theorem partS450k15h15_44 : entry true policyS450k15h15 15 15 47687 34111 4 718877505334 31250 62500 = true := by
  decide +kernel

private theorem partS450k15h15_45 : entry true policyS450k15h15 15 15 34111 11519 4 614934 31250 62500 = true := by
  decide +kernel

private theorem chainS450k15h15_46 : ChainAt true policyS450k15h15 15 15 11519 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 11519) < 31250)

private theorem chainS450k15h15_33 : ChainAt true policyS450k15h15 15 15 74518 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS450k15h15_34 (ChainAt.cons partS450k15h15_35 (ChainAt.cons partS450k15h15_36 (ChainAt.cons partS450k15h15_37 (ChainAt.cons partS450k15h15_38 (ChainAt.endAt partS450k15h15_39)))))) (ChainAt.cons partS450k15h15_40 (ChainAt.cons partS450k15h15_41 (ChainAt.cons partS450k15h15_42 (ChainAt.cons partS450k15h15_43 (ChainAt.cons partS450k15h15_44 (ChainAt.cons partS450k15h15_45 (chainS450k15h15_46)))))))

private theorem chainS450k15h15_27 : ChainAt true policyS450k15h15 15 15 89744 0 62500 :=
  ChainAt.cons partS450k15h15_27 (ChainAt.cons partS450k15h15_28 (ChainAt.cons partS450k15h15_29 (ChainAt.cons partS450k15h15_30 (ChainAt.cons partS450k15h15_31 (ChainAt.cons partS450k15h15_32 (chainS450k15h15_33))))))

private theorem partS450k15h15_47 : entry true policyS450k15h15 15 15 136393 120640 4 4653437693 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_48 : entry true policyS450k15h15 15 15 120640 107598 4 4673337115 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_49 : entry true policyS450k15h15 15 15 107598 98428 4 4673246965 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_50 : entry true policyS450k15h15 15 15 98428 90750 5 4673178931 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_51 : entry true policyS450k15h15 15 15 90750 84491 5 4875118555 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_52 : entry true policyS450k15h15 15 15 84491 79306 5 4875066263 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_53 : entry true policyS450k15h15 15 15 79306 75198 5 4895020627 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_54 : entry true policyS450k15h15 15 15 75198 72422 5 4894982713 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_55 : entry true policyS450k15h15 15 15 72422 70227 5 4894956101 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_56 : entry true policyS450k15h15 15 15 70227 68585 5 4894934431 62500 125000 = true := by
  decide +kernel

private theorem partS450k15h15_58 : entry true policyS450k15h15 15 15 68585 63555 5 4694917629 62500 93750 = true := by
  decide +kernel

private theorem partS450k15h15_59 : entry true policyS450k15h15 15 15 63555 58668 4 534685394414 62500 93750 = true := by
  decide +kernel

private theorem partS450k15h15_60 : entry true policyS450k15h15 15 15 58668 52022 4 554681358708 62500 93750 = true := by
  decide +kernel

private theorem partS450k15h15_61 : entry true policyS450k15h15 15 15 52022 42127 4 719896 62500 93750 = true := by
  decide +kernel

private theorem partS450k15h15_62 : entry true policyS450k15h15 15 15 42127 24862 4 565498 62500 93750 = true := by
  decide +kernel

private theorem chainS450k15h15_63 : ChainAt true policyS450k15h15 15 15 24862 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 24862) < 62500)

private theorem partS450k15h15_64 : entry true policyS450k15h15 15 15 68585 61854 5 4894815875 93750 125000 = true := by
  decide +kernel

private theorem partS450k15h15_65 : entry true policyS450k15h15 15 15 61854 56543 5 4894721629 93750 125000 = true := by
  decide +kernel

private theorem partS450k15h15_66 : entry true policyS450k15h15 15 15 56543 47718 5 628212 93750 125000 = true := by
  decide +kernel

private theorem partS450k15h15_67 : entry true policyS450k15h15 15 15 47718 28003 5 432532845588 93750 125000 = true := by
  decide +kernel

private theorem chainS450k15h15_68 : ChainAt true policyS450k15h15 15 15 28003 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28003) < 93750)

private theorem chainS450k15h15_57 : ChainAt true policyS450k15h15 15 15 68585 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partS450k15h15_58 (ChainAt.cons partS450k15h15_59 (ChainAt.cons partS450k15h15_60 (ChainAt.cons partS450k15h15_61 (ChainAt.cons partS450k15h15_62 (chainS450k15h15_63)))))) (ChainAt.cons partS450k15h15_64 (ChainAt.cons partS450k15h15_65 (ChainAt.cons partS450k15h15_66 (ChainAt.cons partS450k15h15_67 (chainS450k15h15_68)))))

private theorem chainS450k15h15_53 : ChainAt true policyS450k15h15 15 15 79306 62500 125000 :=
  ChainAt.cons partS450k15h15_53 (ChainAt.cons partS450k15h15_54 (ChainAt.cons partS450k15h15_55 (ChainAt.cons partS450k15h15_56 (chainS450k15h15_57))))

private theorem chainS450k15h15_20 : ChainAt true policyS450k15h15 15 15 136393 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS450k15h15_21 (ChainAt.cons partS450k15h15_22 (ChainAt.cons partS450k15h15_23 (ChainAt.cons partS450k15h15_24 (ChainAt.cons partS450k15h15_25 (ChainAt.cons partS450k15h15_26 (chainS450k15h15_27))))))) (ChainAt.cons partS450k15h15_47 (ChainAt.cons partS450k15h15_48 (ChainAt.cons partS450k15h15_49 (ChainAt.cons partS450k15h15_50 (ChainAt.cons partS450k15h15_51 (ChainAt.cons partS450k15h15_52 (chainS450k15h15_53)))))))

private theorem chainS450k15h15_13 : ChainAt true policyS450k15h15 15 15 161833 0 125000 :=
  ChainAt.cons partS450k15h15_13 (ChainAt.cons partS450k15h15_14 (ChainAt.cons partS450k15h15_15 (ChainAt.cons partS450k15h15_16 (ChainAt.cons partS450k15h15_17 (ChainAt.cons partS450k15h15_18 (ChainAt.cons partS450k15h15_19 (chainS450k15h15_20)))))))

private theorem partS450k15h15_69 : entry true policyS450k15h15 15 15 199407 180618 4 5251761255 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_70 : entry true policyS450k15h15 15 15 180618 165007 4 5051657331 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_71 : entry true policyS450k15h15 15 15 165007 152690 4 4851564693 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_72 : entry true policyS450k15h15 15 15 152690 139510 4 4851486857 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_73 : entry true policyS450k15h15 15 15 139510 125835 4 4853397685 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_74 : entry true policyS450k15h15 15 15 125835 115711 4 5053297291 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_75 : entry true policyS450k15h15 15 15 115711 108334 4 5055216025 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_76 : entry true policyS450k15h15 15 15 108334 103248 4 5075152177 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_77 : entry true policyS450k15h15 15 15 103248 98313 4 5075105339 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_78 : entry true policyS450k15h15 15 15 98313 92517 5 5075057263 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_79 : entry true policyS450k15h15 15 15 92517 85467 5 5074996807 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_80 : entry true policyS450k15h15 15 15 85467 77982 5 5074915799 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_81 : entry true policyS450k15h15 15 15 77982 69590 5 5094817063 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_82 : entry true policyS450k15h15 15 15 69590 59751 5 4894679349 125000 250000 = true := by
  decide +kernel

private theorem partS450k15h15_83 : entry true policyS450k15h15 15 15 59751 44295 5 271048662122 125000 250000 = true := by
  decide +kernel

private theorem chainS450k15h15_84 : ChainAt true policyS450k15h15 15 15 44295 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 44295) < 125000)

private theorem chainS450k15h15_73 : ChainAt true policyS450k15h15 15 15 139510 125000 250000 :=
  ChainAt.cons partS450k15h15_73 (ChainAt.cons partS450k15h15_74 (ChainAt.cons partS450k15h15_75 (ChainAt.cons partS450k15h15_76 (ChainAt.cons partS450k15h15_77 (ChainAt.cons partS450k15h15_78 (ChainAt.cons partS450k15h15_79 (ChainAt.cons partS450k15h15_80 (ChainAt.cons partS450k15h15_81 (ChainAt.cons partS450k15h15_82 (ChainAt.cons partS450k15h15_83 (chainS450k15h15_84)))))))))))

private theorem chainS450k15h15_8 : ChainAt true policyS450k15h15 15 15 199407 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k15h15_9 (ChainAt.cons partS450k15h15_10 (ChainAt.cons partS450k15h15_11 (ChainAt.cons partS450k15h15_12 (chainS450k15h15_13))))) (ChainAt.cons partS450k15h15_69 (ChainAt.cons partS450k15h15_70 (ChainAt.cons partS450k15h15_71 (ChainAt.cons partS450k15h15_72 (chainS450k15h15_73)))))

private theorem partS450k15h15_85 : entry true policyS450k15h15 15 15 245207 216145 4 1979217 250000 500000 = true := by
  decide +kernel

private theorem partS450k15h15_86 : entry true policyS450k15h15 15 15 216145 197881 4 5653817681 250000 500000 = true := by
  decide +kernel

private theorem partS450k15h15_87 : entry true policyS450k15h15 15 15 197881 184533 4 5451700451 250000 500000 = true := by
  decide +kernel

private theorem partS450k15h15_88 : entry true policyS450k15h15 15 15 184533 172340 4 5251606851 250000 500000 = true := by
  decide +kernel

private theorem partS450k15h15_89 : entry true policyS450k15h15 15 15 172340 153384 4 5253513967 250000 500000 = true := by
  decide +kernel

private theorem partS450k15h15_90 : entry true policyS450k15h15 15 15 153384 137691 4 1344135 250000 500000 = true := by
  decide +kernel

private theorem partS450k15h15_91 : entry true policyS450k15h15 15 15 137691 121200 4 1178097 250000 500000 = true := by
  decide +kernel

private theorem partS450k15h15_92 : entry true policyS450k15h15 15 15 121200 101360 5 939973 250000 500000 = true := by
  decide +kernel

private theorem chainS450k15h15_93 : ChainAt true policyS450k15h15 15 15 101360 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 101360) < 250000)

private theorem chainS450k15h15_2 : ChainAt true policyS450k15h15 15 15 245207 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k15h15_3 (ChainAt.cons partS450k15h15_4 (ChainAt.cons partS450k15h15_5 (ChainAt.cons partS450k15h15_6 (ChainAt.cons partS450k15h15_7 (chainS450k15h15_8)))))) (ChainAt.cons partS450k15h15_85 (ChainAt.cons partS450k15h15_86 (ChainAt.cons partS450k15h15_87 (ChainAt.cons partS450k15h15_88 (ChainAt.cons partS450k15h15_89 (ChainAt.cons partS450k15h15_90 (ChainAt.cons partS450k15h15_91 (ChainAt.cons partS450k15h15_92 (chainS450k15h15_93)))))))))

private theorem partS450k15h15_94 : entry true policyS450k15h15 15 15 254000 222080 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k15h15_95 : entry true policyS450k15h15 15 15 222080 183308 4 1748829 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k15h15_96 : ChainAt true policyS450k15h15 15 15 183308 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 183308) < 500000)

private theorem chainS450k15h15_0 : ChainAt true policyS450k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k15h15_1 (chainS450k15h15_2)) (ChainAt.cons partS450k15h15_94 (ChainAt.cons partS450k15h15_95 (chainS450k15h15_96)))

private theorem coverS450k15h15 : Covers true policyS450k15h15 15 15 :=
  chainS450k15h15_0

theorem rangeS450k15h15 : Section true 450 462 15 15 :=
  section_of (N:=450) (M:=462) (k:=15) (H:=15) (p:=12480) (u:=102527) (P:=35742) coverS450k15h15 tollS450k15h15 gainS450k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
