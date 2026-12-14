module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k11h11 : Mid.Policy := ⟨450, 499, 36, 11, 10341, 93392, false⟩

private theorem gainW450k11h11 : WorstPoint.Gram.checkGain false 11 19955 450 50 = true := by
  decide +kernel

private theorem tollW450k11h11 : WorstPoint.crestToll policyW450k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k11h11_1 : entry false policyW450k11h11 11 11 254000 242214 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW450k11h11_2 : entry false policyW450k11h11 11 11 242214 239576 2 1973611 0 500000 = true := by
  decide +kernel

private theorem partW450k11h11_3 : entry false policyW450k11h11 11 11 239576 238039 2 1962863 0 500000 = true := by
  decide +kernel

private theorem partW450k11h11_5 : entry false policyW450k11h11 11 11 238039 222541 2 1956571 0 250000 = true := by
  decide +kernel

private theorem partW450k11h11_6 : entry false policyW450k11h11 11 11 222541 214991 2 1891973 0 250000 = true := by
  decide +kernel

private theorem partW450k11h11_7 : entry false policyW450k11h11 11 11 214991 212520 2 1859687 0 250000 = true := by
  decide +kernel

private theorem partW450k11h11_8 : entry false policyW450k11h11 11 11 212520 210992 2 1848997 0 250000 = true := by
  decide +kernel

private theorem partW450k11h11_10 : entry false policyW450k11h11 11 11 210992 200977 2 1842357 0 125000 = true := by
  decide +kernel

private theorem partW450k11h11_11 : entry false policyW450k11h11 11 11 200977 194957 2 1798221 0 125000 = true := by
  decide +kernel

private theorem partW450k11h11_12 : entry false policyW450k11h11 11 11 194957 192190 2 1771159 0 125000 = true := by
  decide +kernel

private theorem partW450k11h11_13 : entry false policyW450k11h11 11 11 192190 190286 2 1758581 0 125000 = true := by
  decide +kernel

private theorem partW450k11h11_14 : entry false policyW450k11h11 11 11 190286 187903 2 4447754319 0 125000 = true := by
  decide +kernel

private theorem partW450k11h11_16 : entry false policyW450k11h11 11 11 187903 171151 2 4447743359 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_17 : entry false policyW450k11h11 11 11 171151 151113 2 4447664265 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_18 : entry false policyW450k11h11 11 11 151113 133617 2 4247564179 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_19 : entry false policyW450k11h11 11 11 133617 120179 2 4047471195 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_20 : entry false policyW450k11h11 11 11 120179 105494 2 4049395723 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_21 : entry false policyW450k11h11 11 11 105494 92135 2 3849308043 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_22 : entry false policyW450k11h11 11 11 92135 81158 3 3649222799 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_23 : entry false policyW450k11h11 11 11 81158 71062 3 3849148379 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_24 : entry false policyW450k11h11 11 11 71062 62114 3 3851075151 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_25 : entry false policyW450k11h11 11 11 62114 54401 3 3851005759 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_26 : entry false policyW450k11h11 11 11 54401 48382 3 3870941833 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_27 : entry false policyW450k11h11 11 11 48382 43770 3 3870888709 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_28 : entry false policyW450k11h11 11 11 43770 40306 3 3870845723 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_29 : entry false policyW450k11h11 11 11 40306 37870 3 3670811727 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_30 : entry false policyW450k11h11 11 11 37870 35852 3 3670787081 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_31 : entry false policyW450k11h11 11 11 35852 34122 3 3670766057 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_32 : entry false policyW450k11h11 11 11 34122 32803 3 3670747557 0 62500 = true := by
  decide +kernel

private theorem partW450k11h11_34 : entry false policyW450k11h11 11 11 32803 27767 3 3470732935 0 31250 = true := by
  decide +kernel

private theorem partW450k11h11_35 : entry false policyW450k11h11 11 11 27767 24226 3 3470675009 0 31250 = true := by
  decide +kernel

private theorem partW450k11h11_36 : entry false policyW450k11h11 11 11 24226 21680 3 3470631061 0 31250 = true := by
  decide +kernel

private theorem partW450k11h11_37 : entry false policyW450k11h11 11 11 21680 19905 3 3470597437 0 31250 = true := by
  decide +kernel

private theorem partW450k11h11_39 : entry false policyW450k11h11 11 11 19905 16630 3 3270572613 0 15625 = true := by
  decide +kernel

private theorem partW450k11h11_40 : entry false policyW450k11h11 11 11 16630 14358 3 3270524101 0 15625 = true := by
  decide +kernel

private theorem partW450k11h11_41 : entry false policyW450k11h11 11 11 14358 13062 3 3270487571 0 15625 = true := by
  decide +kernel

private theorem partW450k11h11_43 : entry false policyW450k11h11 11 11 13062 10822 3 3070465229 0 7812 = true := by
  decide +kernel

private theorem partW450k11h11_44 : entry false policyW450k11h11 11 11 10822 9573 3 3070424187 0 7812 = true := by
  decide +kernel

private theorem partW450k11h11_45 : entry false policyW450k11h11 11 11 9573 8805 3 3070399439 0 7812 = true := by
  decide +kernel

private theorem partW450k11h11_46 : entry false policyW450k11h11 11 11 8805 8297 3 2870383211 0 7812 = true := by
  decide +kernel

private theorem partW450k11h11_47 : entry false policyW450k11h11 11 11 8297 7604 4 3070372423 0 7812 = true := by
  decide +kernel

private theorem partW450k11h11_48 : entry false policyW450k11h11 11 11 7604 6310 4 3070356875 0 7812 = true := by
  decide +kernel

private theorem partW450k11h11_49 : entry false policyW450k11h11 11 11 6310 1991 3 1125531448274 0 7812 = true := by
  decide +kernel

private theorem partW450k11h11_50 : entry false policyW450k11h11 11 11 1991 0 2 183484 0 7812 = true := by
  decide +kernel

private theorem partW450k11h11_51 : entry false policyW450k11h11 11 11 13062 10753 3 3070406763 7812 15625 = true := by
  decide +kernel

private theorem partW450k11h11_52 : entry false policyW450k11h11 11 11 10753 9088 3 3070355051 7812 15625 = true := by
  decide +kernel

private theorem partW450k11h11_53 : entry false policyW450k11h11 11 11 9088 6828 4 3070312065 7812 15625 = true := by
  decide +kernel

private theorem partW450k11h11_54 : entry false policyW450k11h11 11 11 6828 0 2 237410 7812 15625 = true := by
  decide +kernel

private theorem chainW450k11h11_42 : ChainAt false policyW450k11h11 11 11 13062 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partW450k11h11_43 (ChainAt.cons partW450k11h11_44 (ChainAt.cons partW450k11h11_45 (ChainAt.cons partW450k11h11_46 (ChainAt.cons partW450k11h11_47 (ChainAt.cons partW450k11h11_48 (ChainAt.cons partW450k11h11_49 (ChainAt.endAt partW450k11h11_50)))))))) (ChainAt.cons partW450k11h11_51 (ChainAt.cons partW450k11h11_52 (ChainAt.cons partW450k11h11_53 (ChainAt.endAt partW450k11h11_54))))

private theorem chainW450k11h11_41 : ChainAt false policyW450k11h11 11 11 14358 0 15625 :=
  ChainAt.cons partW450k11h11_41 (chainW450k11h11_42)

private theorem partW450k11h11_55 : entry false policyW450k11h11 11 11 19905 16067 3 3470480695 15625 31250 = true := by
  decide +kernel

private theorem partW450k11h11_56 : entry false policyW450k11h11 11 11 16067 13317 3 3270404281 15625 31250 = true := by
  decide +kernel

private theorem partW450k11h11_57 : entry false policyW450k11h11 11 11 13317 10006 4 3270337933 15625 31250 = true := by
  decide +kernel

private theorem partW450k11h11_58 : entry false policyW450k11h11 11 11 10006 4003 3 226178 15625 31250 = true := by
  decide +kernel

private theorem chainW450k11h11_59 : ChainAt false policyW450k11h11 11 11 4003 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 4003) < 15625)

private theorem chainW450k11h11_57 : ChainAt false policyW450k11h11 11 11 13317 15625 31250 :=
  ChainAt.cons partW450k11h11_57 (ChainAt.cons partW450k11h11_58 (chainW450k11h11_59))

private theorem chainW450k11h11_38 : ChainAt false policyW450k11h11 11 11 19905 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partW450k11h11_39 (ChainAt.cons partW450k11h11_40 (chainW450k11h11_41))) (ChainAt.cons partW450k11h11_55 (ChainAt.cons partW450k11h11_56 (chainW450k11h11_57)))

private theorem partW450k11h11_60 : entry false policyW450k11h11 11 11 32803 27013 3 3870599343 31250 62500 = true := by
  decide +kernel

private theorem partW450k11h11_61 : entry false policyW450k11h11 11 11 27013 20907 3 3670502581 31250 62500 = true := by
  decide +kernel

private theorem partW450k11h11_62 : entry false policyW450k11h11 11 11 20907 13950 3 3470368325 31250 62500 = true := by
  decide +kernel

private theorem chainW450k11h11_63 : ChainAt false policyW450k11h11 11 11 13950 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13950) < 31250)

private theorem chainW450k11h11_33 : ChainAt false policyW450k11h11 11 11 32803 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partW450k11h11_34 (ChainAt.cons partW450k11h11_35 (ChainAt.cons partW450k11h11_36 (ChainAt.cons partW450k11h11_37 (chainW450k11h11_38))))) (ChainAt.cons partW450k11h11_60 (ChainAt.cons partW450k11h11_61 (ChainAt.cons partW450k11h11_62 (chainW450k11h11_63))))

private theorem chainW450k11h11_27 : ChainAt false policyW450k11h11 11 11 48382 0 62500 :=
  ChainAt.cons partW450k11h11_27 (ChainAt.cons partW450k11h11_28 (ChainAt.cons partW450k11h11_29 (ChainAt.cons partW450k11h11_30 (ChainAt.cons partW450k11h11_31 (ChainAt.cons partW450k11h11_32 (chainW450k11h11_33))))))

private theorem partW450k11h11_64 : entry false policyW450k11h11 11 11 187903 172556 2 4447722551 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_65 : entry false policyW450k11h11 11 11 172556 153911 2 4447643263 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_66 : entry false policyW450k11h11 11 11 153911 134930 2 4447540933 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_67 : entry false policyW450k11h11 11 11 134930 116104 2 4249428277 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_68 : entry false policyW450k11h11 11 11 116104 100476 2 4049305925 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_69 : entry false policyW450k11h11 11 11 100476 87404 3 3849193681 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_70 : entry false policyW450k11h11 11 11 87404 74439 3 4051090133 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_71 : entry false policyW450k11h11 11 11 74439 63037 3 4250974877 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_72 : entry false policyW450k11h11 11 11 63037 54028 3 4450858481 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_73 : entry false policyW450k11h11 11 11 54028 45600 3 4470750973 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_74 : entry false policyW450k11h11 11 11 45600 35860 3 4272629475 62500 125000 = true := by
  decide +kernel

private theorem partW450k11h11_75 : entry false policyW450k11h11 11 11 35860 24117 3 3870432845 62500 125000 = true := by
  decide +kernel

private theorem chainW450k11h11_76 : ChainAt false policyW450k11h11 11 11 24117 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 24117) < 62500)

private theorem chainW450k11h11_75 : ChainAt false policyW450k11h11 11 11 35860 62500 125000 :=
  ChainAt.cons partW450k11h11_75 (chainW450k11h11_76)

private theorem chainW450k11h11_15 : ChainAt false policyW450k11h11 11 11 187903 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW450k11h11_16 (ChainAt.cons partW450k11h11_17 (ChainAt.cons partW450k11h11_18 (ChainAt.cons partW450k11h11_19 (ChainAt.cons partW450k11h11_20 (ChainAt.cons partW450k11h11_21 (ChainAt.cons partW450k11h11_22 (ChainAt.cons partW450k11h11_23 (ChainAt.cons partW450k11h11_24 (ChainAt.cons partW450k11h11_25 (ChainAt.cons partW450k11h11_26 (chainW450k11h11_27)))))))))))) (ChainAt.cons partW450k11h11_64 (ChainAt.cons partW450k11h11_65 (ChainAt.cons partW450k11h11_66 (ChainAt.cons partW450k11h11_67 (ChainAt.cons partW450k11h11_68 (ChainAt.cons partW450k11h11_69 (ChainAt.cons partW450k11h11_70 (ChainAt.cons partW450k11h11_71 (ChainAt.cons partW450k11h11_72 (ChainAt.cons partW450k11h11_73 (ChainAt.cons partW450k11h11_74 (chainW450k11h11_75))))))))))))

private theorem chainW450k11h11_13 : ChainAt false policyW450k11h11 11 11 192190 0 125000 :=
  ChainAt.cons partW450k11h11_13 (ChainAt.cons partW450k11h11_14 (chainW450k11h11_15))

private theorem partW450k11h11_77 : entry false policyW450k11h11 11 11 210992 200172 2 1816531 125000 250000 = true := by
  decide +kernel

private theorem partW450k11h11_78 : entry false policyW450k11h11 11 11 200172 194674 2 1760077 125000 250000 = true := by
  decide +kernel

private theorem partW450k11h11_79 : entry false policyW450k11h11 11 11 194674 191339 2 1730565 125000 250000 = true := by
  decide +kernel

private theorem partW450k11h11_80 : entry false policyW450k11h11 11 11 191339 189401 2 1712371 125000 250000 = true := by
  decide +kernel

private theorem partW450k11h11_82 : entry false policyW450k11h11 11 11 189401 174692 2 4447706139 125000 187500 = true := by
  decide +kernel

private theorem partW450k11h11_83 : entry false policyW450k11h11 11 11 174692 157297 2 4447622375 125000 187500 = true := by
  decide +kernel

private theorem partW450k11h11_84 : entry false policyW450k11h11 11 11 157297 138637 2 4449516133 125000 187500 = true := by
  decide +kernel

private theorem partW450k11h11_85 : entry false policyW450k11h11 11 11 138637 116798 2 4249390927 125000 187500 = true := by
  decide +kernel

private theorem partW450k11h11_86 : entry false policyW450k11h11 11 11 116798 100508 2 4049224073 125000 187500 = true := by
  decide +kernel

private theorem partW450k11h11_87 : entry false policyW450k11h11 11 11 100508 85767 3 4049077969 125000 187500 = true := by
  decide +kernel

private theorem partW450k11h11_88 : entry false policyW450k11h11 11 11 85767 71068 3 4450918825 125000 187500 = true := by
  decide +kernel

private theorem partW450k11h11_89 : entry false policyW450k11h11 11 11 71068 53866 3 4452706207 125000 187500 = true := by
  decide +kernel

private theorem chainW450k11h11_90 : ChainAt false policyW450k11h11 11 11 53866 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 53866) < 125000)

private theorem partW450k11h11_91 : entry false policyW450k11h11 11 11 189401 175380 2 4447677135 187500 250000 = true := by
  decide +kernel

private theorem partW450k11h11_92 : entry false policyW450k11h11 11 11 175380 159276 2 4447587239 187500 250000 = true := by
  decide +kernel

private theorem partW450k11h11_93 : entry false policyW450k11h11 11 11 159276 136840 2 4449474881 187500 250000 = true := by
  decide +kernel

private theorem partW450k11h11_94 : entry false policyW450k11h11 11 11 136840 114783 2 4449295529 187500 250000 = true := by
  decide +kernel

private theorem partW450k11h11_95 : entry false policyW450k11h11 11 11 114783 96966 3 4249075013 187500 250000 = true := by
  decide +kernel

private theorem partW450k11h11_96 : entry false policyW450k11h11 11 11 96966 74141 3 4450822723 187500 250000 = true := by
  decide +kernel

private theorem chainW450k11h11_97 : ChainAt false policyW450k11h11 11 11 74141 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 74141) < 187500)

private theorem chainW450k11h11_81 : ChainAt false policyW450k11h11 11 11 189401 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partW450k11h11_82 (ChainAt.cons partW450k11h11_83 (ChainAt.cons partW450k11h11_84 (ChainAt.cons partW450k11h11_85 (ChainAt.cons partW450k11h11_86 (ChainAt.cons partW450k11h11_87 (ChainAt.cons partW450k11h11_88 (ChainAt.cons partW450k11h11_89 (chainW450k11h11_90))))))))) (ChainAt.cons partW450k11h11_91 (ChainAt.cons partW450k11h11_92 (ChainAt.cons partW450k11h11_93 (ChainAt.cons partW450k11h11_94 (ChainAt.cons partW450k11h11_95 (ChainAt.cons partW450k11h11_96 (chainW450k11h11_97)))))))

private theorem chainW450k11h11_80 : ChainAt false policyW450k11h11 11 11 191339 125000 250000 :=
  ChainAt.cons partW450k11h11_80 (chainW450k11h11_81)

private theorem chainW450k11h11_9 : ChainAt false policyW450k11h11 11 11 210992 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW450k11h11_10 (ChainAt.cons partW450k11h11_11 (ChainAt.cons partW450k11h11_12 (chainW450k11h11_13)))) (ChainAt.cons partW450k11h11_77 (ChainAt.cons partW450k11h11_78 (ChainAt.cons partW450k11h11_79 (chainW450k11h11_80))))

private theorem partW450k11h11_98 : entry false policyW450k11h11 11 11 238039 210920 2 1939793 250000 500000 = true := by
  decide +kernel

private theorem partW450k11h11_99 : entry false policyW450k11h11 11 11 210920 204890 2 1779647 250000 500000 = true := by
  decide +kernel

private theorem partW450k11h11_100 : entry false policyW450k11h11 11 11 204890 203579 2 1741223 250000 500000 = true := by
  decide +kernel

private theorem partW450k11h11_102 : entry false policyW450k11h11 11 11 203579 193900 2 1732709 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_103 : entry false policyW450k11h11 11 11 193900 188665 2 1667929 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_104 : entry false policyW450k11h11 11 11 188665 185406 2 1631341 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_105 : entry false policyW450k11h11 11 11 185406 182774 2 1607951 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_106 : entry false policyW450k11h11 11 11 182774 178859 2 1588691 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_107 : entry false policyW450k11h11 11 11 178859 173201 2 1559395 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_108 : entry false policyW450k11h11 11 11 173201 163630 2 4449520003 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_109 : entry false policyW450k11h11 11 11 163630 150404 2 4449441159 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_110 : entry false policyW450k11h11 11 11 150404 133687 2 4449319675 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_111 : entry false policyW450k11h11 11 11 133687 110163 2 4449133143 250000 375000 = true := by
  decide +kernel

private theorem partW450k11h11_112 : entry false policyW450k11h11 11 11 110163 81575 3 617287 250000 375000 = true := by
  decide +kernel

private theorem chainW450k11h11_113 : ChainAt false policyW450k11h11 11 11 81575 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 81575) < 250000)

private theorem chainW450k11h11_106 : ChainAt false policyW450k11h11 11 11 182774 250000 375000 :=
  ChainAt.cons partW450k11h11_106 (ChainAt.cons partW450k11h11_107 (ChainAt.cons partW450k11h11_108 (ChainAt.cons partW450k11h11_109 (ChainAt.cons partW450k11h11_110 (ChainAt.cons partW450k11h11_111 (ChainAt.cons partW450k11h11_112 (chainW450k11h11_113)))))))

private theorem partW450k11h11_114 : entry false policyW450k11h11 11 11 203579 188399 2 1660411 375000 500000 = true := by
  decide +kernel

private theorem partW450k11h11_115 : entry false policyW450k11h11 11 11 188399 171883 2 1514531 375000 500000 = true := by
  decide +kernel

private theorem partW450k11h11_116 : entry false policyW450k11h11 11 11 171883 149104 2 1314133 375000 500000 = true := by
  decide +kernel

private theorem chainW450k11h11_117 : ChainAt false policyW450k11h11 11 11 149104 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 149104) < 375000)

private theorem chainW450k11h11_101 : ChainAt false policyW450k11h11 11 11 203579 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partW450k11h11_102 (ChainAt.cons partW450k11h11_103 (ChainAt.cons partW450k11h11_104 (ChainAt.cons partW450k11h11_105 (chainW450k11h11_106))))) (ChainAt.cons partW450k11h11_114 (ChainAt.cons partW450k11h11_115 (ChainAt.cons partW450k11h11_116 (chainW450k11h11_117))))

private theorem chainW450k11h11_4 : ChainAt false policyW450k11h11 11 11 238039 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW450k11h11_5 (ChainAt.cons partW450k11h11_6 (ChainAt.cons partW450k11h11_7 (ChainAt.cons partW450k11h11_8 (chainW450k11h11_9))))) (ChainAt.cons partW450k11h11_98 (ChainAt.cons partW450k11h11_99 (ChainAt.cons partW450k11h11_100 (chainW450k11h11_101))))

private theorem partW450k11h11_118 : entry false policyW450k11h11 11 11 254000 218846 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW450k11h11_119 : entry false policyW450k11h11 11 11 218846 188838 2 1713195 500000 1000000 = true := by
  decide +kernel

private theorem partW450k11h11_120 : entry false policyW450k11h11 11 11 188838 146097 2 1151317 500000 1000000 = true := by
  decide +kernel

private theorem chainW450k11h11_121 : ChainAt false policyW450k11h11 11 11 146097 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 146097) < 500000)

private theorem chainW450k11h11_0 : ChainAt false policyW450k11h11 11 11 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW450k11h11_1 (ChainAt.cons partW450k11h11_2 (ChainAt.cons partW450k11h11_3 (chainW450k11h11_4)))) (ChainAt.cons partW450k11h11_118 (ChainAt.cons partW450k11h11_119 (ChainAt.cons partW450k11h11_120 (chainW450k11h11_121))))

private theorem coverW450k11h11 : Covers false policyW450k11h11 11 11 :=
  chainW450k11h11_0

theorem rangeW450k11h11 : Section false 450 499 11 11 :=
  section_of (N:=450) (M:=499) (k:=11) (H:=11) (p:=10341) (u:=93392) (P:=19955) coverW450k11h11 tollW450k11h11 gainW450k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
