module

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 400 to 412, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS400k12h12 : Mid.Policy := ⟨400, 412, 39, 12, 12446, 99189, false⟩

private theorem gainS400k12h12 : WorstPoint.Gram.checkGain true 12 26937 400 13 = true := by
  decide +kernel

private theorem tollS400k12h12 : WorstPoint.crestToll policyS400k12h12 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS400k12h12_1 : entry true policyS400k12h12 12 12 254000 248477 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS400k12h12_3 : entry true policyS400k12h12 12 12 248477 236363 2 1998901 0 250000 = true := by
  decide +kernel

private theorem partS400k12h12_4 : entry true policyS400k12h12 12 12 236363 231022 3 1949689 0 250000 = true := by
  decide +kernel

private theorem partS400k12h12_5 : entry true policyS400k12h12 12 12 231022 227036 3 1927591 0 250000 = true := by
  decide +kernel

private theorem partS400k12h12_6 : entry true policyS400k12h12 12 12 227036 225525 3 1910933 0 250000 = true := by
  decide +kernel

private theorem partS400k12h12_7 : entry true policyS400k12h12 12 12 225525 224042 3 1904581 0 250000 = true := by
  decide +kernel

private theorem partS400k12h12_8 : entry true policyS400k12h12 12 12 224042 222961 3 1898325 0 250000 = true := by
  decide +kernel

private theorem partS400k12h12_10 : entry true policyS400k12h12 12 12 222961 208210 3 4849898599 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_11 : entry true policyS400k12h12 12 12 208210 194932 3 4849835051 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_12 : entry true policyS400k12h12 12 12 194932 184372 3 4849775895 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_13 : entry true policyS400k12h12 12 12 184372 175907 3 4849727393 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_14 : entry true policyS400k12h12 12 12 175907 168988 3 4649687301 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_15 : entry true policyS400k12h12 12 12 168988 162904 3 4449653777 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_16 : entry true policyS400k12h12 12 12 162904 156872 3 4449623905 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_17 : entry true policyS400k12h12 12 12 156872 152295 3 4449593733 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_18 : entry true policyS400k12h12 12 12 152295 148695 3 4449570449 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_19 : entry true policyS400k12h12 12 12 148695 145470 3 4449551889 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_20 : entry true policyS400k12h12 12 12 145470 143607 3 4449535071 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_21 : entry true policyS400k12h12 12 12 143607 142375 3 4449525271 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_22 : entry true policyS400k12h12 12 12 142375 140192 3 4449518755 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_23 : entry true policyS400k12h12 12 12 140192 139106 3 4449507139 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_24 : entry true policyS400k12h12 12 12 139106 137781 3 4449501327 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_25 : entry true policyS400k12h12 12 12 137781 136235 3 4449494205 0 125000 = true := by
  decide +kernel

private theorem partS400k12h12_27 : entry true policyS400k12h12 12 12 136235 123628 3 4251485653 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_28 : entry true policyS400k12h12 12 12 123628 111974 3 4251415683 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_29 : entry true policyS400k12h12 12 12 111974 100016 3 4051347553 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_30 : entry true policyS400k12h12 12 12 100016 90438 3 4071274085 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_31 : entry true policyS400k12h12 12 12 90438 82341 4 4071211989 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_32 : entry true policyS400k12h12 12 12 82341 75180 4 4071156877 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_33 : entry true policyS400k12h12 12 12 75180 69911 4 4071105831 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_34 : entry true policyS400k12h12 12 12 69911 65414 4 4073066701 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_35 : entry true policyS400k12h12 12 12 65414 62087 4 4073032121 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_36 : entry true policyS400k12h12 12 12 62087 59595 4 4073005765 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_37 : entry true policyS400k12h12 12 12 59595 57594 4 4072985557 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_38 : entry true policyS400k12h12 12 12 57594 56303 4 4072969023 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_39 : entry true policyS400k12h12 12 12 56303 54751 4 4072958205 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_40 : entry true policyS400k12h12 12 12 54751 53465 4 4072945031 0 62500 = true := by
  decide +kernel

private theorem partS400k12h12_42 : entry true policyS400k12h12 12 12 53465 46492 4 4092933993 0 31250 = true := by
  decide +kernel

private theorem partS400k12h12_43 : entry true policyS400k12h12 12 12 46492 41662 4 4092871575 0 31250 = true := by
  decide +kernel

private theorem partS400k12h12_44 : entry true policyS400k12h12 12 12 41662 38047 4 4094825547 0 31250 = true := by
  decide +kernel

private theorem partS400k12h12_45 : entry true policyS400k12h12 12 12 38047 35208 4 3892789119 0 31250 = true := by
  decide +kernel

private theorem partS400k12h12_46 : entry true policyS400k12h12 12 12 35208 33187 4 3892759445 0 31250 = true := by
  decide +kernel

private theorem partS400k12h12_47 : entry true policyS400k12h12 12 12 33187 31999 4 3892737585 0 31250 = true := by
  decide +kernel

private theorem partS400k12h12_49 : entry true policyS400k12h12 12 12 31999 28627 4 3692724225 0 15625 = true := by
  decide +kernel

private theorem partS400k12h12_50 : entry true policyS400k12h12 12 12 28627 23567 4 3538932379610622 0 15625 = true := by
  decide +kernel

private theorem partS400k12h12_51 : entry true policyS400k12h12 12 12 23567 13785 4 2720954147570488 0 15625 = true := by
  decide +kernel

private theorem partS400k12h12_52 : entry true policyS400k12h12 12 12 13785 0 3 970001940475610 0 15625 = true := by
  decide +kernel

private theorem partS400k12h12_53 : entry true policyS400k12h12 12 12 31999 29817 4 3892663009 15625 31250 = true := by
  decide +kernel

private theorem partS400k12h12_54 : entry true policyS400k12h12 12 12 29817 26056 4 3090864749492088 15625 31250 = true := by
  decide +kernel

private theorem partS400k12h12_55 : entry true policyS400k12h12 12 12 26056 18726 4 2466880617455578 15625 31250 = true := by
  decide +kernel

private theorem partS400k12h12_56 : entry true policyS400k12h12 12 12 18726 2740 3 1078002156456366 15625 31250 = true := by
  decide +kernel

private theorem chainS400k12h12_57 : ChainAt true policyS400k12h12 12 12 2740 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 2740) < 15625)

private theorem chainS400k12h12_48 : ChainAt true policyS400k12h12 12 12 31999 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partS400k12h12_49 (ChainAt.cons partS400k12h12_50 (ChainAt.cons partS400k12h12_51 (ChainAt.endAt partS400k12h12_52)))) (ChainAt.cons partS400k12h12_53 (ChainAt.cons partS400k12h12_54 (ChainAt.cons partS400k12h12_55 (ChainAt.cons partS400k12h12_56 (chainS400k12h12_57)))))

private theorem partS400k12h12_58 : entry true policyS400k12h12 12 12 53465 47627 4 4292852401 31250 62500 = true := by
  decide +kernel

private theorem partS400k12h12_59 : entry true policyS400k12h12 12 12 47627 43305 4 4292790083 31250 62500 = true := by
  decide +kernel

private theorem partS400k12h12_60 : entry true policyS400k12h12 12 12 43305 40039 4 4294740217 31250 62500 = true := by
  decide +kernel

private theorem partS400k12h12_61 : entry true policyS400k12h12 12 12 40039 37750 4 4294699913 31250 62500 = true := by
  decide +kernel

private theorem partS400k12h12_62 : entry true policyS400k12h12 12 12 37750 35924 4 4094669849 31250 62500 = true := by
  decide +kernel

private theorem partS400k12h12_63 : entry true policyS400k12h12 12 12 35924 34346 4 4094644911 31250 62500 = true := by
  decide +kernel

private theorem partS400k12h12_64 : entry true policyS400k12h12 12 12 34346 33135 4 4094622451 31250 62500 = true := by
  decide +kernel

private theorem partS400k12h12_66 : entry true policyS400k12h12 12 12 33135 29402 4 4094604575 31250 46875 = true := by
  decide +kernel

private theorem partS400k12h12_67 : entry true policyS400k12h12 12 12 29402 23072 4 2388804445343200 31250 46875 = true := by
  decide +kernel

private theorem partS400k12h12_68 : entry true policyS400k12h12 12 12 23072 8842 4 1148002296419446 31250 46875 = true := by
  decide +kernel

private theorem chainS400k12h12_69 : ChainAt true policyS400k12h12 12 12 8842 31250 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 8842) < 31250)

private theorem partS400k12h12_70 : entry true policyS400k12h12 12 12 33135 28417 4 4094507753 46875 62500 = true := by
  decide +kernel

private theorem partS400k12h12_71 : entry true policyS400k12h12 12 12 28417 17897 4 1604003208397780 46875 62500 = true := by
  decide +kernel

private theorem chainS400k12h12_72 : ChainAt true policyS400k12h12 12 12 17897 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 17897) < 46875)

private theorem chainS400k12h12_65 : ChainAt true policyS400k12h12 12 12 33135 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partS400k12h12_66 (ChainAt.cons partS400k12h12_67 (ChainAt.cons partS400k12h12_68 (chainS400k12h12_69)))) (ChainAt.cons partS400k12h12_70 (ChainAt.cons partS400k12h12_71 (chainS400k12h12_72)))

private theorem chainS400k12h12_41 : ChainAt true policyS400k12h12 12 12 53465 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS400k12h12_42 (ChainAt.cons partS400k12h12_43 (ChainAt.cons partS400k12h12_44 (ChainAt.cons partS400k12h12_45 (ChainAt.cons partS400k12h12_46 (ChainAt.cons partS400k12h12_47 (chainS400k12h12_48))))))) (ChainAt.cons partS400k12h12_58 (ChainAt.cons partS400k12h12_59 (ChainAt.cons partS400k12h12_60 (ChainAt.cons partS400k12h12_61 (ChainAt.cons partS400k12h12_62 (ChainAt.cons partS400k12h12_63 (ChainAt.cons partS400k12h12_64 (chainS400k12h12_65))))))))

private theorem chainS400k12h12_27 : ChainAt true policyS400k12h12 12 12 136235 0 62500 :=
  ChainAt.cons partS400k12h12_27 (ChainAt.cons partS400k12h12_28 (ChainAt.cons partS400k12h12_29 (ChainAt.cons partS400k12h12_30 (ChainAt.cons partS400k12h12_31 (ChainAt.cons partS400k12h12_32 (ChainAt.cons partS400k12h12_33 (ChainAt.cons partS400k12h12_34 (ChainAt.cons partS400k12h12_35 (ChainAt.cons partS400k12h12_36 (ChainAt.cons partS400k12h12_37 (ChainAt.cons partS400k12h12_38 (ChainAt.cons partS400k12h12_39 (ChainAt.cons partS400k12h12_40 (chainS400k12h12_41))))))))))))))

private theorem partS400k12h12_73 : entry true policyS400k12h12 12 12 136235 119321 3 4451436521 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_74 : entry true policyS400k12h12 12 12 119321 104725 3 4451328085 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_75 : entry true policyS400k12h12 12 12 104725 93673 3 4451225885 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_76 : entry true policyS400k12h12 12 12 93673 83401 4 4471141643 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_77 : entry true policyS400k12h12 12 12 83401 74992 4 4473056451 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_78 : entry true policyS400k12h12 12 12 74992 67946 4 4672980545 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_79 : entry true policyS400k12h12 12 12 67946 62434 4 4672911051 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_80 : entry true policyS400k12h12 12 12 62434 58416 4 4672852009 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_81 : entry true policyS400k12h12 12 12 58416 55400 4 4672805703 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_82 : entry true policyS400k12h12 12 12 55400 51215 4 4674768731 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_83 : entry true policyS400k12h12 12 12 51215 46699 4 4694713543 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_84 : entry true policyS400k12h12 12 12 46699 41870 4 4494647145 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_85 : entry true policyS400k12h12 12 12 41870 36245 4 4294565045 62500 125000 = true := by
  decide +kernel

private theorem partS400k12h12_86 : entry true policyS400k12h12 12 12 36245 29088 4 4294443399 62500 125000 = true := by
  decide +kernel

private theorem chainS400k12h12_87 : ChainAt true policyS400k12h12 12 12 29088 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 29088) < 62500)

private theorem chainS400k12h12_73 : ChainAt true policyS400k12h12 12 12 136235 62500 125000 :=
  ChainAt.cons partS400k12h12_73 (ChainAt.cons partS400k12h12_74 (ChainAt.cons partS400k12h12_75 (ChainAt.cons partS400k12h12_76 (ChainAt.cons partS400k12h12_77 (ChainAt.cons partS400k12h12_78 (ChainAt.cons partS400k12h12_79 (ChainAt.cons partS400k12h12_80 (ChainAt.cons partS400k12h12_81 (ChainAt.cons partS400k12h12_82 (ChainAt.cons partS400k12h12_83 (ChainAt.cons partS400k12h12_84 (ChainAt.cons partS400k12h12_85 (ChainAt.cons partS400k12h12_86 (chainS400k12h12_87))))))))))))))

private theorem chainS400k12h12_26 : ChainAt true policyS400k12h12 12 12 136235 0 125000 :=
  ChainAt.split (mid:=62500) (chainS400k12h12_27) (chainS400k12h12_73)

private theorem chainS400k12h12_13 : ChainAt true policyS400k12h12 12 12 184372 0 125000 :=
  ChainAt.cons partS400k12h12_13 (ChainAt.cons partS400k12h12_14 (ChainAt.cons partS400k12h12_15 (ChainAt.cons partS400k12h12_16 (ChainAt.cons partS400k12h12_17 (ChainAt.cons partS400k12h12_18 (ChainAt.cons partS400k12h12_19 (ChainAt.cons partS400k12h12_20 (ChainAt.cons partS400k12h12_21 (ChainAt.cons partS400k12h12_22 (ChainAt.cons partS400k12h12_23 (ChainAt.cons partS400k12h12_24 (ChainAt.cons partS400k12h12_25 (chainS400k12h12_26)))))))))))))

private theorem partS400k12h12_88 : entry true policyS400k12h12 12 12 222961 208302 3 1876691 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_89 : entry true policyS400k12h12 12 12 208302 196146 3 4849807537 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_90 : entry true policyS400k12h12 12 12 196146 182967 3 4849743371 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_91 : entry true policyS400k12h12 12 12 182967 170347 3 4849670513 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_92 : entry true policyS400k12h12 12 12 170347 159301 3 4649596831 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_93 : entry true policyS400k12h12 12 12 159301 151134 3 4649529027 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_94 : entry true policyS400k12h12 12 12 151134 139378 3 4651476469 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_95 : entry true policyS400k12h12 12 12 139378 125782 3 4651396555 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_96 : entry true policyS400k12h12 12 12 125782 114611 3 4651296479 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_97 : entry true policyS400k12h12 12 12 114611 106244 3 4651206371 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_98 : entry true policyS400k12h12 12 12 106244 100077 3 4651132809 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_99 : entry true policyS400k12h12 12 12 100077 92761 4 4853074551 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_100 : entry true policyS400k12h12 12 12 92761 83924 4 4872999249 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_101 : entry true policyS400k12h12 12 12 83924 73143 4 4874896495 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_102 : entry true policyS400k12h12 12 12 73143 59651 4 4874742357 125000 250000 = true := by
  decide +kernel

private theorem partS400k12h12_103 : entry true policyS400k12h12 12 12 59651 40330 4 4894389957 125000 250000 = true := by
  decide +kernel

private theorem chainS400k12h12_104 : ChainAt true policyS400k12h12 12 12 40330 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 40330) < 125000)

private theorem chainS400k12h12_91 : ChainAt true policyS400k12h12 12 12 182967 125000 250000 :=
  ChainAt.cons partS400k12h12_91 (ChainAt.cons partS400k12h12_92 (ChainAt.cons partS400k12h12_93 (ChainAt.cons partS400k12h12_94 (ChainAt.cons partS400k12h12_95 (ChainAt.cons partS400k12h12_96 (ChainAt.cons partS400k12h12_97 (ChainAt.cons partS400k12h12_98 (ChainAt.cons partS400k12h12_99 (ChainAt.cons partS400k12h12_100 (ChainAt.cons partS400k12h12_101 (ChainAt.cons partS400k12h12_102 (ChainAt.cons partS400k12h12_103 (chainS400k12h12_104)))))))))))))

private theorem chainS400k12h12_9 : ChainAt true policyS400k12h12 12 12 222961 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS400k12h12_10 (ChainAt.cons partS400k12h12_11 (ChainAt.cons partS400k12h12_12 (chainS400k12h12_13)))) (ChainAt.cons partS400k12h12_88 (ChainAt.cons partS400k12h12_89 (ChainAt.cons partS400k12h12_90 (chainS400k12h12_91))))

private theorem partS400k12h12_105 : entry true policyS400k12h12 12 12 248477 220379 3 1996857 250000 500000 = true := by
  decide +kernel

private theorem partS400k12h12_106 : entry true policyS400k12h12 12 12 220379 209377 3 1837693 250000 500000 = true := by
  decide +kernel

private theorem partS400k12h12_107 : entry true policyS400k12h12 12 12 209377 204892 3 1769925 250000 500000 = true := by
  decide +kernel

private theorem partS400k12h12_108 : entry true policyS400k12h12 12 12 204892 203228 3 1741235 250000 500000 = true := by
  decide +kernel

private theorem partS400k12h12_109 : entry true policyS400k12h12 12 12 203228 202250 3 1730419 250000 500000 = true := by
  decide +kernel

private theorem partS400k12h12_111 : entry true policyS400k12h12 12 12 202250 188707 3 4849728865 250000 375000 = true := by
  decide +kernel

private theorem partS400k12h12_112 : entry true policyS400k12h12 12 12 188707 173598 3 4851636489 250000 375000 = true := by
  decide +kernel

private theorem partS400k12h12_113 : entry true policyS400k12h12 12 12 173598 151261 3 4851523543 250000 375000 = true := by
  decide +kernel

private theorem partS400k12h12_114 : entry true policyS400k12h12 12 12 151261 130446 3 4851328495 250000 375000 = true := by
  decide +kernel

private theorem partS400k12h12_115 : entry true policyS400k12h12 12 12 130446 107499 3 4851090487 250000 375000 = true := by
  decide +kernel

private theorem chainS400k12h12_116 : ChainAt true policyS400k12h12 12 12 107499 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 107499) < 250000)

private theorem chainS400k12h12_115 : ChainAt true policyS400k12h12 12 12 130446 250000 375000 :=
  ChainAt.cons partS400k12h12_115 (chainS400k12h12_116)

private theorem partS400k12h12_117 : entry true policyS400k12h12 12 12 202250 186986 3 1648591 375000 500000 = true := by
  decide +kernel

private theorem partS400k12h12_118 : entry true policyS400k12h12 12 12 186986 169350 3 1499499 375000 500000 = true := by
  decide +kernel

private theorem partS400k12h12_119 : entry true policyS400k12h12 12 12 169350 146224 3 1276635 375000 500000 = true := by
  decide +kernel

private theorem chainS400k12h12_120 : ChainAt true policyS400k12h12 12 12 146224 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 146224) < 375000)

private theorem chainS400k12h12_110 : ChainAt true policyS400k12h12 12 12 202250 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS400k12h12_111 (ChainAt.cons partS400k12h12_112 (ChainAt.cons partS400k12h12_113 (ChainAt.cons partS400k12h12_114 (chainS400k12h12_115))))) (ChainAt.cons partS400k12h12_117 (ChainAt.cons partS400k12h12_118 (ChainAt.cons partS400k12h12_119 (chainS400k12h12_120))))

private theorem chainS400k12h12_2 : ChainAt true policyS400k12h12 12 12 248477 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS400k12h12_3 (ChainAt.cons partS400k12h12_4 (ChainAt.cons partS400k12h12_5 (ChainAt.cons partS400k12h12_6 (ChainAt.cons partS400k12h12_7 (ChainAt.cons partS400k12h12_8 (chainS400k12h12_9))))))) (ChainAt.cons partS400k12h12_105 (ChainAt.cons partS400k12h12_106 (ChainAt.cons partS400k12h12_107 (ChainAt.cons partS400k12h12_108 (ChainAt.cons partS400k12h12_109 (chainS400k12h12_110))))))

private theorem partS400k12h12_121 : entry true policyS400k12h12 12 12 254000 226434 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS400k12h12_122 : entry true policyS400k12h12 12 12 226434 193581 3 1794271 500000 1000000 = true := by
  decide +kernel

private theorem partS400k12h12_123 : entry true policyS400k12h12 12 12 193581 156441 3 1316925 500000 1000000 = true := by
  decide +kernel

private theorem chainS400k12h12_124 : ChainAt true policyS400k12h12 12 12 156441 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 156441) < 500000)

private theorem chainS400k12h12_0 : ChainAt true policyS400k12h12 12 12 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS400k12h12_1 (chainS400k12h12_2)) (ChainAt.cons partS400k12h12_121 (ChainAt.cons partS400k12h12_122 (ChainAt.cons partS400k12h12_123 (chainS400k12h12_124))))

private theorem coverS400k12h12 : Covers true policyS400k12h12 12 12 :=
  chainS400k12h12_0

theorem rangeS400k12h12 : Section true 400 412 12 12 :=
  section_of (N:=400) (M:=412) (k:=12) (H:=12) (p:=12446) (u:=99189) (P:=26937) coverS400k12h12 tollS400k12h12 gainS400k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
