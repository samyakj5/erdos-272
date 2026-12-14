module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 450 to 456, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL450k14h14 : Mid.Policy := ⟨450, 456, 36, 14, 11258, 101711, false⟩

private theorem gainL450k14h14 : WorstPoint.Gram.checkGain true 13 30108 450 7 = true := by
  decide +kernel

private theorem tollL450k14h14 : WorstPoint.crestToll policyL450k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL450k14h14_1 : entry false policyL450k14h14 14 14 254000 244995 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL450k14h14_3 : entry false policyL450k14h14 14 14 244995 229219 3 1984881 0 250000 = true := by
  decide +kernel

private theorem partL450k14h14_4 : entry false policyL450k14h14 14 14 229219 213798 3 5449925523 0 250000 = true := by
  decide +kernel

private theorem partL450k14h14_5 : entry false policyL450k14h14 14 14 213798 204226 3 5251859783 0 250000 = true := by
  decide +kernel

private theorem partL450k14h14_6 : entry false policyL450k14h14 14 14 204226 198763 3 5051817707 0 250000 = true := by
  decide +kernel

private theorem partL450k14h14_7 : entry false policyL450k14h14 14 14 198763 196988 3 5051793365 0 250000 = true := by
  decide +kernel

private theorem partL450k14h14_8 : entry false policyL450k14h14 14 14 196988 195179 3 5051785385 0 250000 = true := by
  decide +kernel

private theorem partL450k14h14_10 : entry false policyL450k14h14 14 14 195179 182152 3 4649776813 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_11 : entry false policyL450k14h14 14 14 182152 170919 3 4649716821 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_12 : entry false policyL450k14h14 14 14 170919 161368 3 4449663145 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_13 : entry false policyL450k14h14 14 14 161368 154549 3 4449616275 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_14 : entry false policyL450k14h14 14 14 154549 148781 3 4249581759 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_15 : entry false policyL450k14h14 14 14 148781 144244 3 4249552135 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_16 : entry false policyL450k14h14 14 14 144244 140626 3 4249528429 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_17 : entry false policyL450k14h14 14 14 140626 137769 3 4251509257 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_18 : entry false policyL450k14h14 14 14 137769 134860 3 4251493941 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_19 : entry false policyL450k14h14 14 14 134860 132846 3 4251478183 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_20 : entry false policyL450k14h14 14 14 132846 130682 3 4251467173 0 125000 = true := by
  decide +kernel

private theorem partL450k14h14_22 : entry false policyL450k14h14 14 14 130682 119599 4 4051455051 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_23 : entry false policyL450k14h14 14 14 119599 106689 4 4251392575 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_24 : entry false policyL450k14h14 14 14 106689 93219 4 4251315783 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_25 : entry false policyL450k14h14 14 14 93219 82022 4 4271230543 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_26 : entry false policyL450k14h14 14 14 82022 73915 4 4271154851 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_27 : entry false policyL450k14h14 14 14 73915 67854 4 4273096767 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_28 : entry false policyL450k14h14 14 14 67854 63689 4 4273051227 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_29 : entry false policyL450k14h14 14 14 63689 60803 4 4273018741 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_30 : entry false policyL450k14h14 14 14 60803 58789 4 4272995605 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_31 : entry false policyL450k14h14 14 14 58789 57498 4 4272979131 0 62500 = true := by
  decide +kernel

private theorem partL450k14h14_33 : entry false policyL450k14h14 14 14 57498 53596 4 4092968243 0 31250 = true := by
  decide +kernel

private theorem partL450k14h14_34 : entry false policyL450k14h14 14 14 53596 50420 4 3892934927 0 31250 = true := by
  decide +kernel

private theorem partL450k14h14_35 : entry false policyL450k14h14 14 14 50420 48455 4 3892907069 0 31250 = true := by
  decide +kernel

private theorem partL450k14h14_37 : entry false policyL450k14h14 14 14 48455 46043 4 3892889393 0 15625 = true := by
  decide +kernel

private theorem partL450k14h14_38 : entry false policyL450k14h14 14 14 46043 44644 4 3892867199 0 15625 = true := by
  decide +kernel

private theorem partL450k14h14_39 : entry false policyL450k14h14 14 14 44644 43152 4 874297724462 0 15625 = true := by
  decide +kernel

private theorem partL450k14h14_40 : entry false policyL450k14h14 14 14 43152 40469 4 880969716892 0 15625 = true := by
  decide +kernel

private theorem partL450k14h14_41 : entry false policyL450k14h14 14 14 40469 35645 4 893031702708 0 15625 = true := by
  decide +kernel

private theorem partL450k14h14_42 : entry false policyL450k14h14 14 14 35645 26904 4 914923675118 0 15625 = true := by
  decide +kernel

private theorem partL450k14h14_43 : entry false policyL450k14h14 14 14 26904 10653 4 955309616406 0 15625 = true := by
  decide +kernel

private theorem partL450k14h14_44 : entry false policyL450k14h14 14 14 10653 0 2 417854 0 15625 = true := by
  decide +kernel

private theorem chainL450k14h14_41 : ChainAt false policyL450k14h14 14 14 40469 0 15625 :=
  ChainAt.cons partL450k14h14_41 (ChainAt.cons partL450k14h14_42 (ChainAt.cons partL450k14h14_43 (ChainAt.endAt partL450k14h14_44)))

private theorem partL450k14h14_45 : entry false policyL450k14h14 14 14 48455 45938 4 3892847149 15625 31250 = true := by
  decide +kernel

private theorem partL450k14h14_46 : entry false policyL450k14h14 14 14 45938 44238 4 3892821799 15625 31250 = true := by
  decide +kernel

private theorem partL450k14h14_47 : entry false policyL450k14h14 14 14 44238 42775 4 815309615616 15625 31250 = true := by
  decide +kernel

private theorem partL450k14h14_48 : entry false policyL450k14h14 14 14 42775 40085 4 821787606620 15625 31250 = true := by
  decide +kernel

private theorem partL450k14h14_49 : entry false policyL450k14h14 14 14 40085 35240 4 833761589272 15625 31250 = true := by
  decide +kernel

private theorem partL450k14h14_50 : entry false policyL450k14h14 14 14 35240 26411 4 855531554968 15625 31250 = true := by
  decide +kernel

private theorem partL450k14h14_51 : entry false policyL450k14h14 14 14 26411 10095 4 895909478558 15625 31250 = true := by
  decide +kernel

private theorem partL450k14h14_52 : entry false policyL450k14h14 14 14 10095 0 2 229892 15625 31250 = true := by
  decide +kernel

private theorem chainL450k14h14_49 : ChainAt false policyL450k14h14 14 14 40085 15625 31250 :=
  ChainAt.cons partL450k14h14_49 (ChainAt.cons partL450k14h14_50 (ChainAt.cons partL450k14h14_51 (ChainAt.endAt partL450k14h14_52)))

private theorem chainL450k14h14_36 : ChainAt false policyL450k14h14 14 14 48455 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL450k14h14_37 (ChainAt.cons partL450k14h14_38 (ChainAt.cons partL450k14h14_39 (ChainAt.cons partL450k14h14_40 (chainL450k14h14_41))))) (ChainAt.cons partL450k14h14_45 (ChainAt.cons partL450k14h14_46 (ChainAt.cons partL450k14h14_47 (ChainAt.cons partL450k14h14_48 (chainL450k14h14_49)))))

private theorem partL450k14h14_53 : entry false policyL450k14h14 14 14 57498 52261 4 4294892695 31250 62500 = true := by
  decide +kernel

private theorem partL450k14h14_54 : entry false policyL450k14h14 14 14 52261 48940 4 4294839965 31250 62500 = true := by
  decide +kernel

private theorem partL450k14h14_55 : entry false policyL450k14h14 14 14 48940 46429 4 4092804361 31250 62500 = true := by
  decide +kernel

private theorem partL450k14h14_56 : entry false policyL450k14h14 14 14 46429 44526 4 4094776415 31250 62500 = true := by
  decide +kernel

private theorem partL450k14h14_57 : entry false policyL450k14h14 14 14 44526 43283 4 4094754473 31250 62500 = true := by
  decide +kernel

private theorem partL450k14h14_59 : entry false policyL450k14h14 14 14 43283 39898 4 759183494840 31250 46875 = true := by
  decide +kernel

private theorem partL450k14h14_60 : entry false policyL450k14h14 14 14 39898 33801 4 774089467908 31250 46875 = true := by
  decide +kernel

private theorem partL450k14h14_61 : entry false policyL450k14h14 14 14 33801 22614 4 801253411636 31250 46875 = true := by
  decide +kernel

private theorem partL450k14h14_62 : entry false policyL450k14h14 14 14 22614 0 4 407692 31250 46875 = true := by
  decide +kernel

private theorem chainL450k14h14_61 : ChainAt false policyL450k14h14 14 14 33801 31250 46875 :=
  ChainAt.cons partL450k14h14_61 (ChainAt.endAt partL450k14h14_62)

private theorem partL450k14h14_63 : entry false policyL450k14h14 14 14 43283 39306 4 699315369306 46875 62500 = true := by
  decide +kernel

private theorem partL450k14h14_64 : entry false policyL450k14h14 14 14 39306 32049 4 716667327946 46875 62500 = true := by
  decide +kernel

private theorem partL450k14h14_65 : entry false policyL450k14h14 14 14 32049 17901 4 481600 46875 62500 = true := by
  decide +kernel

private theorem chainL450k14h14_66 : ChainAt false policyL450k14h14 14 14 17901 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 17901) < 46875)

private theorem chainL450k14h14_65 : ChainAt false policyL450k14h14 14 14 32049 46875 62500 :=
  ChainAt.cons partL450k14h14_65 (chainL450k14h14_66)

private theorem chainL450k14h14_58 : ChainAt false policyL450k14h14 14 14 43283 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partL450k14h14_59 (ChainAt.cons partL450k14h14_60 (chainL450k14h14_61))) (ChainAt.cons partL450k14h14_63 (ChainAt.cons partL450k14h14_64 (chainL450k14h14_65)))

private theorem chainL450k14h14_32 : ChainAt false policyL450k14h14 14 14 57498 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL450k14h14_33 (ChainAt.cons partL450k14h14_34 (ChainAt.cons partL450k14h14_35 (chainL450k14h14_36)))) (ChainAt.cons partL450k14h14_53 (ChainAt.cons partL450k14h14_54 (ChainAt.cons partL450k14h14_55 (ChainAt.cons partL450k14h14_56 (ChainAt.cons partL450k14h14_57 (chainL450k14h14_58))))))

private theorem chainL450k14h14_27 : ChainAt false policyL450k14h14 14 14 73915 0 62500 :=
  ChainAt.cons partL450k14h14_27 (ChainAt.cons partL450k14h14_28 (ChainAt.cons partL450k14h14_29 (ChainAt.cons partL450k14h14_30 (ChainAt.cons partL450k14h14_31 (chainL450k14h14_32)))))

private theorem partL450k14h14_67 : entry false policyL450k14h14 14 14 130682 112417 4 4251401745 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_68 : entry false policyL450k14h14 14 14 112417 95685 4 4451280879 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_69 : entry false policyL450k14h14 14 14 95685 82534 4 4673157701 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_70 : entry false policyL450k14h14 14 14 82534 72141 4 4673049097 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_71 : entry false policyL450k14h14 14 14 72141 64835 4 4672953137 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_72 : entry false policyL450k14h14 14 14 64835 59948 4 4672878303 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_73 : entry false policyL450k14h14 14 14 59948 56844 4 4674823729 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_74 : entry false policyL450k14h14 14 14 56844 53911 4 4474786495 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_75 : entry false policyL450k14h14 14 14 53911 51200 4 4494749477 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_76 : entry false policyL450k14h14 14 14 51200 48416 4 4294712937 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_77 : entry false policyL450k14h14 14 14 48416 45667 4 4294673073 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_78 : entry false policyL450k14h14 14 14 45667 43368 4 4294630579 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_79 : entry false policyL450k14h14 14 14 43368 40438 4 4094591821 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_80 : entry false policyL450k14h14 14 14 40438 34986 4 533278 62500 125000 = true := by
  decide +kernel

private theorem partL450k14h14_81 : entry false policyL450k14h14 14 14 34986 21226 4 675953080546 62500 125000 = true := by
  decide +kernel

private theorem chainL450k14h14_82 : ChainAt false policyL450k14h14 14 14 21226 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 21226) < 62500)

private theorem chainL450k14h14_72 : ChainAt false policyL450k14h14 14 14 64835 62500 125000 :=
  ChainAt.cons partL450k14h14_72 (ChainAt.cons partL450k14h14_73 (ChainAt.cons partL450k14h14_74 (ChainAt.cons partL450k14h14_75 (ChainAt.cons partL450k14h14_76 (ChainAt.cons partL450k14h14_77 (ChainAt.cons partL450k14h14_78 (ChainAt.cons partL450k14h14_79 (ChainAt.cons partL450k14h14_80 (ChainAt.cons partL450k14h14_81 (chainL450k14h14_82))))))))))

private theorem chainL450k14h14_21 : ChainAt false policyL450k14h14 14 14 130682 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL450k14h14_22 (ChainAt.cons partL450k14h14_23 (ChainAt.cons partL450k14h14_24 (ChainAt.cons partL450k14h14_25 (ChainAt.cons partL450k14h14_26 (chainL450k14h14_27)))))) (ChainAt.cons partL450k14h14_67 (ChainAt.cons partL450k14h14_68 (ChainAt.cons partL450k14h14_69 (ChainAt.cons partL450k14h14_70 (ChainAt.cons partL450k14h14_71 (chainL450k14h14_72))))))

private theorem chainL450k14h14_13 : ChainAt false policyL450k14h14 14 14 161368 0 125000 :=
  ChainAt.cons partL450k14h14_13 (ChainAt.cons partL450k14h14_14 (ChainAt.cons partL450k14h14_15 (ChainAt.cons partL450k14h14_16 (ChainAt.cons partL450k14h14_17 (ChainAt.cons partL450k14h14_18 (ChainAt.cons partL450k14h14_19 (ChainAt.cons partL450k14h14_20 (chainL450k14h14_21))))))))

private theorem partL450k14h14_83 : entry false policyL450k14h14 14 14 195179 176982 3 4851738149 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_84 : entry false policyL450k14h14 14 14 176982 162327 3 4651635955 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_85 : entry false policyL450k14h14 14 14 162327 149562 3 4451547757 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_86 : entry false policyL450k14h14 14 14 149562 134665 3 4451465889 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_87 : entry false policyL450k14h14 14 14 134665 120469 4 4451362693 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_88 : entry false policyL450k14h14 14 14 120469 107955 4 4651254641 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_89 : entry false policyL450k14h14 14 14 107955 96765 4 4853148549 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_90 : entry false policyL450k14h14 14 14 96765 84454 4 4853041353 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_91 : entry false policyL450k14h14 14 14 84454 71856 4 4874903121 125000 250000 = true := by
  decide +kernel

private theorem partL450k14h14_92 : entry false policyL450k14h14 14 14 71856 57953 4 4674720323 125000 250000 = true := by
  decide +kernel

private theorem chainL450k14h14_93 : ChainAt false policyL450k14h14 14 14 57953 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 57953) < 125000)

private theorem chainL450k14h14_86 : ChainAt false policyL450k14h14 14 14 149562 125000 250000 :=
  ChainAt.cons partL450k14h14_86 (ChainAt.cons partL450k14h14_87 (ChainAt.cons partL450k14h14_88 (ChainAt.cons partL450k14h14_89 (ChainAt.cons partL450k14h14_90 (ChainAt.cons partL450k14h14_91 (ChainAt.cons partL450k14h14_92 (chainL450k14h14_93)))))))

private theorem chainL450k14h14_9 : ChainAt false policyL450k14h14 14 14 195179 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL450k14h14_10 (ChainAt.cons partL450k14h14_11 (ChainAt.cons partL450k14h14_12 (chainL450k14h14_13)))) (ChainAt.cons partL450k14h14_83 (ChainAt.cons partL450k14h14_84 (ChainAt.cons partL450k14h14_85 (chainL450k14h14_86))))

private theorem partL450k14h14_94 : entry false policyL450k14h14 14 14 244995 215531 3 1978067 250000 500000 = true := by
  decide +kernel

private theorem partL450k14h14_95 : entry false policyL450k14h14 14 14 215531 201500 3 1808265 250000 500000 = true := by
  decide +kernel

private theorem partL450k14h14_96 : entry false policyL450k14h14 14 14 201500 187903 3 5251724337 250000 500000 = true := by
  decide +kernel

private theorem partL450k14h14_97 : entry false policyL450k14h14 14 14 187903 179335 3 5051630965 250000 500000 = true := by
  decide +kernel

private theorem partL450k14h14_98 : entry false policyL450k14h14 14 14 179335 165466 3 4851567851 250000 500000 = true := by
  decide +kernel

private theorem partL450k14h14_99 : entry false policyL450k14h14 14 14 165466 143677 3 4651456993 250000 500000 = true := by
  decide +kernel

private theorem partL450k14h14_100 : entry false policyL450k14h14 14 14 143677 127524 4 1245833 250000 500000 = true := by
  decide +kernel

private theorem partL450k14h14_101 : entry false policyL450k14h14 14 14 127524 106449 4 1043875 250000 500000 = true := by
  decide +kernel

private theorem chainL450k14h14_102 : ChainAt false policyL450k14h14 14 14 106449 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 106449) < 250000)

private theorem chainL450k14h14_2 : ChainAt false policyL450k14h14 14 14 244995 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL450k14h14_3 (ChainAt.cons partL450k14h14_4 (ChainAt.cons partL450k14h14_5 (ChainAt.cons partL450k14h14_6 (ChainAt.cons partL450k14h14_7 (ChainAt.cons partL450k14h14_8 (chainL450k14h14_9))))))) (ChainAt.cons partL450k14h14_94 (ChainAt.cons partL450k14h14_95 (ChainAt.cons partL450k14h14_96 (ChainAt.cons partL450k14h14_97 (ChainAt.cons partL450k14h14_98 (ChainAt.cons partL450k14h14_99 (ChainAt.cons partL450k14h14_100 (ChainAt.cons partL450k14h14_101 (chainL450k14h14_102)))))))))

private theorem partL450k14h14_103 : entry false policyL450k14h14 14 14 254000 221485 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL450k14h14_104 : entry false policyL450k14h14 14 14 221485 186158 3 1742403 500000 1000000 = true := by
  decide +kernel

private theorem chainL450k14h14_105 : ChainAt false policyL450k14h14 14 14 186158 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186158) < 500000)

private theorem chainL450k14h14_0 : ChainAt false policyL450k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL450k14h14_1 (chainL450k14h14_2)) (ChainAt.cons partL450k14h14_103 (ChainAt.cons partL450k14h14_104 (chainL450k14h14_105)))

private theorem coverL450k14h14 : Covers false policyL450k14h14 14 14 :=
  chainL450k14h14_0

theorem rangeL450k14h14 : Section 450 456 14 14 :=
  section_of (N:=450) (M:=456) (k:=14) (H:=14) (p:=11258) (u:=101711) (P:=30108) coverL450k14h14 tollL450k14h14 gainL450k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
