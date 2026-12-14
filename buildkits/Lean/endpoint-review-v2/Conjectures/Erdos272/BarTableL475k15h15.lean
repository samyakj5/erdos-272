module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 475 to 499, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL475k15h15 : Mid.Policy := ⟨475, 499, 36, 15, 11793, 101772, false⟩

private theorem gainL475k15h15 : WorstPoint.Gram.checkGain true 14 32931 475 25 = true := by
  decide +kernel

private theorem tollL475k15h15 : WorstPoint.crestToll policyL475k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL475k15h15_1 : entry false policyL475k15h15 15 15 254000 244172 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL475k15h15_2 : entry false policyL475k15h15 15 15 244172 242305 3 1981553 0 500000 = true := by
  decide +kernel

private theorem partL475k15h15_4 : entry false policyL475k15h15 15 15 242305 227277 3 1973981 0 250000 = true := by
  decide +kernel

private theorem partL475k15h15_5 : entry false policyL475k15h15 15 15 227277 212756 3 5451917395 0 250000 = true := by
  decide +kernel

private theorem partL475k15h15_6 : entry false policyL475k15h15 15 15 212756 205512 3 5251855271 0 250000 = true := by
  decide +kernel

private theorem partL475k15h15_7 : entry false policyL475k15h15 15 15 205512 201501 3 5251823589 0 250000 = true := by
  decide +kernel

private theorem partL475k15h15_8 : entry false policyL475k15h15 15 15 201501 200056 3 5251805807 0 250000 = true := by
  decide +kernel

private theorem partL475k15h15_9 : entry false policyL475k15h15 15 15 200056 197672 3 5051799157 0 250000 = true := by
  decide +kernel

private theorem partL475k15h15_11 : entry false policyL475k15h15 15 15 197672 185268 3 4851788265 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_12 : entry false policyL475k15h15 15 15 185268 176299 3 4651731363 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_13 : entry false policyL475k15h15 15 15 176299 168266 3 4651689171 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_14 : entry false policyL475k15h15 15 15 168266 160682 3 4451650261 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_15 : entry false policyL475k15h15 15 15 160682 155359 4 4451612859 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_16 : entry false policyL475k15h15 15 15 155359 150597 4 4451586077 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_17 : entry false policyL475k15h15 15 15 150597 146355 4 4451561725 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_18 : entry false policyL475k15h15 15 15 146355 143194 4 4451539707 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_19 : entry false policyL475k15h15 15 15 143194 139829 4 4451523091 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_20 : entry false policyL475k15h15 15 15 139829 137635 4 4451505201 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_21 : entry false policyL475k15h15 15 15 137635 135177 4 4451493419 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_22 : entry false policyL475k15h15 15 15 135177 133618 4 4451480109 0 125000 = true := by
  decide +kernel

private theorem partL475k15h15_24 : entry false policyL475k15h15 15 15 133618 121566 4 4251471403 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_25 : entry false policyL475k15h15 15 15 121566 109461 4 4451404105 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_26 : entry false policyL475k15h15 15 15 109461 97232 4 4471332867 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_27 : entry false policyL475k15h15 15 15 97232 87729 4 4473256755 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_28 : entry false policyL475k15h15 15 15 87729 80604 4 4273194037 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_29 : entry false policyL475k15h15 15 15 80604 75678 4 4273144907 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_30 : entry false policyL475k15h15 15 15 75678 71466 5 4273109659 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_31 : entry false policyL475k15h15 15 15 71466 68364 5 4273078599 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_32 : entry false policyL475k15h15 15 15 68364 65934 5 4473055335 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_33 : entry false policyL475k15h15 15 15 65934 64081 5 4495036601 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_34 : entry false policyL475k15h15 15 15 64081 62281 5 4495022065 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_35 : entry false policyL475k15h15 15 15 62281 60987 5 4495007743 0 62500 = true := by
  decide +kernel

private theorem partL475k15h15_37 : entry false policyL475k15h15 15 15 60987 56966 5 4292997115 0 31250 = true := by
  decide +kernel

private theorem partL475k15h15_38 : entry false policyL475k15h15 15 15 56966 53638 5 4292963997 0 31250 = true := by
  decide +kernel

private theorem partL475k15h15_39 : entry false policyL475k15h15 15 15 53638 51057 5 4292935689 0 31250 = true := by
  decide +kernel

private theorem partL475k15h15_40 : entry false policyL475k15h15 15 15 51057 49178 5 4292913125 0 31250 = true := by
  decide +kernel

private theorem partL475k15h15_41 : entry false policyL475k15h15 15 15 49178 47771 5 4292896339 0 31250 = true := by
  decide +kernel

private theorem partL475k15h15_43 : entry false policyL475k15h15 15 15 47771 41718 4 850941730204 0 15625 = true := by
  decide +kernel

private theorem partL475k15h15_44 : entry false policyL475k15h15 15 15 41718 31541 4 877809699808 0 15625 = true := by
  decide +kernel

private theorem partL475k15h15_45 : entry false policyL475k15h15 15 15 31541 13983 4 923917639308 0 15625 = true := by
  decide +kernel

private theorem partL475k15h15_46 : entry false policyL475k15h15 15 15 13983 0 2 478000 0 15625 = true := by
  decide +kernel

private theorem partL475k15h15_47 : entry false policyL475k15h15 15 15 47771 43077 4 790401626846 15625 31250 = true := by
  decide +kernel

private theorem partL475k15h15_48 : entry false policyL475k15h15 15 15 43077 35239 4 810985599038 15625 31250 = true := by
  decide +kernel

private theorem partL475k15h15_49 : entry false policyL475k15h15 15 15 35239 21946 4 845887545312 15625 31250 = true := by
  decide +kernel

private theorem partL475k15h15_50 : entry false policyL475k15h15 15 15 21946 424 3 512814 15625 31250 = true := by
  decide +kernel

private theorem chainL475k15h15_51 : ChainAt false policyL475k15h15 15 15 424 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 424) < 15625)

private theorem chainL475k15h15_42 : ChainAt false policyL475k15h15 15 15 47771 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL475k15h15_43 (ChainAt.cons partL475k15h15_44 (ChainAt.cons partL475k15h15_45 (ChainAt.endAt partL475k15h15_46)))) (ChainAt.cons partL475k15h15_47 (ChainAt.cons partL475k15h15_48 (ChainAt.cons partL475k15h15_49 (ChainAt.cons partL475k15h15_50 (chainL475k15h15_51)))))

private theorem chainL475k15h15_41 : ChainAt false policyL475k15h15 15 15 49178 0 31250 :=
  ChainAt.cons partL475k15h15_41 (chainL475k15h15_42)

private theorem partL475k15h15_52 : entry false policyL475k15h15 15 15 60987 54745 5 4494926219 31250 62500 = true := by
  decide +kernel

private theorem partL475k15h15_53 : entry false policyL475k15h15 15 15 54745 49726 5 4494865611 31250 62500 = true := by
  decide +kernel

private theorem partL475k15h15_54 : entry false policyL475k15h15 15 15 49726 45984 5 4494813293 31250 62500 = true := by
  decide +kernel

private theorem partL475k15h15_55 : entry false policyL475k15h15 15 15 45984 42996 5 4494771747 31250 62500 = true := by
  decide +kernel

private theorem partL475k15h15_56 : entry false policyL475k15h15 15 15 42996 39909 4 732214 31250 62500 = true := by
  decide +kernel

private theorem partL475k15h15_57 : entry false policyL475k15h15 15 15 39909 33630 4 693960 31250 62500 = true := by
  decide +kernel

private theorem partL475k15h15_58 : entry false policyL475k15h15 15 15 33630 20944 4 607858 31250 62500 = true := by
  decide +kernel

private theorem partL475k15h15_59 : entry false policyL475k15h15 15 15 20944 0 3 365846 31250 62500 = true := by
  decide +kernel

private theorem chainL475k15h15_56 : ChainAt false policyL475k15h15 15 15 42996 31250 62500 :=
  ChainAt.cons partL475k15h15_56 (ChainAt.cons partL475k15h15_57 (ChainAt.cons partL475k15h15_58 (ChainAt.endAt partL475k15h15_59)))

private theorem chainL475k15h15_36 : ChainAt false policyL475k15h15 15 15 60987 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL475k15h15_37 (ChainAt.cons partL475k15h15_38 (ChainAt.cons partL475k15h15_39 (ChainAt.cons partL475k15h15_40 (chainL475k15h15_41))))) (ChainAt.cons partL475k15h15_52 (ChainAt.cons partL475k15h15_53 (ChainAt.cons partL475k15h15_54 (ChainAt.cons partL475k15h15_55 (chainL475k15h15_56)))))

private theorem chainL475k15h15_27 : ChainAt false policyL475k15h15 15 15 97232 0 62500 :=
  ChainAt.cons partL475k15h15_27 (ChainAt.cons partL475k15h15_28 (ChainAt.cons partL475k15h15_29 (ChainAt.cons partL475k15h15_30 (ChainAt.cons partL475k15h15_31 (ChainAt.cons partL475k15h15_32 (ChainAt.cons partL475k15h15_33 (ChainAt.cons partL475k15h15_34 (ChainAt.cons partL475k15h15_35 (chainL475k15h15_36)))))))))

private theorem partL475k15h15_60 : entry false policyL475k15h15 15 15 133618 114358 4 4451420341 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_61 : entry false policyL475k15h15 15 15 114358 98269 4 4653294547 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_62 : entry false policyL475k15h15 15 15 98269 86547 4 4673177713 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_63 : entry false policyL475k15h15 15 15 86547 77884 4 4673083555 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_64 : entry false policyL475k15h15 15 15 77884 72261 4 4675007469 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_65 : entry false policyL475k15h15 15 15 72261 67379 5 4674954311 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_66 : entry false policyL475k15h15 15 15 67379 63163 5 4674905189 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_67 : entry false policyL475k15h15 15 15 63163 59437 5 4694860115 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_68 : entry false policyL475k15h15 15 15 59437 56340 5 4694817789 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_69 : entry false policyL475k15h15 15 15 56340 52897 5 4694780501 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_70 : entry false policyL475k15h15 15 15 52897 49452 5 4694736341 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_71 : entry false policyL475k15h15 15 15 49452 45556 5 4694688643 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_72 : entry false policyL475k15h15 15 15 45556 41121 5 4694629187 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_73 : entry false policyL475k15h15 15 15 41121 33773 4 546608 62500 125000 = true := by
  decide +kernel

private theorem partL475k15h15_74 : entry false policyL475k15h15 15 15 33773 16357 4 366630 62500 125000 = true := by
  decide +kernel

private theorem chainL475k15h15_75 : ChainAt false policyL475k15h15 15 15 16357 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 16357) < 62500)

private theorem chainL475k15h15_63 : ChainAt false policyL475k15h15 15 15 86547 62500 125000 :=
  ChainAt.cons partL475k15h15_63 (ChainAt.cons partL475k15h15_64 (ChainAt.cons partL475k15h15_65 (ChainAt.cons partL475k15h15_66 (ChainAt.cons partL475k15h15_67 (ChainAt.cons partL475k15h15_68 (ChainAt.cons partL475k15h15_69 (ChainAt.cons partL475k15h15_70 (ChainAt.cons partL475k15h15_71 (ChainAt.cons partL475k15h15_72 (ChainAt.cons partL475k15h15_73 (ChainAt.cons partL475k15h15_74 (chainL475k15h15_75))))))))))))

private theorem chainL475k15h15_23 : ChainAt false policyL475k15h15 15 15 133618 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL475k15h15_24 (ChainAt.cons partL475k15h15_25 (ChainAt.cons partL475k15h15_26 (chainL475k15h15_27)))) (ChainAt.cons partL475k15h15_60 (ChainAt.cons partL475k15h15_61 (ChainAt.cons partL475k15h15_62 (chainL475k15h15_63))))

private theorem chainL475k15h15_13 : ChainAt false policyL475k15h15 15 15 176299 0 125000 :=
  ChainAt.cons partL475k15h15_13 (ChainAt.cons partL475k15h15_14 (ChainAt.cons partL475k15h15_15 (ChainAt.cons partL475k15h15_16 (ChainAt.cons partL475k15h15_17 (ChainAt.cons partL475k15h15_18 (ChainAt.cons partL475k15h15_19 (ChainAt.cons partL475k15h15_20 (ChainAt.cons partL475k15h15_21 (ChainAt.cons partL475k15h15_22 (chainL475k15h15_23))))))))))

private theorem partL475k15h15_76 : entry false policyL475k15h15 15 15 197672 180149 4 4851751579 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_77 : entry false policyL475k15h15 15 15 180149 165929 4 4651654243 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_78 : entry false policyL475k15h15 15 15 165929 154313 4 4651570135 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_79 : entry false policyL475k15h15 15 15 154313 143873 4 4651497193 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_80 : entry false policyL475k15h15 15 15 143873 128574 4 4651427757 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_81 : entry false policyL475k15h15 15 15 128574 114658 4 4651317803 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_82 : entry false policyL475k15h15 15 15 114658 103709 4 4853206969 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_83 : entry false policyL475k15h15 15 15 103709 93786 4 4853109469 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_84 : entry false policyL475k15h15 15 15 93786 83935 4 4875010259 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_85 : entry false policyL475k15h15 15 15 83935 74706 5 4874896633 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_86 : entry false policyL475k15h15 15 15 74706 62485 5 4874767613 125000 250000 = true := by
  decide +kernel

private theorem partL475k15h15_87 : entry false policyL475k15h15 15 15 62485 44668 5 4896509417 125000 250000 = true := by
  decide +kernel

private theorem chainL475k15h15_88 : ChainAt false policyL475k15h15 15 15 44668 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 44668) < 125000)

private theorem chainL475k15h15_78 : ChainAt false policyL475k15h15 15 15 165929 125000 250000 :=
  ChainAt.cons partL475k15h15_78 (ChainAt.cons partL475k15h15_79 (ChainAt.cons partL475k15h15_80 (ChainAt.cons partL475k15h15_81 (ChainAt.cons partL475k15h15_82 (ChainAt.cons partL475k15h15_83 (ChainAt.cons partL475k15h15_84 (ChainAt.cons partL475k15h15_85 (ChainAt.cons partL475k15h15_86 (ChainAt.cons partL475k15h15_87 (chainL475k15h15_88))))))))))

private theorem chainL475k15h15_10 : ChainAt false policyL475k15h15 15 15 197672 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL475k15h15_11 (ChainAt.cons partL475k15h15_12 (chainL475k15h15_13))) (ChainAt.cons partL475k15h15_76 (ChainAt.cons partL475k15h15_77 (chainL475k15h15_78)))

private theorem partL475k15h15_89 : entry false policyL475k15h15 15 15 242305 216776 3 1963385 250000 500000 = true := by
  decide +kernel

private theorem partL475k15h15_90 : entry false policyL475k15h15 15 15 216776 197992 3 5651821535 250000 500000 = true := by
  decide +kernel

private theorem partL475k15h15_91 : entry false policyL475k15h15 15 15 197992 186250 4 5251700997 250000 500000 = true := by
  decide +kernel

private theorem partL475k15h15_92 : entry false policyL475k15h15 15 15 186250 179805 4 5051619105 250000 500000 = true := by
  decide +kernel

private theorem partL475k15h15_93 : entry false policyL475k15h15 15 15 179805 168870 4 5051571599 250000 500000 = true := by
  decide +kernel

private theorem partL475k15h15_94 : entry false policyL475k15h15 15 15 168870 148949 4 4851485515 250000 500000 = true := by
  decide +kernel

private theorem partL475k15h15_95 : entry false policyL475k15h15 15 15 148949 132626 4 1300731 250000 500000 = true := by
  decide +kernel

private theorem partL475k15h15_96 : entry false policyL475k15h15 15 15 132626 112764 4 1114933 250000 500000 = true := by
  decide +kernel

private theorem partL475k15h15_97 : entry false policyL475k15h15 15 15 112764 87247 4 737863 250000 500000 = true := by
  decide +kernel

private theorem chainL475k15h15_98 : ChainAt false policyL475k15h15 15 15 87247 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 87247) < 250000)

private theorem chainL475k15h15_3 : ChainAt false policyL475k15h15 15 15 242305 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL475k15h15_4 (ChainAt.cons partL475k15h15_5 (ChainAt.cons partL475k15h15_6 (ChainAt.cons partL475k15h15_7 (ChainAt.cons partL475k15h15_8 (ChainAt.cons partL475k15h15_9 (chainL475k15h15_10))))))) (ChainAt.cons partL475k15h15_89 (ChainAt.cons partL475k15h15_90 (ChainAt.cons partL475k15h15_91 (ChainAt.cons partL475k15h15_92 (ChainAt.cons partL475k15h15_93 (ChainAt.cons partL475k15h15_94 (ChainAt.cons partL475k15h15_95 (ChainAt.cons partL475k15h15_96 (ChainAt.cons partL475k15h15_97 (chainL475k15h15_98))))))))))

private theorem partL475k15h15_99 : entry false policyL475k15h15 15 15 254000 222877 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL475k15h15_100 : entry false policyL475k15h15 15 15 222877 184072 4 1757353 500000 1000000 = true := by
  decide +kernel

private theorem chainL475k15h15_101 : ChainAt false policyL475k15h15 15 15 184072 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 184072) < 500000)

private theorem chainL475k15h15_0 : ChainAt false policyL475k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL475k15h15_1 (ChainAt.cons partL475k15h15_2 (chainL475k15h15_3))) (ChainAt.cons partL475k15h15_99 (ChainAt.cons partL475k15h15_100 (chainL475k15h15_101)))

private theorem coverL475k15h15 : Covers false policyL475k15h15 15 15 :=
  chainL475k15h15_0

theorem rangeL475k15h15 : Section 475 499 15 15 :=
  section_of (N:=475) (M:=499) (k:=15) (H:=15) (p:=11793) (u:=101772) (P:=32931) coverL475k15h15 tollL475k15h15 gainL475k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
