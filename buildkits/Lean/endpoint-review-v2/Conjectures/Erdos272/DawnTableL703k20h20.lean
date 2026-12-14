module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 703 to 714, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL703k20h20 : Mid.Policy := ⟨703, 714, 8, 5, 9641, 102751, false⟩

private theorem gainL703k20h20 : WorstPoint.Gram.checkGain true 19 49291 703 12 = true := by
  decide +kernel

private theorem tollL703k20h20 : WorstPoint.hitToll policyL703k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL703k20h20_0 : entry false policyL703k20h20 20 20 254000 147489 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_1 : entry false policyL703k20h20 20 20 147489 130525 5 1539373 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_2 : entry false policyL703k20h20 20 20 130525 123353 5 1448331 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_3 : entry false policyL703k20h20 20 20 123353 114829 5 1408067 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_4 : entry false policyL703k20h20 20 20 114829 108244 5 1358659 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_5 : entry false policyL703k20h20 20 20 108244 104072 5 1319221 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_6 : entry false policyL703k20h20 20 20 104072 101579 5 1293609 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_7 : entry false policyL703k20h20 20 20 101579 100042 5 1278061 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_8 : entry false policyL703k20h20 20 20 100042 99184 5 1268379 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_9 : entry false policyL703k20h20 20 20 99184 98583 5 1262941 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_10 : entry false policyL703k20h20 20 20 98583 98271 5 1259119 0 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_12 : entry false policyL703k20h20 20 20 98271 92724 5 1257131 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_13 : entry false policyL703k20h20 20 20 92724 89981 5 1221227 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_14 : entry false policyL703k20h20 20 20 89981 87711 5 1203074 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_15 : entry false policyL703k20h20 20 20 87711 84798 5 1187842 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_16 : entry false policyL703k20h20 20 20 84798 80975 5 1168004 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_17 : entry false policyL703k20h20 20 20 80975 76176 5 1141446 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_18 : entry false policyL703k20h20 20 20 76176 69648 5 1107202 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_19 : entry false policyL703k20h20 20 20 69648 61031 5 1058838 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_20 : entry false policyL703k20h20 20 20 61031 49458 5 991380 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_21 : entry false policyL703k20h20 20 20 49458 32684 4 892768 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_22 : entry false policyL703k20h20 20 20 32684 2836 4 726350 0 110476 = true := by
  decide +kernel

private theorem partL703k20h20_23 : entry false policyL703k20h20 20 20 2836 0 2 216218 0 110476 = true := by
  decide +kernel

private theorem chainL703k20h20_13 : ChainAt false policyL703k20h20 20 20 92724 0 110476 :=
  ChainAt.cons partL703k20h20_13 (ChainAt.cons partL703k20h20_14 (ChainAt.cons partL703k20h20_15 (ChainAt.cons partL703k20h20_16 (ChainAt.cons partL703k20h20_17 (ChainAt.cons partL703k20h20_18 (ChainAt.cons partL703k20h20_19 (ChainAt.cons partL703k20h20_20 (ChainAt.cons partL703k20h20_21 (ChainAt.cons partL703k20h20_22 (ChainAt.endAt partL703k20h20_23))))))))))

private theorem partL703k20h20_24 : entry false policyL703k20h20 20 20 98271 97171 5 1257131 110476 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_25 : entry false policyL703k20h20 20 20 97171 96508 5 1250093 110476 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_26 : entry false policyL703k20h20 20 20 96508 96141 5 1245831 110476 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_28 : entry false policyL703k20h20 20 20 96141 93352 5 1243467 110476 162990 = true := by
  decide +kernel

private theorem partL703k20h20_29 : entry false policyL703k20h20 20 20 93352 91647 5 1225345 110476 162990 = true := by
  decide +kernel

private theorem partL703k20h20_30 : entry false policyL703k20h20 20 20 91647 90873 5 1214133 110476 162990 = true := by
  decide +kernel

private theorem partL703k20h20_31 : entry false policyL703k20h20 20 20 90873 90522 5 1209007 110476 162990 = true := by
  decide +kernel

private theorem partL703k20h20_33 : entry false policyL703k20h20 20 20 90522 88717 5 1206676 110476 136733 = true := by
  decide +kernel

private theorem partL703k20h20_34 : entry false policyL703k20h20 20 20 88717 86414 5 1194616 110476 136733 = true := by
  decide +kernel

private theorem partL703k20h20_35 : entry false policyL703k20h20 20 20 86414 83414 5 1179052 110476 136733 = true := by
  decide +kernel

private theorem partL703k20h20_36 : entry false policyL703k20h20 20 20 83414 79515 5 1158460 110476 136733 = true := by
  decide +kernel

private theorem partL703k20h20_37 : entry false policyL703k20h20 20 20 79515 74367 5 1131138 110476 136733 = true := by
  decide +kernel

private theorem partL703k20h20_38 : entry false policyL703k20h20 20 20 74367 67098 5 1094014 110476 136733 = true := by
  decide +kernel

private theorem partL703k20h20_39 : entry false policyL703k20h20 20 20 67098 56851 5 1039332 110476 136733 = true := by
  decide +kernel

private theorem partL703k20h20_40 : entry false policyL703k20h20 20 20 56851 39406 5 956938 110476 136733 = true := by
  decide +kernel

private theorem chainL703k20h20_41 : ChainAt false policyL703k20h20 20 20 39406 110476 136733 :=
  ChainAt.close (by decide +kernel : min 136733 (Maple.exteriorCost 39406) < 110476)

private theorem chainL703k20h20_39 : ChainAt false policyL703k20h20 20 20 67098 110476 136733 :=
  ChainAt.cons partL703k20h20_39 (ChainAt.cons partL703k20h20_40 (chainL703k20h20_41))

private theorem partL703k20h20_42 : entry false policyL703k20h20 20 20 90522 89449 5 1206677 136733 162990 = true := by
  decide +kernel

private theorem partL703k20h20_43 : entry false policyL703k20h20 20 20 89449 88331 5 1199522 136733 162990 = true := by
  decide +kernel

private theorem partL703k20h20_44 : entry false policyL703k20h20 20 20 88331 86818 5 1192022 136733 162990 = true := by
  decide +kernel

private theorem partL703k20h20_45 : entry false policyL703k20h20 20 20 86818 84863 5 1181796 136733 162990 = true := by
  decide +kernel

private theorem partL703k20h20_46 : entry false policyL703k20h20 20 20 84863 82219 5 1168452 136733 162990 = true := by
  decide +kernel

private theorem partL703k20h20_47 : entry false policyL703k20h20 20 20 82219 78781 5 1150156 136733 162990 = true := by
  decide +kernel

private theorem partL703k20h20_48 : entry false policyL703k20h20 20 20 78781 74081 5 1125920 136733 162990 = true := by
  decide +kernel

private theorem partL703k20h20_49 : entry false policyL703k20h20 20 20 74081 66836 5 1091914 136733 162990 = true := by
  decide +kernel

private theorem partL703k20h20_50 : entry false policyL703k20h20 20 20 66836 53978 5 1037308 136733 162990 = true := by
  decide +kernel

private theorem chainL703k20h20_51 : ChainAt false policyL703k20h20 20 20 53978 136733 162990 :=
  ChainAt.close (by decide +kernel : min 162990 (Maple.exteriorCost 53978) < 136733)

private theorem chainL703k20h20_48 : ChainAt false policyL703k20h20 20 20 78781 136733 162990 :=
  ChainAt.cons partL703k20h20_48 (ChainAt.cons partL703k20h20_49 (ChainAt.cons partL703k20h20_50 (chainL703k20h20_51)))

private theorem chainL703k20h20_32 : ChainAt false policyL703k20h20 20 20 90522 110476 162990 :=
  ChainAt.split (mid:=136733) (ChainAt.cons partL703k20h20_33 (ChainAt.cons partL703k20h20_34 (ChainAt.cons partL703k20h20_35 (ChainAt.cons partL703k20h20_36 (ChainAt.cons partL703k20h20_37 (ChainAt.cons partL703k20h20_38 (chainL703k20h20_39))))))) (ChainAt.cons partL703k20h20_42 (ChainAt.cons partL703k20h20_43 (ChainAt.cons partL703k20h20_44 (ChainAt.cons partL703k20h20_45 (ChainAt.cons partL703k20h20_46 (ChainAt.cons partL703k20h20_47 (chainL703k20h20_48)))))))

private theorem partL703k20h20_52 : entry false policyL703k20h20 20 20 96141 94301 5 1243467 162990 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_53 : entry false policyL703k20h20 20 20 94301 93047 5 1231541 162990 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_54 : entry false policyL703k20h20 20 20 93047 91802 5 1223347 162990 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_55 : entry false policyL703k20h20 20 20 91802 91002 5 1215155 162990 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_56 : entry false policyL703k20h20 20 20 91002 90430 5 1209863 162990 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_57 : entry false policyL703k20h20 20 20 90430 90013 5 1206065 162990 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_58 : entry false policyL703k20h20 20 20 90013 89630 5 1203289 162990 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_59 : entry false policyL703k20h20 20 20 89630 89347 5 1200733 162990 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_61 : entry false policyL703k20h20 20 20 89347 87933 5 1198840 162990 180680 = true := by
  decide +kernel

private theorem partL703k20h20_62 : entry false policyL703k20h20 20 20 87933 85933 5 1189340 162990 180680 = true := by
  decide +kernel

private theorem partL703k20h20_63 : entry false policyL703k20h20 20 20 85933 83248 5 1175774 162990 180680 = true := by
  decide +kernel

private theorem partL703k20h20_64 : entry false policyL703k20h20 20 20 83248 79302 5 1157310 162990 180680 = true := by
  decide +kernel

private theorem partL703k20h20_65 : entry false policyL703k20h20 20 20 79302 72732 5 1129626 162990 180680 = true := by
  decide +kernel

private theorem chainL703k20h20_66 : ChainAt false policyL703k20h20 20 20 72732 162990 180680 :=
  ChainAt.close (by decide +kernel : min 180680 (Maple.exteriorCost 72732) < 162990)

private theorem chainL703k20h20_63 : ChainAt false policyL703k20h20 20 20 85933 162990 180680 :=
  ChainAt.cons partL703k20h20_63 (ChainAt.cons partL703k20h20_64 (ChainAt.cons partL703k20h20_65 (chainL703k20h20_66)))

private theorem partL703k20h20_67 : entry false policyL703k20h20 20 20 89347 87268 5 1198841 180680 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_68 : entry false policyL703k20h20 20 20 87268 83949 5 1184848 180680 1000000 = true := by
  decide +kernel

private theorem partL703k20h20_69 : entry false policyL703k20h20 20 20 83949 78013 5 1162160 180680 1000000 = true := by
  decide +kernel

private theorem chainL703k20h20_70 : ChainAt false policyL703k20h20 20 20 78013 180680 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 78013) < 180680)

private theorem chainL703k20h20_69 : ChainAt false policyL703k20h20 20 20 83949 180680 1000000 :=
  ChainAt.cons partL703k20h20_69 (chainL703k20h20_70)

private theorem chainL703k20h20_60 : ChainAt false policyL703k20h20 20 20 89347 162990 1000000 :=
  ChainAt.split (mid:=180680) (ChainAt.cons partL703k20h20_61 (ChainAt.cons partL703k20h20_62 (chainL703k20h20_63))) (ChainAt.cons partL703k20h20_67 (ChainAt.cons partL703k20h20_68 (chainL703k20h20_69)))

private theorem chainL703k20h20_27 : ChainAt false policyL703k20h20 20 20 96141 110476 1000000 :=
  ChainAt.split (mid:=162990) (ChainAt.cons partL703k20h20_28 (ChainAt.cons partL703k20h20_29 (ChainAt.cons partL703k20h20_30 (ChainAt.cons partL703k20h20_31 (chainL703k20h20_32))))) (ChainAt.cons partL703k20h20_52 (ChainAt.cons partL703k20h20_53 (ChainAt.cons partL703k20h20_54 (ChainAt.cons partL703k20h20_55 (ChainAt.cons partL703k20h20_56 (ChainAt.cons partL703k20h20_57 (ChainAt.cons partL703k20h20_58 (ChainAt.cons partL703k20h20_59 (chainL703k20h20_60)))))))))

private theorem chainL703k20h20_25 : ChainAt false policyL703k20h20 20 20 97171 110476 1000000 :=
  ChainAt.cons partL703k20h20_25 (ChainAt.cons partL703k20h20_26 (chainL703k20h20_27))

private theorem chainL703k20h20_11 : ChainAt false policyL703k20h20 20 20 98271 0 1000000 :=
  ChainAt.split (mid:=110476) (ChainAt.cons partL703k20h20_12 (chainL703k20h20_13)) (ChainAt.cons partL703k20h20_24 (chainL703k20h20_25))

private theorem coverL703k20h20 : Covers false policyL703k20h20 20 20 :=
  ChainAt.cons partL703k20h20_0 (ChainAt.cons partL703k20h20_1 (ChainAt.cons partL703k20h20_2 (ChainAt.cons partL703k20h20_3 (ChainAt.cons partL703k20h20_4 (ChainAt.cons partL703k20h20_5 (ChainAt.cons partL703k20h20_6 (ChainAt.cons partL703k20h20_7 (ChainAt.cons partL703k20h20_8 (ChainAt.cons partL703k20h20_9 (ChainAt.cons partL703k20h20_10 (chainL703k20h20_11)))))))))))

theorem rangeL703k20h20 : Section 703 714 20 20 :=
  section_of (p:=9641) (u:=102751) (P:=49291) coverL703k20h20 tollL703k20h20 gainL703k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
