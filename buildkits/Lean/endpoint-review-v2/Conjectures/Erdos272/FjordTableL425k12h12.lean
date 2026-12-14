module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 425 to 449, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL425k12h12 : Mid.Policy := ⟨425, 449, 39, 12, 11005, 98692, false⟩

private theorem gainL425k12h12 : WorstPoint.Gram.checkGain true 11 24246 425 25 = true := by
  decide +kernel

private theorem tollL425k12h12 : WorstPoint.crestToll policyL425k12h12 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL425k12h12_1 : entry false policyL425k12h12 12 12 254000 242598 2 1999 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_2 : entry false policyL425k12h12 12 12 242598 240101 2 1975171 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_4 : entry false policyL425k12h12 12 12 240101 226859 2 1965007 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_5 : entry false policyL425k12h12 12 12 226859 221145 2 1910191 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_6 : entry false policyL425k12h12 12 12 221145 217991 2 1886045 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_8 : entry false policyL425k12h12 12 12 217991 204645 2 4849877431 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_9 : entry false policyL425k12h12 12 12 204645 192678 2 4849819359 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_10 : entry false policyL425k12h12 12 12 192678 180271 2 4849765655 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_11 : entry false policyL425k12h12 12 12 180271 170446 2 4849708183 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_12 : entry false policyL425k12h12 12 12 170446 162076 2 4649661055 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_13 : entry false policyL425k12h12 12 12 162076 155784 2 4449619797 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_14 : entry false policyL425k12h12 12 12 155784 150632 2 4249588029 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_15 : entry false policyL425k12h12 12 12 150632 146510 2 4249561703 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_16 : entry false policyL425k12h12 12 12 146510 144055 2 4249540315 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_17 : entry false policyL425k12h12 12 12 144055 142417 2 4249527433 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_19 : entry false policyL425k12h12 12 12 142417 130889 3 4049518577 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_20 : entry false policyL425k12h12 12 12 130889 120222 3 4049456193 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_21 : entry false policyL425k12h12 12 12 120222 107364 3 4049395971 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_22 : entry false policyL425k12h12 12 12 107364 93411 3 4051319709 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_23 : entry false policyL425k12h12 12 12 93411 81543 3 4051231581 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_24 : entry false policyL425k12h12 12 12 81543 72586 3 4071151301 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_25 : entry false policyL425k12h12 12 12 72586 65948 3 3871086543 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_26 : entry false policyL425k12h12 12 12 65948 61268 3 3871036085 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_27 : entry false policyL425k12h12 12 12 61268 58518 4 3870998967 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_28 : entry false policyL425k12h12 12 12 58518 55988 4 3870976491 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_29 : entry false policyL425k12h12 12 12 55988 53222 4 3870955343 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_30 : entry false policyL425k12h12 12 12 53222 50813 4 3870931667 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_31 : entry false policyL425k12h12 12 12 50813 48656 4 3872910543 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_32 : entry false policyL425k12h12 12 12 48656 47013 4 3872891199 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_33 : entry false policyL425k12h12 12 12 47013 45698 4 3872876173 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_34 : entry false policyL425k12h12 12 12 45698 44360 4 3872863957 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_35 : entry false policyL425k12h12 12 12 44360 43388 4 3872851347 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_37 : entry false policyL425k12h12 12 12 43388 36486 4 3872842065 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_38 : entry false policyL425k12h12 12 12 36486 30383 4 3892772947 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_39 : entry false policyL425k12h12 12 12 30383 25136 4 3892706123 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_40 : entry false policyL425k12h12 12 12 25136 20589 4 3692642867 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_41 : entry false policyL425k12h12 12 12 20589 16683 4 3692582649 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_42 : entry false policyL425k12h12 12 12 16683 13772 4 3692525345 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_43 : entry false policyL425k12h12 12 12 13772 6987 3 808001616475226 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_44 : entry false policyL425k12h12 12 12 6987 0 2 339354 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k12h12_41 : ChainAt false policyL425k12h12 12 12 20589 0 31250 :=
  ChainAt.cons partL425k12h12_41 (ChainAt.cons partL425k12h12_42 (ChainAt.cons partL425k12h12_43 (ChainAt.endAt partL425k12h12_44)))

private theorem partL425k12h12_45 : entry false policyL425k12h12 12 12 43388 36737 4 4072740987 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_46 : entry false policyL425k12h12 12 12 36737 31163 4 4092656143 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_47 : entry false policyL425k12h12 12 12 31163 25912 4 4092574101 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_48 : entry false policyL425k12h12 12 12 25912 18906 4 4094482081 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_49 : entry false policyL425k12h12 12 12 18906 7701 3 606001212305598 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k12h12_50 : ChainAt false policyL425k12h12 12 12 7701 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 7701) < 31250)

private theorem chainL425k12h12_49 : ChainAt false policyL425k12h12 12 12 18906 31250 62500 :=
  ChainAt.cons partL425k12h12_49 (chainL425k12h12_50)

private theorem chainL425k12h12_36 : ChainAt false policyL425k12h12 12 12 43388 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL425k12h12_37 (ChainAt.cons partL425k12h12_38 (ChainAt.cons partL425k12h12_39 (ChainAt.cons partL425k12h12_40 (chainL425k12h12_41))))) (ChainAt.cons partL425k12h12_45 (ChainAt.cons partL425k12h12_46 (ChainAt.cons partL425k12h12_47 (ChainAt.cons partL425k12h12_48 (chainL425k12h12_49)))))

private theorem chainL425k12h12_27 : ChainAt false policyL425k12h12 12 12 61268 0 62500 :=
  ChainAt.cons partL425k12h12_27 (ChainAt.cons partL425k12h12_28 (ChainAt.cons partL425k12h12_29 (ChainAt.cons partL425k12h12_30 (ChainAt.cons partL425k12h12_31 (ChainAt.cons partL425k12h12_32 (ChainAt.cons partL425k12h12_33 (ChainAt.cons partL425k12h12_34 (ChainAt.cons partL425k12h12_35 (chainL425k12h12_36)))))))))

private theorem partL425k12h12_51 : entry false policyL425k12h12 12 12 142417 129088 3 4249473763 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_52 : entry false policyL425k12h12 12 12 129088 112082 3 4249391641 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_53 : entry false policyL425k12h12 12 12 112082 96317 3 4251278339 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_54 : entry false policyL425k12h12 12 12 96317 83038 3 4251162209 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_55 : entry false policyL425k12h12 12 12 83038 73738 3 4451053273 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_56 : entry false policyL425k12h12 12 12 73738 66681 3 4270968199 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_57 : entry false policyL425k12h12 12 12 66681 61559 4 4270897503 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_58 : entry false policyL425k12h12 12 12 61559 56777 4 4472841983 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_59 : entry false policyL425k12h12 12 12 56777 50680 4 4472785671 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_60 : entry false policyL425k12h12 12 12 50680 43202 4 4472705881 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_61 : entry false policyL425k12h12 12 12 43202 33407 4 4474589291 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_62 : entry false policyL425k12h12 12 12 33407 18650 4 4294358209 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k12h12_63 : ChainAt false policyL425k12h12 12 12 18650 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 18650) < 62500)

private theorem chainL425k12h12_59 : ChainAt false policyL425k12h12 12 12 56777 62500 125000 :=
  ChainAt.cons partL425k12h12_59 (ChainAt.cons partL425k12h12_60 (ChainAt.cons partL425k12h12_61 (ChainAt.cons partL425k12h12_62 (chainL425k12h12_63))))

private theorem chainL425k12h12_18 : ChainAt false policyL425k12h12 12 12 142417 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL425k12h12_19 (ChainAt.cons partL425k12h12_20 (ChainAt.cons partL425k12h12_21 (ChainAt.cons partL425k12h12_22 (ChainAt.cons partL425k12h12_23 (ChainAt.cons partL425k12h12_24 (ChainAt.cons partL425k12h12_25 (ChainAt.cons partL425k12h12_26 (chainL425k12h12_27))))))))) (ChainAt.cons partL425k12h12_51 (ChainAt.cons partL425k12h12_52 (ChainAt.cons partL425k12h12_53 (ChainAt.cons partL425k12h12_54 (ChainAt.cons partL425k12h12_55 (ChainAt.cons partL425k12h12_56 (ChainAt.cons partL425k12h12_57 (ChainAt.cons partL425k12h12_58 (chainL425k12h12_59)))))))))

private theorem chainL425k12h12_13 : ChainAt false policyL425k12h12 12 12 162076 0 125000 :=
  ChainAt.cons partL425k12h12_13 (ChainAt.cons partL425k12h12_14 (ChainAt.cons partL425k12h12_15 (ChainAt.cons partL425k12h12_16 (ChainAt.cons partL425k12h12_17 (chainL425k12h12_18)))))

private theorem partL425k12h12_64 : entry false policyL425k12h12 12 12 217991 205528 2 4849856833 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_65 : entry false policyL425k12h12 12 12 205528 192939 2 4849793131 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_66 : entry false policyL425k12h12 12 12 192939 181289 2 4849725975 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_67 : entry false policyL425k12h12 12 12 181289 169854 2 4849660965 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_68 : entry false policyL425k12h12 12 12 169854 161252 2 4649593877 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_69 : entry false policyL425k12h12 12 12 161252 153611 2 4449541063 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_70 : entry false policyL425k12h12 12 12 153611 145674 3 4449492445 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_71 : entry false policyL425k12h12 12 12 145674 133986 3 4449439825 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_72 : entry false policyL425k12h12 12 12 133986 121281 3 4451357757 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_73 : entry false policyL425k12h12 12 12 121281 109281 3 4451260949 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_74 : entry false policyL425k12h12 12 12 109281 99269 3 4651160205 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_75 : entry false policyL425k12h12 12 12 99269 88469 3 4651066377 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_76 : entry false policyL425k12h12 12 12 88469 77742 3 4652951033 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_77 : entry false policyL425k12h12 12 12 77742 66112 4 4672813183 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_78 : entry false policyL425k12h12 12 12 66112 47758 4 4874606707 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k12h12_79 : ChainAt false policyL425k12h12 12 12 47758 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 47758) < 125000)

private theorem chainL425k12h12_69 : ChainAt false policyL425k12h12 12 12 161252 125000 250000 :=
  ChainAt.cons partL425k12h12_69 (ChainAt.cons partL425k12h12_70 (ChainAt.cons partL425k12h12_71 (ChainAt.cons partL425k12h12_72 (ChainAt.cons partL425k12h12_73 (ChainAt.cons partL425k12h12_74 (ChainAt.cons partL425k12h12_75 (ChainAt.cons partL425k12h12_76 (ChainAt.cons partL425k12h12_77 (ChainAt.cons partL425k12h12_78 (chainL425k12h12_79))))))))))

private theorem chainL425k12h12_7 : ChainAt false policyL425k12h12 12 12 217991 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL425k12h12_8 (ChainAt.cons partL425k12h12_9 (ChainAt.cons partL425k12h12_10 (ChainAt.cons partL425k12h12_11 (ChainAt.cons partL425k12h12_12 (chainL425k12h12_13)))))) (ChainAt.cons partL425k12h12_64 (ChainAt.cons partL425k12h12_65 (ChainAt.cons partL425k12h12_66 (ChainAt.cons partL425k12h12_67 (ChainAt.cons partL425k12h12_68 (chainL425k12h12_69))))))

private theorem partL425k12h12_80 : entry false policyL425k12h12 12 12 240101 216441 2 1951245 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_81 : entry false policyL425k12h12 12 12 216441 211274 3 1813839 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_82 : entry false policyL425k12h12 12 12 211274 209982 3 1781867 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_84 : entry false policyL425k12h12 12 12 209982 195853 2 4849778595 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_85 : entry false policyL425k12h12 12 12 195853 182864 2 4849686135 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_86 : entry false policyL425k12h12 12 12 182864 169057 2 4849594205 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_87 : entry false policyL425k12h12 12 12 169057 149933 3 4649486845 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_88 : entry false policyL425k12h12 12 12 149933 129939 3 4651315213 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_89 : entry false policyL425k12h12 12 12 129939 104118 3 4851083459 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k12h12_90 : ChainAt false policyL425k12h12 12 12 104118 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 104118) < 250000)

private theorem chainL425k12h12_89 : ChainAt false policyL425k12h12 12 12 129939 250000 375000 :=
  ChainAt.cons partL425k12h12_89 (chainL425k12h12_90)

private theorem partL425k12h12_91 : entry false policyL425k12h12 12 12 209982 192828 3 1715321 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_92 : entry false policyL425k12h12 12 12 192828 168866 3 4849564677 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_93 : entry false policyL425k12h12 12 12 168866 147142 3 1269157 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k12h12_94 : ChainAt false policyL425k12h12 12 12 147142 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 147142) < 375000)

private theorem chainL425k12h12_83 : ChainAt false policyL425k12h12 12 12 209982 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL425k12h12_84 (ChainAt.cons partL425k12h12_85 (ChainAt.cons partL425k12h12_86 (ChainAt.cons partL425k12h12_87 (ChainAt.cons partL425k12h12_88 (chainL425k12h12_89)))))) (ChainAt.cons partL425k12h12_91 (ChainAt.cons partL425k12h12_92 (ChainAt.cons partL425k12h12_93 (chainL425k12h12_94))))

private theorem chainL425k12h12_3 : ChainAt false policyL425k12h12 12 12 240101 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL425k12h12_4 (ChainAt.cons partL425k12h12_5 (ChainAt.cons partL425k12h12_6 (chainL425k12h12_7)))) (ChainAt.cons partL425k12h12_80 (ChainAt.cons partL425k12h12_81 (ChainAt.cons partL425k12h12_82 (chainL425k12h12_83))))

private theorem partL425k12h12_95 : entry false policyL425k12h12 12 12 254000 222124 2 1999 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_96 : entry false policyL425k12h12 12 12 222124 192602 3 1749303 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k12h12_97 : entry false policyL425k12h12 12 12 192602 155520 3 1290715 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k12h12_98 : ChainAt false policyL425k12h12 12 12 155520 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 155520) < 500000)

private theorem chainL425k12h12_0 : ChainAt false policyL425k12h12 12 12 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL425k12h12_1 (ChainAt.cons partL425k12h12_2 (chainL425k12h12_3))) (ChainAt.cons partL425k12h12_95 (ChainAt.cons partL425k12h12_96 (ChainAt.cons partL425k12h12_97 (chainL425k12h12_98))))

private theorem coverL425k12h12 : Covers false policyL425k12h12 12 12 :=
  chainL425k12h12_0

theorem rangeL425k12h12 : Section 425 449 12 12 :=
  section_of (N:=425) (M:=449) (k:=12) (H:=12) (p:=11005) (u:=98692) (P:=24246) coverL425k12h12 tollL425k12h12 gainL425k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
