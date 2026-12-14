module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 604 to 631, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS604k19h19 : Mid.Policy := ⟨604, 631, 8, 5, 11014, 102996, false⟩

private theorem gainS604k19h19 : WorstPoint.Gram.checkGain true 19 48099 604 28 = true := by
  decide +kernel

private theorem tollS604k19h19 : WorstPoint.crestToll policyS604k19h19 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS604k19h19_0 : entry true policyS604k19h19 19 19 254000 169060 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_1 : entry true policyS604k19h19 19 19 169060 155135 5 1648189 0 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_2 : entry true policyS604k19h19 19 19 155135 148127 5 1578999 0 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_3 : entry true policyS604k19h19 19 19 148127 144394 5 1543003 0 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_4 : entry true policyS604k19h19 19 19 144394 142356 5 1523481 0 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_5 : entry true policyS604k19h19 19 19 142356 141300 5 1512715 0 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_6 : entry true policyS604k19h19 19 19 141300 140756 5 1507107 0 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_7 : entry true policyS604k19h19 19 19 140756 140472 5 1504211 0 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_9 : entry true policyS604k19h19 19 19 140472 131180 5 1502695 0 169050 = true := by
  decide +kernel

private theorem partS604k19h19_10 : entry true policyS604k19h19 19 19 131180 127467 5 1452263 0 169050 = true := by
  decide +kernel

private theorem partS604k19h19_11 : entry true policyS604k19h19 19 19 127467 125999 5 1431613 0 169050 = true := by
  decide +kernel

private theorem partS604k19h19_12 : entry true policyS604k19h19 19 19 125999 125423 5 1423365 0 169050 = true := by
  decide +kernel

private theorem partS604k19h19_14 : entry true policyS604k19h19 19 19 125423 118437 5 1420117 0 84525 = true := by
  decide +kernel

private theorem partS604k19h19_15 : entry true policyS604k19h19 19 19 118437 107974 5 532685912782 0 84525 = true := by
  decide +kernel

private theorem partS604k19h19_16 : entry true policyS604k19h19 19 19 107974 95330 5 572275890160 0 84525 = true := by
  decide +kernel

private theorem partS604k19h19_17 : entry true policyS604k19h19 19 19 95330 80834 5 621143859676 0 84525 = true := by
  decide +kernel

private theorem partS604k19h19_18 : entry true policyS604k19h19 19 19 80834 64673 5 678645819408 0 84525 = true := by
  decide +kernel

private theorem partS604k19h19_19 : entry true policyS604k19h19 19 19 64673 45313 5 1020746 0 84525 = true := by
  decide +kernel

private theorem partS604k19h19_20 : entry true policyS604k19h19 19 19 45313 19060 5 854986 0 84525 = true := by
  decide +kernel

private theorem partS604k19h19_21 : entry true policyS604k19h19 19 19 19060 0 2 555742 0 84525 = true := by
  decide +kernel

private theorem partS604k19h19_22 : entry true policyS604k19h19 19 19 125423 117095 5 1338387 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_23 : entry true policyS604k19h19 19 19 117095 112521 5 1279765 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_24 : entry true policyS604k19h19 19 19 112521 107441 5 246043492248 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_25 : entry true policyS604k19h19 19 19 107441 101698 5 264635472296 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_26 : entry true policyS604k19h19 19 19 101698 95228 5 285845448126 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_27 : entry true policyS604k19h19 19 19 95228 87556 5 1108524 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_28 : entry true policyS604k19h19 19 19 87556 77813 5 1040474 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_29 : entry true policyS604k19h19 19 19 77813 64986 5 945468 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_30 : entry true policyS604k19h19 19 19 64986 45481 5 798782 84525 169050 = true := by
  decide +kernel

private theorem partS604k19h19_31 : entry true policyS604k19h19 19 19 45481 11244 5 505712961246 84525 169050 = true := by
  decide +kernel

private theorem chainS604k19h19_32 : ChainAt true policyS604k19h19 19 19 11244 84525 169050 :=
  ChainAt.close (by decide +kernel : min 169050 (Maple.exteriorCost 11244) < 84525)

private theorem chainS604k19h19_13 : ChainAt true policyS604k19h19 19 19 125423 0 169050 :=
  ChainAt.split (mid:=84525) (ChainAt.cons partS604k19h19_14 (ChainAt.cons partS604k19h19_15 (ChainAt.cons partS604k19h19_16 (ChainAt.cons partS604k19h19_17 (ChainAt.cons partS604k19h19_18 (ChainAt.cons partS604k19h19_19 (ChainAt.cons partS604k19h19_20 (ChainAt.endAt partS604k19h19_21)))))))) (ChainAt.cons partS604k19h19_22 (ChainAt.cons partS604k19h19_23 (ChainAt.cons partS604k19h19_24 (ChainAt.cons partS604k19h19_25 (ChainAt.cons partS604k19h19_26 (ChainAt.cons partS604k19h19_27 (ChainAt.cons partS604k19h19_28 (ChainAt.cons partS604k19h19_29 (ChainAt.cons partS604k19h19_30 (ChainAt.cons partS604k19h19_31 (chainS604k19h19_32)))))))))))

private theorem partS604k19h19_33 : entry true policyS604k19h19 19 19 140472 130593 5 1346333 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_34 : entry true policyS604k19h19 19 19 130593 123361 5 1264325 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_35 : entry true policyS604k19h19 19 19 123361 118143 5 1199335 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_36 : entry true policyS604k19h19 19 19 118143 114014 5 1149201 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_37 : entry true policyS604k19h19 19 19 114014 110907 5 1107207 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_38 : entry true policyS604k19h19 19 19 110907 108313 5 1074021 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_39 : entry true policyS604k19h19 19 19 108313 103794 5 1045116 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_40 : entry true policyS604k19h19 19 19 103794 97051 5 991700 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_41 : entry true policyS604k19h19 19 19 97051 86879 5 902616 169050 1000000 = true := by
  decide +kernel

private theorem partS604k19h19_42 : entry true policyS604k19h19 19 19 86879 69215 5 39452770904 169050 1000000 = true := by
  decide +kernel

private theorem chainS604k19h19_43 : ChainAt true policyS604k19h19 19 19 69215 169050 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 69215) < 169050)

private theorem chainS604k19h19_37 : ChainAt true policyS604k19h19 19 19 114014 169050 1000000 :=
  ChainAt.cons partS604k19h19_37 (ChainAt.cons partS604k19h19_38 (ChainAt.cons partS604k19h19_39 (ChainAt.cons partS604k19h19_40 (ChainAt.cons partS604k19h19_41 (ChainAt.cons partS604k19h19_42 (chainS604k19h19_43))))))

private theorem chainS604k19h19_8 : ChainAt true policyS604k19h19 19 19 140472 0 1000000 :=
  ChainAt.split (mid:=169050) (ChainAt.cons partS604k19h19_9 (ChainAt.cons partS604k19h19_10 (ChainAt.cons partS604k19h19_11 (ChainAt.cons partS604k19h19_12 (chainS604k19h19_13))))) (ChainAt.cons partS604k19h19_33 (ChainAt.cons partS604k19h19_34 (ChainAt.cons partS604k19h19_35 (ChainAt.cons partS604k19h19_36 (chainS604k19h19_37)))))

private theorem coverS604k19h19 : Covers true policyS604k19h19 19 19 :=
  ChainAt.cons partS604k19h19_0 (ChainAt.cons partS604k19h19_1 (ChainAt.cons partS604k19h19_2 (ChainAt.cons partS604k19h19_3 (ChainAt.cons partS604k19h19_4 (ChainAt.cons partS604k19h19_5 (ChainAt.cons partS604k19h19_6 (ChainAt.cons partS604k19h19_7 (chainS604k19h19_8))))))))

theorem rangeS604k19h19 : Section true 604 631 19 19 :=
  section_of (p:=11014) (u:=102996) (P:=48099) coverS604k19h19 tollS604k19h19 gainS604k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
