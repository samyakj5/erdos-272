module

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 400 to 424, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL400k19h19 : Mid.Policy := ⟨400, 424, 39, 19, 16240, 110663, false⟩

private theorem gainL400k19h19 : WorstPoint.Gram.checkGain true 18 43280 400 25 = true := by
  decide +kernel

private theorem tollL400k19h19 : WorstPoint.crestToll policyL400k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL400k19h19_1 : entry false policyL400k19h19 19 19 254000 241711 5 8994017988008994 0 500000 = true := by
  decide +kernel

private theorem partL400k19h19_2 : entry false policyL400k19h19 19 19 241711 239864 5 8992017985980558 0 500000 = true := by
  decide +kernel

private theorem partL400k19h19_5 : entry false policyL400k19h19 19 19 239864 234988 5 19276075620020380 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_6 : entry false policyL400k19h19 19 19 234988 229635 5 18798089540014764 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_7 : entry false policyL400k19h19 19 19 229635 223802 5 18272104918008454 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_8 : entry false policyL400k19h19 19 19 223802 212963 5 17700121796001404 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_9 : entry false policyL400k19h19 19 19 212963 201642 5 16634153491987774 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_10 : entry false policyL400k19h19 19 19 201642 189609 5 15630187301972854 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_11 : entry false policyL400k19h19 19 19 189609 175703 5 14594223869956040 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_12 : entry false policyL400k19h19 19 19 175703 158731 5 13402266907935182 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_13 : entry false policyL400k19h19 19 19 158731 137705 4 13252378689964080 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_14 : entry false policyL400k19h19 19 19 137705 113003 4 11234448507926618 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_15 : entry false policyL400k19h19 19 19 113003 79669 5 8070472599814166 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_16 : entry false policyL400k19h19 19 19 79669 42899 5 4928009857138956 0 125000 = true := by
  decide +kernel

private theorem partL400k19h19_17 : entry false policyL400k19h19 19 19 42899 0 4 1502003004834986 0 125000 = true := by
  decide +kernel

private theorem chainL400k19h19_13 : ChainAt false policyL400k19h19 19 19 158731 0 125000 :=
  ChainAt.cons partL400k19h19_13 (ChainAt.cons partL400k19h19_14 (ChainAt.cons partL400k19h19_15 (ChainAt.cons partL400k19h19_16 (ChainAt.endAt partL400k19h19_17))))

private theorem partL400k19h19_18 : entry false policyL400k19h19 19 19 239864 230219 5 16656033313974690 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_19 : entry false policyL400k19h19 19 19 230219 221081 5 15746031493927854 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_20 : entry false policyL400k19h19 19 19 221081 206762 5 14874029749882264 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_21 : entry false policyL400k19h19 19 19 206762 192005 5 13564027129808270 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_22 : entry false policyL400k19h19 19 19 192005 176773 5 12340024681728362 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_23 : entry false policyL400k19h19 19 19 176773 156767 5 11076022153641166 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_24 : entry false policyL400k19h19 19 19 156767 134582 5 9410018821517716 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_25 : entry false policyL400k19h19 19 19 134582 106000 5 7558015117365198 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_26 : entry false policyL400k19h19 19 19 106000 72088 5 4710009421130630 125000 250000 = true := by
  decide +kernel

private theorem partL400k19h19_27 : entry false policyL400k19h19 19 19 72088 24829 5 3132006264722792 125000 250000 = true := by
  decide +kernel

private theorem chainL400k19h19_28 : ChainAt false policyL400k19h19 19 19 24829 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 24829) < 125000)

private theorem chainL400k19h19_26 : ChainAt false policyL400k19h19 19 19 106000 125000 250000 :=
  ChainAt.cons partL400k19h19_26 (ChainAt.cons partL400k19h19_27 (chainL400k19h19_28))

private theorem chainL400k19h19_4 : ChainAt false policyL400k19h19 19 19 239864 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL400k19h19_5 (ChainAt.cons partL400k19h19_6 (ChainAt.cons partL400k19h19_7 (ChainAt.cons partL400k19h19_8 (ChainAt.cons partL400k19h19_9 (ChainAt.cons partL400k19h19_10 (ChainAt.cons partL400k19h19_11 (ChainAt.cons partL400k19h19_12 (chainL400k19h19_13))))))))) (ChainAt.cons partL400k19h19_18 (ChainAt.cons partL400k19h19_19 (ChainAt.cons partL400k19h19_20 (ChainAt.cons partL400k19h19_21 (ChainAt.cons partL400k19h19_22 (ChainAt.cons partL400k19h19_23 (ChainAt.cons partL400k19h19_24 (ChainAt.cons partL400k19h19_25 (chainL400k19h19_26)))))))))

private theorem partL400k19h19_29 : entry false policyL400k19h19 19 19 239864 217246 5 8992017985958924 250000 500000 = true := by
  decide +kernel

private theorem partL400k19h19_30 : entry false policyL400k19h19 19 19 217246 205150 5 8994017989827744 250000 500000 = true := by
  decide +kernel

private theorem partL400k19h19_31 : entry false policyL400k19h19 19 19 205150 197230 5 8288016577751190 250000 500000 = true := by
  decide +kernel

private theorem partL400k19h19_32 : entry false policyL400k19h19 19 19 197230 188168 5 7760015521698374 250000 500000 = true := by
  decide +kernel

private theorem partL400k19h19_33 : entry false policyL400k19h19 19 19 188168 180793 5 7158014317634962 250000 500000 = true := by
  decide +kernel

private theorem partL400k19h19_34 : entry false policyL400k19h19 19 19 180793 168374 5 7096014193581062 250000 500000 = true := by
  decide +kernel

private theorem partL400k19h19_35 : entry false policyL400k19h19 19 19 168374 146419 5 6926013853483516 250000 500000 = true := by
  decide +kernel

private theorem partL400k19h19_36 : entry false policyL400k19h19 19 19 146419 115558 5 6274012549281148 250000 500000 = true := by
  decide +kernel

private theorem partL400k19h19_37 : entry false policyL400k19h19 19 19 115558 66855 5 4706009412824236 250000 500000 = true := by
  decide +kernel

private theorem chainL400k19h19_38 : ChainAt false policyL400k19h19 19 19 66855 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 66855) < 250000)

private theorem chainL400k19h19_3 : ChainAt false policyL400k19h19 19 19 239864 0 500000 :=
  ChainAt.split (mid:=250000) (chainL400k19h19_4) (ChainAt.cons partL400k19h19_29 (ChainAt.cons partL400k19h19_30 (ChainAt.cons partL400k19h19_31 (ChainAt.cons partL400k19h19_32 (ChainAt.cons partL400k19h19_33 (ChainAt.cons partL400k19h19_34 (ChainAt.cons partL400k19h19_35 (ChainAt.cons partL400k19h19_36 (ChainAt.cons partL400k19h19_37 (chainL400k19h19_38))))))))))

private theorem partL400k19h19_39 : entry false policyL400k19h19 19 19 254000 227627 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partL400k19h19_40 : entry false policyL400k19h19 19 19 227627 197903 5 4840009681811110 500000 1000000 = true := by
  decide +kernel

private theorem partL400k19h19_41 : entry false policyL400k19h19 19 19 197903 155161 5 5804011609418786 500000 1000000 = true := by
  decide +kernel

private theorem chainL400k19h19_42 : ChainAt false policyL400k19h19 19 19 155161 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 155161) < 500000)

private theorem chainL400k19h19_0 : ChainAt false policyL400k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL400k19h19_1 (ChainAt.cons partL400k19h19_2 (chainL400k19h19_3))) (ChainAt.cons partL400k19h19_39 (ChainAt.cons partL400k19h19_40 (ChainAt.cons partL400k19h19_41 (chainL400k19h19_42))))

private theorem coverL400k19h19 : Covers false policyL400k19h19 19 19 :=
  chainL400k19h19_0

theorem rangeL400k19h19 : Section 400 424 19 19 :=
  section_of (N:=400) (M:=424) (k:=19) (H:=19) (p:=16240) (u:=110663) (P:=43280) coverL400k19h19 tollL400k19h19 gainL400k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
