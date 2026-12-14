module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 538 to 574, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL538k20h20 : Mid.Policy := ⟨538, 574, 37, 20, 12463, 105918, false⟩

private theorem gainL538k20h20 : WorstPoint.Gram.checkGain true 19 47182 538 37 = true := by
  decide +kernel

private theorem tollL538k20h20 : WorstPoint.crestToll policyL538k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL538k20h20_1 : entry false policyL538k20h20 20 20 254000 237630 5 1999 0 500000 = true := by
  decide +kernel

private theorem partL538k20h20_2 : entry false policyL538k20h20 20 20 237630 232973 5 1954895 0 500000 = true := by
  decide +kernel

private theorem partL538k20h20_4 : entry false policyL538k20h20 20 20 232973 218894 5 1935693 0 250000 = true := by
  decide +kernel

private theorem partL538k20h20_5 : entry false policyL538k20h20 20 20 218894 209325 5 1876447 0 250000 = true := by
  decide +kernel

private theorem partL538k20h20_6 : entry false policyL538k20h20 20 20 209325 205317 5 1835083 0 250000 = true := by
  decide +kernel

private theorem partL538k20h20_7 : entry false policyL538k20h20 20 20 205317 203599 5 1817479 0 250000 = true := by
  decide +kernel

private theorem partL538k20h20_9 : entry false policyL538k20h20 20 20 203599 193234 5 1809879 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_10 : entry false policyL538k20h20 20 20 193234 185725 5 1763337 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_11 : entry false policyL538k20h20 20 20 185725 180560 5 1728835 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_12 : entry false policyL538k20h20 20 20 180560 176561 5 1704697 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_13 : entry false policyL538k20h20 20 20 176561 172850 5 300281986048 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_14 : entry false policyL538k20h20 20 20 172850 168482 5 312859980868 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_15 : entry false policyL538k20h20 20 20 168482 163055 5 327753974616 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_16 : entry false policyL538k20h20 20 20 163055 155402 5 346389966592 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_17 : entry false policyL538k20h20 20 20 155402 145452 5 372927954770 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_18 : entry false policyL538k20h20 20 20 145452 133324 5 407897938424 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_19 : entry false policyL538k20h20 20 20 133324 119586 5 451267916810 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_20 : entry false policyL538k20h20 20 20 119586 98768 5 501445889694 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_21 : entry false policyL538k20h20 20 20 98768 73114 5 579779841874 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_22 : entry false policyL538k20h20 20 20 73114 42910 5 1086586 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_23 : entry false policyL538k20h20 20 20 42910 3130 5 833590 0 125000 = true := by
  decide +kernel

private theorem partL538k20h20_24 : entry false policyL538k20h20 20 20 3130 0 2 228786 0 125000 = true := by
  decide +kernel

private theorem chainL538k20h20_13 : ChainAt false policyL538k20h20 20 20 176561 0 125000 :=
  ChainAt.cons partL538k20h20_13 (ChainAt.cons partL538k20h20_14 (ChainAt.cons partL538k20h20_15 (ChainAt.cons partL538k20h20_16 (ChainAt.cons partL538k20h20_17 (ChainAt.cons partL538k20h20_18 (ChainAt.cons partL538k20h20_19 (ChainAt.cons partL538k20h20_20 (ChainAt.cons partL538k20h20_21 (ChainAt.cons partL538k20h20_22 (ChainAt.cons partL538k20h20_23 (ChainAt.endAt partL538k20h20_24)))))))))))

private theorem partL538k20h20_25 : entry false policyL538k20h20 20 20 203599 190983 5 1778185 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_26 : entry false policyL538k20h20 20 20 190983 179522 5 1710415 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_27 : entry false policyL538k20h20 20 20 179522 170484 5 1645991 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_28 : entry false policyL538k20h20 20 20 170484 163437 5 1593002 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_29 : entry false policyL538k20h20 20 20 163437 154561 5 1550182 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_30 : entry false policyL538k20h20 20 20 154561 144633 5 1494144 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_31 : entry false policyL538k20h20 20 20 144633 128849 5 1428298 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_32 : entry false policyL538k20h20 20 20 128849 109879 5 18767333996 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_33 : entry false policyL538k20h20 20 20 109879 85703 5 1160850 125000 250000 = true := by
  decide +kernel

private theorem partL538k20h20_34 : entry false policyL538k20h20 20 20 85703 52187 5 913596 125000 250000 = true := by
  decide +kernel

private theorem chainL538k20h20_35 : ChainAt false policyL538k20h20 20 20 52187 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 52187) < 125000)

private theorem chainL538k20h20_29 : ChainAt false policyL538k20h20 20 20 163437 125000 250000 :=
  ChainAt.cons partL538k20h20_29 (ChainAt.cons partL538k20h20_30 (ChainAt.cons partL538k20h20_31 (ChainAt.cons partL538k20h20_32 (ChainAt.cons partL538k20h20_33 (ChainAt.cons partL538k20h20_34 (chainL538k20h20_35))))))

private theorem chainL538k20h20_8 : ChainAt false policyL538k20h20 20 20 203599 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL538k20h20_9 (ChainAt.cons partL538k20h20_10 (ChainAt.cons partL538k20h20_11 (ChainAt.cons partL538k20h20_12 (chainL538k20h20_13))))) (ChainAt.cons partL538k20h20_25 (ChainAt.cons partL538k20h20_26 (ChainAt.cons partL538k20h20_27 (ChainAt.cons partL538k20h20_28 (chainL538k20h20_29)))))

private theorem partL538k20h20_36 : entry false policyL538k20h20 20 20 232973 205073 5 1911263 250000 500000 = true := by
  decide +kernel

private theorem partL538k20h20_37 : entry false policyL538k20h20 20 20 205073 191121 5 1742405 250000 500000 = true := by
  decide +kernel

private theorem partL538k20h20_38 : entry false policyL538k20h20 20 20 191121 184777 5 1648653 250000 500000 = true := by
  decide +kernel

private theorem partL538k20h20_39 : entry false policyL538k20h20 20 20 184777 176770 5 1603379 250000 500000 = true := by
  decide +kernel

private theorem partL538k20h20_40 : entry false policyL538k20h20 20 20 176770 165780 5 1543423 250000 500000 = true := by
  decide +kernel

private theorem partL538k20h20_41 : entry false policyL538k20h20 20 20 165780 153100 5 1454991 250000 500000 = true := by
  decide +kernel

private theorem partL538k20h20_42 : entry false policyL538k20h20 20 20 153100 136509 5 1341422 250000 500000 = true := by
  decide +kernel

private theorem partL538k20h20_43 : entry false policyL538k20h20 20 20 136509 111352 5 1163898 250000 500000 = true := by
  decide +kernel

private theorem partL538k20h20_44 : entry false policyL538k20h20 20 20 111352 67504 6 682854 250000 500000 = true := by
  decide +kernel

private theorem chainL538k20h20_45 : ChainAt false policyL538k20h20 20 20 67504 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 67504) < 250000)

private theorem chainL538k20h20_3 : ChainAt false policyL538k20h20 20 20 232973 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL538k20h20_4 (ChainAt.cons partL538k20h20_5 (ChainAt.cons partL538k20h20_6 (ChainAt.cons partL538k20h20_7 (chainL538k20h20_8))))) (ChainAt.cons partL538k20h20_36 (ChainAt.cons partL538k20h20_37 (ChainAt.cons partL538k20h20_38 (ChainAt.cons partL538k20h20_39 (ChainAt.cons partL538k20h20_40 (ChainAt.cons partL538k20h20_41 (ChainAt.cons partL538k20h20_42 (ChainAt.cons partL538k20h20_43 (ChainAt.cons partL538k20h20_44 (chainL538k20h20_45))))))))))

private theorem partL538k20h20_46 : entry false policyL538k20h20 20 20 254000 218691 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL538k20h20_47 : entry false policyL538k20h20 20 20 218691 180199 6 1711441 500000 1000000 = true := by
  decide +kernel

private theorem chainL538k20h20_48 : ChainAt false policyL538k20h20 20 20 180199 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 180199) < 500000)

private theorem chainL538k20h20_0 : ChainAt false policyL538k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL538k20h20_1 (ChainAt.cons partL538k20h20_2 (chainL538k20h20_3))) (ChainAt.cons partL538k20h20_46 (ChainAt.cons partL538k20h20_47 (chainL538k20h20_48)))

private theorem coverL538k20h20 : Covers false policyL538k20h20 20 20 :=
  chainL538k20h20_0

theorem rangeL538k20h20 : Section 538 574 20 20 :=
  section_of (N:=538) (M:=574) (k:=20) (H:=20) (p:=12463) (u:=105918) (P:=47182) coverL538k20h20 tollL538k20h20 gainL538k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
