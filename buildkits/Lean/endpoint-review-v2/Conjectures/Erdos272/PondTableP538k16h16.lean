module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 538 to 574, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP538k16h16 : Mid.Policy := ⟨538, 574, 37, 16, 10843, 97662, false⟩

private theorem gainP538k16h16 : WorstPoint.Gram.checkGain false 16 31977 538 37 = true := by
  decide +kernel

private theorem tollP538k16h16 : WorstPoint.crestToll policyP538k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP538k16h16_0 : entry false policyP538k16h16 16 16 254000 252321 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partP538k16h16_2 : entry false policyP538k16h16 16 16 252321 225810 3 1999 0 500000 = true := by
  decide +kernel

private theorem partP538k16h16_3 : entry false policyP538k16h16 16 16 225810 214339 3 1905781 0 500000 = true := by
  decide +kernel

private theorem partP538k16h16_4 : entry false policyP538k16h16 16 16 214339 209217 3 1856873 0 500000 = true := by
  decide +kernel

private theorem partP538k16h16_5 : entry false policyP538k16h16 16 16 209217 206565 3 1834611 0 500000 = true := by
  decide +kernel

private theorem partP538k16h16_7 : entry false policyP538k16h16 16 16 206565 192881 3 1822979 0 250000 = true := by
  decide +kernel

private theorem partP538k16h16_8 : entry false policyP538k16h16 16 16 192881 183595 4 1761731 0 250000 = true := by
  decide +kernel

private theorem partP538k16h16_9 : entry false policyP538k16h16 16 16 183595 174630 4 1718921 0 250000 = true := by
  decide +kernel

private theorem partP538k16h16_10 : entry false policyP538k16h16 16 16 174630 168471 4 1676553 0 250000 = true := by
  decide +kernel

private theorem partP538k16h16_11 : entry false policyP538k16h16 16 16 168471 164489 4 1646811 0 250000 = true := by
  decide +kernel

private theorem partP538k16h16_12 : entry false policyP538k16h16 16 16 164489 161158 4 1627291 0 250000 = true := by
  decide +kernel

private theorem partP538k16h16_13 : entry false policyP538k16h16 16 16 161158 158579 4 1610781 0 250000 = true := by
  decide +kernel

private theorem partP538k16h16_14 : entry false policyP538k16h16 16 16 158579 156831 4 1597881 0 250000 = true := by
  decide +kernel

private theorem partP538k16h16_16 : entry false policyP538k16h16 16 16 156831 143481 4 1589077 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_17 : entry false policyP538k16h16 16 16 143481 132631 4 1520157 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_18 : entry false policyP538k16h16 16 16 132631 123989 4 1461743 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_19 : entry false policyP538k16h16 16 16 123989 112781 4 1413485 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_20 : entry false policyP538k16h16 16 16 112781 100768 4 1348317 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_21 : entry false policyP538k16h16 16 16 100768 92141 4 1274761 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_22 : entry false policyP538k16h16 16 16 92141 86339 4 1219191 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_23 : entry false policyP538k16h16 16 16 86339 82615 4 1180341 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_24 : entry false policyP538k16h16 16 16 82615 79912 5 1154715 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_25 : entry false policyP538k16h16 16 16 79912 77695 5 1135751 0 125000 = true := by
  decide +kernel

private theorem partP538k16h16_27 : entry false policyP538k16h16 16 16 77695 69012 5 1119955 0 62500 = true := by
  decide +kernel

private theorem partP538k16h16_28 : entry false policyP538k16h16 16 16 69012 62444 5 1055807 0 62500 = true := by
  decide +kernel

private theorem partP538k16h16_29 : entry false policyP538k16h16 16 16 62444 57814 5 1004553 0 62500 = true := by
  decide +kernel

private theorem partP538k16h16_30 : entry false policyP538k16h16 16 16 57814 54688 5 966783 0 62500 = true := by
  decide +kernel

private theorem partP538k16h16_31 : entry false policyP538k16h16 16 16 54688 52381 5 940421 0 62500 = true := by
  decide +kernel

private theorem partP538k16h16_32 : entry false policyP538k16h16 16 16 52381 50818 5 920477 0 62500 = true := by
  decide +kernel

private theorem partP538k16h16_34 : entry false policyP538k16h16 16 16 50818 47435 5 906715 0 31250 = true := by
  decide +kernel

private theorem partP538k16h16_35 : entry false policyP538k16h16 16 16 47435 43229 5 821627697810 0 31250 = true := by
  decide +kernel

private theorem partP538k16h16_36 : entry false policyP538k16h16 16 16 43229 36706 4 888075724738 0 31250 = true := by
  decide +kernel

private theorem partP538k16h16_37 : entry false policyP538k16h16 16 16 36706 26528 4 771354 0 31250 = true := by
  decide +kernel

private theorem partP538k16h16_38 : entry false policyP538k16h16 16 16 26528 6615 4 656498 0 31250 = true := by
  decide +kernel

private theorem partP538k16h16_39 : entry false policyP538k16h16 16 16 6615 0 2 330332 0 31250 = true := by
  decide +kernel

private theorem partP538k16h16_40 : entry false policyP538k16h16 16 16 50818 45378 5 820493 31250 62500 = true := by
  decide +kernel

private theorem partP538k16h16_41 : entry false policyP538k16h16 16 16 45378 41602 5 760289 31250 62500 = true := by
  decide +kernel

private theorem partP538k16h16_42 : entry false policyP538k16h16 16 16 41602 35028 4 715218 31250 62500 = true := by
  decide +kernel

private theorem partP538k16h16_43 : entry false policyP538k16h16 16 16 35028 22566 4 628174 31250 62500 = true := by
  decide +kernel

private theorem partP538k16h16_44 : entry false policyP538k16h16 16 16 22566 0 4 406562 31250 62500 = true := by
  decide +kernel

private theorem chainP538k16h16_33 : ChainAt false policyP538k16h16 16 16 50818 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP538k16h16_34 (ChainAt.cons partP538k16h16_35 (ChainAt.cons partP538k16h16_36 (ChainAt.cons partP538k16h16_37 (ChainAt.cons partP538k16h16_38 (ChainAt.endAt partP538k16h16_39)))))) (ChainAt.cons partP538k16h16_40 (ChainAt.cons partP538k16h16_41 (ChainAt.cons partP538k16h16_42 (ChainAt.cons partP538k16h16_43 (ChainAt.endAt partP538k16h16_44)))))

private theorem chainP538k16h16_27 : ChainAt false policyP538k16h16 16 16 77695 0 62500 :=
  ChainAt.cons partP538k16h16_27 (ChainAt.cons partP538k16h16_28 (ChainAt.cons partP538k16h16_29 (ChainAt.cons partP538k16h16_30 (ChainAt.cons partP538k16h16_31 (ChainAt.cons partP538k16h16_32 (chainP538k16h16_33))))))

private theorem partP538k16h16_45 : entry false policyP538k16h16 16 16 77695 66648 5 1001061 62500 125000 = true := by
  decide +kernel

private theorem partP538k16h16_46 : entry false policyP538k16h16 16 16 66648 57989 5 892887 62500 125000 = true := by
  decide +kernel

private theorem partP538k16h16_47 : entry false policyP538k16h16 16 16 57989 51699 5 795921 62500 125000 = true := by
  decide +kernel

private theorem partP538k16h16_48 : entry false policyP538k16h16 16 16 51699 45740 5 715501 62500 125000 = true := by
  decide +kernel

private theorem partP538k16h16_49 : entry false policyP538k16h16 16 16 45740 40011 5 627461 62500 125000 = true := by
  decide +kernel

private theorem partP538k16h16_50 : entry false policyP538k16h16 16 16 40011 29135 5 524718 62500 125000 = true := by
  decide +kernel

private theorem chainP538k16h16_51 : ChainAt false policyP538k16h16 16 16 29135 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 29135) < 62500)

private theorem chainP538k16h16_45 : ChainAt false policyP538k16h16 16 16 77695 62500 125000 :=
  ChainAt.cons partP538k16h16_45 (ChainAt.cons partP538k16h16_46 (ChainAt.cons partP538k16h16_47 (ChainAt.cons partP538k16h16_48 (ChainAt.cons partP538k16h16_49 (ChainAt.cons partP538k16h16_50 (chainP538k16h16_51))))))

private theorem chainP538k16h16_26 : ChainAt false policyP538k16h16 16 16 77695 0 125000 :=
  ChainAt.split (mid:=62500) (chainP538k16h16_27) (chainP538k16h16_45)

private theorem partP538k16h16_52 : entry false policyP538k16h16 16 16 156831 137578 4 1508715 125000 250000 = true := by
  decide +kernel

private theorem partP538k16h16_53 : entry false policyP538k16h16 16 16 137578 115566 4 1379167 125000 250000 = true := by
  decide +kernel

private theorem partP538k16h16_54 : entry false policyP538k16h16 16 16 115566 98666 4 1209757 125000 250000 = true := by
  decide +kernel

private theorem partP538k16h16_55 : entry false policyP538k16h16 16 16 98666 84466 4 1055725 125000 250000 = true := by
  decide +kernel

private theorem partP538k16h16_56 : entry false policyP538k16h16 16 16 84466 69077 5 898397 125000 250000 = true := by
  decide +kernel

private theorem partP538k16h16_57 : entry false policyP538k16h16 16 16 69077 51584 5 664553 125000 250000 = true := by
  decide +kernel

private theorem chainP538k16h16_58 : ChainAt false policyP538k16h16 16 16 51584 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 51584) < 125000)

private theorem chainP538k16h16_15 : ChainAt false policyP538k16h16 16 16 156831 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP538k16h16_16 (ChainAt.cons partP538k16h16_17 (ChainAt.cons partP538k16h16_18 (ChainAt.cons partP538k16h16_19 (ChainAt.cons partP538k16h16_20 (ChainAt.cons partP538k16h16_21 (ChainAt.cons partP538k16h16_22 (ChainAt.cons partP538k16h16_23 (ChainAt.cons partP538k16h16_24 (ChainAt.cons partP538k16h16_25 (chainP538k16h16_26))))))))))) (ChainAt.cons partP538k16h16_52 (ChainAt.cons partP538k16h16_53 (ChainAt.cons partP538k16h16_54 (ChainAt.cons partP538k16h16_55 (ChainAt.cons partP538k16h16_56 (ChainAt.cons partP538k16h16_57 (chainP538k16h16_58)))))))

private theorem chainP538k16h16_13 : ChainAt false policyP538k16h16 16 16 161158 0 250000 :=
  ChainAt.cons partP538k16h16_13 (ChainAt.cons partP538k16h16_14 (chainP538k16h16_15))

private theorem partP538k16h16_59 : entry false policyP538k16h16 16 16 206565 179709 4 1752015 250000 500000 = true := by
  decide +kernel

private theorem partP538k16h16_60 : entry false policyP538k16h16 16 16 179709 158733 4 1565825 250000 500000 = true := by
  decide +kernel

private theorem partP538k16h16_61 : entry false policyP538k16h16 16 16 158733 128701 4 1393669 250000 500000 = true := by
  decide +kernel

private theorem partP538k16h16_62 : entry false policyP538k16h16 16 16 128701 96321 4 1061073 250000 500000 = true := by
  decide +kernel

private theorem chainP538k16h16_63 : ChainAt false policyP538k16h16 16 16 96321 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 96321) < 250000)

private theorem chainP538k16h16_6 : ChainAt false policyP538k16h16 16 16 206565 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP538k16h16_7 (ChainAt.cons partP538k16h16_8 (ChainAt.cons partP538k16h16_9 (ChainAt.cons partP538k16h16_10 (ChainAt.cons partP538k16h16_11 (ChainAt.cons partP538k16h16_12 (chainP538k16h16_13))))))) (ChainAt.cons partP538k16h16_59 (ChainAt.cons partP538k16h16_60 (ChainAt.cons partP538k16h16_61 (ChainAt.cons partP538k16h16_62 (chainP538k16h16_63)))))

private theorem partP538k16h16_64 : entry false policyP538k16h16 16 16 252321 206121 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP538k16h16_65 : entry false policyP538k16h16 16 16 206121 150298 4 1550837 500000 1000000 = true := by
  decide +kernel

private theorem chainP538k16h16_66 : ChainAt false policyP538k16h16 16 16 150298 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 150298) < 500000)

private theorem chainP538k16h16_1 : ChainAt false policyP538k16h16 16 16 252321 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP538k16h16_2 (ChainAt.cons partP538k16h16_3 (ChainAt.cons partP538k16h16_4 (ChainAt.cons partP538k16h16_5 (chainP538k16h16_6))))) (ChainAt.cons partP538k16h16_64 (ChainAt.cons partP538k16h16_65 (chainP538k16h16_66)))

private theorem coverP538k16h16 : Covers false policyP538k16h16 16 16 :=
  ChainAt.cons partP538k16h16_0 (chainP538k16h16_1)

theorem rangeP538k16h16 : Section false 538 574 16 16 :=
  section_of (N:=538) (M:=574) (k:=16) (H:=16) (p:=10843) (u:=97662) (P:=31977) coverP538k16h16 tollP538k16h16 gainP538k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
