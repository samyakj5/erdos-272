module

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 425 to 449, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL425k19h19 : Mid.Policy := ⟨425, 449, 39, 19, 15214, 109550, false⟩

private theorem gainL425k19h19 : WorstPoint.Gram.checkGain true 18 43747 425 25 = true := by
  decide +kernel

private theorem tollL425k19h19 : WorstPoint.crestToll policyL425k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL425k19h19_1 : entry false policyL425k19h19 19 19 254000 244503 5 9264018528009264 0 500000 = true := by
  decide +kernel

private theorem partL425k19h19_2 : entry false policyL425k19h19 19 19 244503 243544 5 9264018529992154 0 500000 = true := by
  decide +kernel

private theorem partL425k19h19_5 : entry false policyL425k19h19 19 19 243544 237207 5 6257985265 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_6 : entry false policyL425k19h19 19 19 237207 234164 5 6057959215 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_7 : entry false policyL425k19h19 19 19 234164 230658 5 19158108542030002 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_8 : entry false policyL425k19h19 19 19 230658 227704 5 18804118658025928 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_9 : entry false policyL425k19h19 19 19 227704 223236 5 18508127222022446 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_10 : entry false policyL425k19h19 19 19 223236 215743 5 18058140234017090 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_11 : entry false policyL425k19h19 19 19 215743 207308 5 17304162226007846 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_12 : entry false policyL425k19h19 19 19 207308 197438 5 16500187333997076 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_13 : entry false policyL425k19h19 19 19 197438 187224 5 15630217221983950 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_14 : entry false policyL425k19h19 19 19 187224 175135 5 14730248583969628 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_15 : entry false policyL425k19h19 19 19 175135 159737 5 13670286301951596 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_16 : entry false policyL425k19h19 19 19 159737 140625 5 12324335327926688 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_17 : entry false policyL425k19h19 19 19 140625 119281 4 11804453879947076 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_18 : entry false policyL425k19h19 19 19 119281 90049 5 8816469939847606 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_19 : entry false policyL425k19h19 19 19 90049 56658 5 6276012553211604 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_20 : entry false policyL425k19h19 19 19 56658 18775 5 2378004756959496 0 125000 = true := by
  decide +kernel

private theorem partL425k19h19_21 : entry false policyL425k19h19 19 19 18775 0 2 553088 0 125000 = true := by
  decide +kernel

private theorem chainL425k19h19_13 : ChainAt false policyL425k19h19 19 19 197438 0 125000 :=
  ChainAt.cons partL425k19h19_13 (ChainAt.cons partL425k19h19_14 (ChainAt.cons partL425k19h19_15 (ChainAt.cons partL425k19h19_16 (ChainAt.cons partL425k19h19_17 (ChainAt.cons partL425k19h19_18 (ChainAt.cons partL425k19h19_19 (ChainAt.cons partL425k19h19_20 (ChainAt.endAt partL425k19h19_21))))))))

private theorem partL425k19h19_22 : entry false policyL425k19h19 19 19 243544 232506 5 6257981491 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_23 : entry false policyL425k19h19 19 19 232506 225792 5 16348032697939460 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_24 : entry false policyL425k19h19 19 19 225792 214535 5 15696031393906292 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_25 : entry false policyL425k19h19 19 19 214535 203097 5 14592029185849168 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_26 : entry false policyL425k19h19 19 19 203097 192023 5 13584027169789128 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_27 : entry false policyL425k19h19 19 19 192023 177485 5 12646025293728766 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_28 : entry false policyL425k19h19 19 19 177485 160647 5 11410022821645636 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_29 : entry false policyL425k19h19 19 19 160647 141653 5 9976019953542808 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_30 : entry false policyL425k19h19 19 19 141653 116772 5 8354016709416156 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_31 : entry false policyL425k19h19 19 19 116772 87944 5 5892011785225700 125000 250000 = true := by
  decide +kernel

private theorem partL425k19h19_32 : entry false policyL425k19h19 19 19 87944 49025 5 4036008072944314 125000 250000 = true := by
  decide +kernel

private theorem chainL425k19h19_33 : ChainAt false policyL425k19h19 19 19 49025 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 49025) < 125000)

private theorem chainL425k19h19_30 : ChainAt false policyL425k19h19 19 19 141653 125000 250000 :=
  ChainAt.cons partL425k19h19_30 (ChainAt.cons partL425k19h19_31 (ChainAt.cons partL425k19h19_32 (chainL425k19h19_33)))

private theorem chainL425k19h19_4 : ChainAt false policyL425k19h19 19 19 243544 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL425k19h19_5 (ChainAt.cons partL425k19h19_6 (ChainAt.cons partL425k19h19_7 (ChainAt.cons partL425k19h19_8 (ChainAt.cons partL425k19h19_9 (ChainAt.cons partL425k19h19_10 (ChainAt.cons partL425k19h19_11 (ChainAt.cons partL425k19h19_12 (chainL425k19h19_13))))))))) (ChainAt.cons partL425k19h19_22 (ChainAt.cons partL425k19h19_23 (ChainAt.cons partL425k19h19_24 (ChainAt.cons partL425k19h19_25 (ChainAt.cons partL425k19h19_26 (ChainAt.cons partL425k19h19_27 (ChainAt.cons partL425k19h19_28 (ChainAt.cons partL425k19h19_29 (chainL425k19h19_30)))))))))

private theorem partL425k19h19_34 : entry false policyL425k19h19 19 19 243544 220399 5 9264018529979428 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_35 : entry false policyL425k19h19 19 19 220399 209369 5 9266018533847078 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_36 : entry false policyL425k19h19 19 19 209369 202979 5 8822017645778696 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_37 : entry false policyL425k19h19 19 19 202979 198603 5 8384016769737176 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_38 : entry false policyL425k19h19 19 19 198603 192652 5 8084016169707928 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_39 : entry false policyL425k19h19 19 19 192652 187072 5 7680015361666992 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_40 : entry false policyL425k19h19 19 19 187072 182541 5 7330014661627298 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_41 : entry false policyL425k19h19 19 19 182541 174082 5 7318014637594288 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_42 : entry false policyL425k19h19 19 19 174082 158493 5 7232014465529736 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_43 : entry false policyL425k19h19 19 19 158493 135674 5 6880013761398384 250000 500000 = true := by
  decide +kernel

private theorem partL425k19h19_44 : entry false policyL425k19h19 19 19 135674 102590 5 5982011965159662 250000 500000 = true := by
  decide +kernel

private theorem chainL425k19h19_45 : ChainAt false policyL425k19h19 19 19 102590 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 102590) < 250000)

private theorem chainL425k19h19_43 : ChainAt false policyL425k19h19 19 19 158493 250000 500000 :=
  ChainAt.cons partL425k19h19_43 (ChainAt.cons partL425k19h19_44 (chainL425k19h19_45))

private theorem chainL425k19h19_3 : ChainAt false policyL425k19h19 19 19 243544 0 500000 :=
  ChainAt.split (mid:=250000) (chainL425k19h19_4) (ChainAt.cons partL425k19h19_34 (ChainAt.cons partL425k19h19_35 (ChainAt.cons partL425k19h19_36 (ChainAt.cons partL425k19h19_37 (ChainAt.cons partL425k19h19_38 (ChainAt.cons partL425k19h19_39 (ChainAt.cons partL425k19h19_40 (ChainAt.cons partL425k19h19_41 (ChainAt.cons partL425k19h19_42 (chainL425k19h19_43))))))))))

private theorem partL425k19h19_46 : entry false policyL425k19h19 19 19 254000 230407 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partL425k19h19_47 : entry false policyL425k19h19 19 19 230407 203452 5 4784009569838346 500000 1000000 = true := by
  decide +kernel

private theorem partL425k19h19_48 : entry false policyL425k19h19 19 19 203452 166721 5 5978011957516184 500000 1000000 = true := by
  decide +kernel

private theorem chainL425k19h19_49 : ChainAt false policyL425k19h19 19 19 166721 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166721) < 500000)

private theorem chainL425k19h19_0 : ChainAt false policyL425k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL425k19h19_1 (ChainAt.cons partL425k19h19_2 (chainL425k19h19_3))) (ChainAt.cons partL425k19h19_46 (ChainAt.cons partL425k19h19_47 (ChainAt.cons partL425k19h19_48 (chainL425k19h19_49))))

private theorem coverL425k19h19 : Covers false policyL425k19h19 19 19 :=
  chainL425k19h19_0

theorem rangeL425k19h19 : Section 425 449 19 19 :=
  section_of (N:=425) (M:=449) (k:=19) (H:=19) (p:=15214) (u:=109550) (P:=43747) coverL425k19h19 tollL425k19h19 gainL425k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
