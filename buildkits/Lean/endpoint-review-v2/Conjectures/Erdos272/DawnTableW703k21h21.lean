module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 703 to 714, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW703k21h21 : Mid.Policy := ⟨703, 714, 8, 5, 10049, 99775, false⟩

private theorem gainW703k21h21 : WorstPoint.Gram.checkGain false 21 44543 703 12 = true := by
  decide +kernel

private theorem tollW703k21h21 : WorstPoint.hitToll policyW703k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW703k21h21_0 : entry false policyW703k21h21 21 21 254000 155610 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_1 : entry false policyW703k21h21 21 21 155610 142168 5 1581099 0 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_2 : entry false policyW703k21h21 21 21 142168 136980 5 1511409 0 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_3 : entry false policyW703k21h21 21 21 136980 134734 5 1483635 0 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_4 : entry false policyW703k21h21 21 21 134734 133946 5 1471447 0 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_5 : entry false policyW703k21h21 21 21 133946 133625 5 1467147 0 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_7 : entry false policyW703k21h21 21 21 133625 125221 5 1465393 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_8 : entry false policyW703k21h21 21 21 125221 122750 5 1418665 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_9 : entry false policyW703k21h21 21 21 122750 117645 5 1404629 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_10 : entry false policyW703k21h21 21 21 117645 114271 5 1375179 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_11 : entry false policyW703k21h21 21 21 114271 111263 5 1355360 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_12 : entry false policyW703k21h21 21 21 111263 107307 5 1337446 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_13 : entry false policyW703k21h21 21 21 107307 102366 5 1313510 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_14 : entry false policyW703k21h21 21 21 102366 96589 5 1282988 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_15 : entry false policyW703k21h21 21 21 96589 89778 5 1246352 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_16 : entry false policyW703k21h21 21 21 89778 81771 5 1201720 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_17 : entry false policyW703k21h21 21 21 81771 72229 5 1147026 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_18 : entry false policyW703k21h21 21 21 72229 60663 5 1078220 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_19 : entry false policyW703k21h21 21 21 60663 44367 5 988396 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_20 : entry false policyW703k21h21 21 21 44367 19362 5 845740 0 158862 = true := by
  decide +kernel

private theorem partW703k21h21_21 : entry false policyW703k21h21 21 21 19362 0 2 559790 0 158862 = true := by
  decide +kernel

private theorem chainW703k21h21_13 : ChainAt false policyW703k21h21 21 21 107307 0 158862 :=
  ChainAt.cons partW703k21h21_13 (ChainAt.cons partW703k21h21_14 (ChainAt.cons partW703k21h21_15 (ChainAt.cons partW703k21h21_16 (ChainAt.cons partW703k21h21_17 (ChainAt.cons partW703k21h21_18 (ChainAt.cons partW703k21h21_19 (ChainAt.cons partW703k21h21_20 (ChainAt.endAt partW703k21h21_21))))))))

private theorem partW703k21h21_22 : entry false policyW703k21h21 21 21 133625 126062 5 1465393 158862 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_23 : entry false policyW703k21h21 21 21 126062 122032 5 1423411 158862 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_24 : entry false policyW703k21h21 21 21 122032 119943 5 1400525 158862 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_25 : entry false policyW703k21h21 21 21 119943 118874 5 1388513 158862 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_26 : entry false policyW703k21h21 21 21 118874 118217 5 1382327 158862 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_27 : entry false policyW703k21h21 21 21 118217 117858 5 1378509 158862 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_29 : entry false policyW703k21h21 21 21 117858 115031 5 1376421 158862 215918 = true := by
  decide +kernel

private theorem partW703k21h21_30 : entry false policyW703k21h21 21 21 115031 112577 5 1359850 158862 215918 = true := by
  decide +kernel

private theorem partW703k21h21_31 : entry false policyW703k21h21 21 21 112577 109559 5 1345300 158862 215918 = true := by
  decide +kernel

private theorem partW703k21h21_32 : entry false policyW703k21h21 21 21 109559 106038 5 1327188 158862 215918 = true := by
  decide +kernel

private theorem partW703k21h21_33 : entry false policyW703k21h21 21 21 106038 101961 5 1305740 158862 215918 = true := by
  decide +kernel

private theorem partW703k21h21_34 : entry false policyW703k21h21 21 21 101961 97205 5 1280454 158862 215918 = true := by
  decide +kernel

private theorem partW703k21h21_35 : entry false policyW703k21h21 21 21 97205 91487 5 1250310 158862 215918 = true := by
  decide +kernel

private theorem partW703k21h21_36 : entry false policyW703k21h21 21 21 91487 83769 5 1213074 158862 215918 = true := by
  decide +kernel

private theorem partW703k21h21_37 : entry false policyW703k21h21 21 21 83769 72423 5 1160916 158862 215918 = true := by
  decide +kernel

private theorem chainW703k21h21_38 : ChainAt false policyW703k21h21 21 21 72423 158862 215918 :=
  ChainAt.close (by decide +kernel : min 215918 (Maple.exteriorCost 72423) < 158862)

private theorem partW703k21h21_39 : entry false policyW703k21h21 21 21 117858 115944 5 1376421 215918 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_40 : entry false policyW703k21h21 21 21 115944 114661 5 1365225 215918 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_41 : entry false policyW703k21h21 21 21 114661 113713 5 1357667 215918 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_42 : entry false policyW703k21h21 21 21 113713 113003 5 1352057 215918 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_43 : entry false policyW703k21h21 21 21 113003 112547 5 1347839 215918 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_44 : entry false policyW703k21h21 21 21 112547 112241 5 1345123 215918 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_46 : entry false policyW703k21h21 21 21 112241 107828 5 1343296 215918 236800 = true := by
  decide +kernel

private theorem partW703k21h21_47 : entry false policyW703k21h21 21 21 107828 102381 5 1316688 215918 236800 = true := by
  decide +kernel

private theorem partW703k21h21_48 : entry false policyW703k21h21 21 21 102381 94978 5 1283082 215918 236800 = true := by
  decide +kernel

private theorem chainW703k21h21_49 : ChainAt false policyW703k21h21 21 21 94978 215918 236800 :=
  ChainAt.close (by decide +kernel : min 236800 (Maple.exteriorCost 94978) < 215918)

private theorem partW703k21h21_50 : entry false policyW703k21h21 21 21 112241 110443 5 1343297 236800 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_51 : entry false policyW703k21h21 21 21 110443 109028 5 1332521 236800 1000000 = true := by
  decide +kernel

private theorem partW703k21h21_52 : entry false policyW703k21h21 21 21 109028 102577 5 1323976 236800 1000000 = true := by
  decide +kernel

private theorem chainW703k21h21_53 : ChainAt false policyW703k21h21 21 21 102577 236800 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 102577) < 236800)

private theorem chainW703k21h21_45 : ChainAt false policyW703k21h21 21 21 112241 215918 1000000 :=
  ChainAt.split (mid:=236800) (ChainAt.cons partW703k21h21_46 (ChainAt.cons partW703k21h21_47 (ChainAt.cons partW703k21h21_48 (chainW703k21h21_49)))) (ChainAt.cons partW703k21h21_50 (ChainAt.cons partW703k21h21_51 (ChainAt.cons partW703k21h21_52 (chainW703k21h21_53))))

private theorem chainW703k21h21_28 : ChainAt false policyW703k21h21 21 21 117858 158862 1000000 :=
  ChainAt.split (mid:=215918) (ChainAt.cons partW703k21h21_29 (ChainAt.cons partW703k21h21_30 (ChainAt.cons partW703k21h21_31 (ChainAt.cons partW703k21h21_32 (ChainAt.cons partW703k21h21_33 (ChainAt.cons partW703k21h21_34 (ChainAt.cons partW703k21h21_35 (ChainAt.cons partW703k21h21_36 (ChainAt.cons partW703k21h21_37 (chainW703k21h21_38)))))))))) (ChainAt.cons partW703k21h21_39 (ChainAt.cons partW703k21h21_40 (ChainAt.cons partW703k21h21_41 (ChainAt.cons partW703k21h21_42 (ChainAt.cons partW703k21h21_43 (ChainAt.cons partW703k21h21_44 (chainW703k21h21_45)))))))

private theorem chainW703k21h21_6 : ChainAt false policyW703k21h21 21 21 133625 0 1000000 :=
  ChainAt.split (mid:=158862) (ChainAt.cons partW703k21h21_7 (ChainAt.cons partW703k21h21_8 (ChainAt.cons partW703k21h21_9 (ChainAt.cons partW703k21h21_10 (ChainAt.cons partW703k21h21_11 (ChainAt.cons partW703k21h21_12 (chainW703k21h21_13))))))) (ChainAt.cons partW703k21h21_22 (ChainAt.cons partW703k21h21_23 (ChainAt.cons partW703k21h21_24 (ChainAt.cons partW703k21h21_25 (ChainAt.cons partW703k21h21_26 (ChainAt.cons partW703k21h21_27 (chainW703k21h21_28)))))))

private theorem coverW703k21h21 : Covers false policyW703k21h21 21 21 :=
  ChainAt.cons partW703k21h21_0 (ChainAt.cons partW703k21h21_1 (ChainAt.cons partW703k21h21_2 (ChainAt.cons partW703k21h21_3 (ChainAt.cons partW703k21h21_4 (ChainAt.cons partW703k21h21_5 (chainW703k21h21_6))))))

theorem rangeW703k21h21 : Section false 703 714 21 21 :=
  section_of (p:=10049) (u:=99775) (P:=44543) coverW703k21h21 tollW703k21h21 gainW703k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
