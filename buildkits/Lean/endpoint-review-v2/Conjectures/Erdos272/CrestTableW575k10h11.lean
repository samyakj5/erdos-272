module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k10h11 : Mid.Policy := ⟨575, 631, 8, 5, 8098, 91055, false⟩

private theorem gainW575k10h11 : WorstPoint.Gram.checkGain false 10 17960 575 57 = true := by
  decide +kernel

private theorem tollW575k10h11 : WorstPoint.crestToll policyW575k10h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k10h11_0 : entry false policyW575k10h11 10 11 254000 112424 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_1 : entry false policyW575k10h11 10 11 112424 92548 2 1344699 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_2 : entry false policyW575k10h11 10 11 92548 78554 2 1220381 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_3 : entry false policyW575k10h11 10 11 78554 68398 2 1124611 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_4 : entry false policyW575k10h11 10 11 68398 61338 2 1049633 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_5 : entry false policyW575k10h11 10 11 61338 56274 2 994173 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_6 : entry false policyW575k10h11 10 11 56274 52443 2 952397 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_7 : entry false policyW575k10h11 10 11 52443 49841 2 919529 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_8 : entry false policyW575k10h11 10 11 49841 47760 2 896515 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_9 : entry false policyW575k10h11 10 11 47760 46272 2 877675 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_10 : entry false policyW575k10h11 10 11 46272 45262 2 863949 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_11 : entry false policyW575k10h11 10 11 45262 44539 2 854507 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_12 : entry false policyW575k10h11 10 11 44539 44023 2 847683 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_13 : entry false policyW575k10h11 10 11 44023 43676 2 842779 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_14 : entry false policyW575k10h11 10 11 43676 43430 2 839465 0 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_16 : entry false policyW575k10h11 10 11 43430 40181 2 837107 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_17 : entry false policyW575k10h11 10 11 40181 38366 2 805319 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_18 : entry false policyW575k10h11 10 11 38366 37050 3 787001 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_19 : entry false policyW575k10h11 10 11 37050 35680 3 773447 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_20 : entry false policyW575k10h11 10 11 35680 34220 3 759079 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_21 : entry false policyW575k10h11 10 11 34220 32605 3 743457 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_22 : entry false policyW575k10h11 10 11 32605 30904 3 725787 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_23 : entry false policyW575k10h11 10 11 30904 29025 3 706693 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_24 : entry false policyW575k10h11 10 11 29025 26896 3 684981 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_25 : entry false policyW575k10h11 10 11 26896 24460 3 659513 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_26 : entry false policyW575k10h11 10 11 24460 21635 3 629099 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_27 : entry false policyW575k10h11 10 11 21635 18200 3 591865 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_28 : entry false policyW575k10h11 10 11 18200 13519 3 543141 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_29 : entry false policyW575k10h11 10 11 13519 6883 3 468597 0 45501 = true := by
  decide +kernel

private theorem partW575k10h11_30 : entry false policyW575k10h11 10 11 6883 0 3 335367 0 45501 = true := by
  decide +kernel

private theorem chainW575k10h11_27 : ChainAt false policyW575k10h11 10 11 21635 0 45501 :=
  ChainAt.cons partW575k10h11_27 (ChainAt.cons partW575k10h11_28 (ChainAt.cons partW575k10h11_29 (ChainAt.endAt partW575k10h11_30)))

private theorem partW575k10h11_31 : entry false policyW575k10h11 10 11 43430 40613 2 676883 45501 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_32 : entry false policyW575k10h11 10 11 40613 37068 3 636807 45501 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_33 : entry false policyW575k10h11 10 11 37068 31839 3 581711 45501 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_34 : entry false policyW575k10h11 10 11 31839 23408 3 486557 45501 1000000 = true := by
  decide +kernel

private theorem partW575k10h11_35 : entry false policyW575k10h11 10 11 23408 6993 3 231633 45501 1000000 = true := by
  decide +kernel

private theorem chainW575k10h11_36 : ChainAt false policyW575k10h11 10 11 6993 45501 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 6993) < 45501)

private theorem chainW575k10h11_15 : ChainAt false policyW575k10h11 10 11 43430 0 1000000 :=
  ChainAt.split (mid:=45501) (ChainAt.cons partW575k10h11_16 (ChainAt.cons partW575k10h11_17 (ChainAt.cons partW575k10h11_18 (ChainAt.cons partW575k10h11_19 (ChainAt.cons partW575k10h11_20 (ChainAt.cons partW575k10h11_21 (ChainAt.cons partW575k10h11_22 (ChainAt.cons partW575k10h11_23 (ChainAt.cons partW575k10h11_24 (ChainAt.cons partW575k10h11_25 (ChainAt.cons partW575k10h11_26 (chainW575k10h11_27)))))))))))) (ChainAt.cons partW575k10h11_31 (ChainAt.cons partW575k10h11_32 (ChainAt.cons partW575k10h11_33 (ChainAt.cons partW575k10h11_34 (ChainAt.cons partW575k10h11_35 (chainW575k10h11_36))))))

private theorem chainW575k10h11_13 : ChainAt false policyW575k10h11 10 11 44023 0 1000000 :=
  ChainAt.cons partW575k10h11_13 (ChainAt.cons partW575k10h11_14 (chainW575k10h11_15))

private theorem coverW575k10h11 : Covers false policyW575k10h11 10 11 :=
  ChainAt.cons partW575k10h11_0 (ChainAt.cons partW575k10h11_1 (ChainAt.cons partW575k10h11_2 (ChainAt.cons partW575k10h11_3 (ChainAt.cons partW575k10h11_4 (ChainAt.cons partW575k10h11_5 (ChainAt.cons partW575k10h11_6 (ChainAt.cons partW575k10h11_7 (ChainAt.cons partW575k10h11_8 (ChainAt.cons partW575k10h11_9 (ChainAt.cons partW575k10h11_10 (ChainAt.cons partW575k10h11_11 (ChainAt.cons partW575k10h11_12 (chainW575k10h11_13)))))))))))))

theorem rangeW575k10h11 : Section false 575 631 10 11 :=
  section_of (p:=8098) (u:=91055) (P:=17960) coverW575k10h11 tollW575k10h11 gainW575k10h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
