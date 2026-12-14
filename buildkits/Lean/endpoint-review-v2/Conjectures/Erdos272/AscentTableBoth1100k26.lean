module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 26 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k26 : Mid.Policy := ⟨1100, 1199, 7, 5, 10309, 97500, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k26 : WorstPoint.checkGains 26 60355 1100 100 = true := by decide +kernel

private theorem partBoth1100k26_26_0 : entry policyBoth1100k26 26 26 254000 187450 4 2 = true := by decide +kernel

private theorem partBoth1100k26_26_1 : entry policyBoth1100k26 26 26 187450 178002 5 2 = true := by decide +kernel

private theorem partBoth1100k26_26_2 : entry policyBoth1100k26 26 26 178002 175070 5 2 = true := by decide +kernel

private theorem partBoth1100k26_26_3 : entry policyBoth1100k26 26 26 175070 145065 5 4 = true := by decide +kernel

private theorem partBoth1100k26_26_4 : entry policyBoth1100k26 26 26 145065 139835 6 4 = true := by decide +kernel

private theorem partBoth1100k26_26_5 : entry policyBoth1100k26 26 26 139835 134220 6 6 = true := by decide +kernel

private theorem partBoth1100k26_26_6 : entry policyBoth1100k26 26 26 134220 124251 6 9 = true := by decide +kernel

private theorem partBoth1100k26_26_7 : entry policyBoth1100k26 26 26 124251 116000 6 9 = true := by decide +kernel

private theorem partBoth1100k26_26_8 : entry policyBoth1100k26 26 26 116000 106391 6 14 = true := by decide +kernel

private theorem partBoth1100k26_26_9 : entry policyBoth1100k26 26 26 106391 99528 6 21 = true := by decide +kernel

private theorem partBoth1100k26_26_10 : entry policyBoth1100k26 26 26 99528 95048 6 32 = true := by decide +kernel

private theorem partBoth1100k26_26_11 : entry policyBoth1100k26 26 26 95048 91908 5 32 = true := by decide +kernel

private theorem partBoth1100k26_26_12 : entry policyBoth1100k26 26 26 91908 88181 5 32 = true := by decide +kernel

private theorem partBoth1100k26_26_13 : entry policyBoth1100k26 26 26 88181 84947 5 21 = true := by decide +kernel

private theorem partBoth1100k26_26_14 : entry policyBoth1100k26 26 26 84947 81185 5 21 = true := by decide +kernel

private theorem partBoth1100k26_26_15 : entry policyBoth1100k26 26 26 81185 76515 5 21 = true := by decide +kernel

private theorem partBoth1100k26_26_16 : entry policyBoth1100k26 26 26 76515 70723 5 21 = true := by decide +kernel

private theorem partBoth1100k26_26_17 : entry policyBoth1100k26 26 26 70723 63102 5 21 = true := by decide +kernel

private theorem partBoth1100k26_26_18 : entry policyBoth1100k26 26 26 63102 55608 5 14 = true := by decide +kernel

private theorem partBoth1100k26_26_19 : entry policyBoth1100k26 26 26 55608 45598 5 14 = true := by decide +kernel

private theorem partBoth1100k26_26_20 : entry policyBoth1100k26 26 26 45598 37701 5 6 = true := by decide +kernel

private theorem partBoth1100k26_26_21 : entry policyBoth1100k26 26 26 37701 27271 4 6 = true := by decide +kernel

private theorem partBoth1100k26_26_22 : entry policyBoth1100k26 26 26 27271 23011 4 4 = true := by decide +kernel

private theorem partBoth1100k26_26_23 : entry policyBoth1100k26 26 26 23011 16266 4 4 = true := by decide +kernel

private theorem partBoth1100k26_26_24 : entry policyBoth1100k26 26 26 16266 5408 3 4 = true := by decide +kernel

private theorem partBoth1100k26_26_25 : entry policyBoth1100k26 26 26 5408 0 1 2 = true := by decide +kernel

theorem cBoth1100k26_26 : Covers policyBoth1100k26 26 26 :=
  ChainAt.cons partBoth1100k26_26_0 (ChainAt.cons partBoth1100k26_26_1 (ChainAt.cons partBoth1100k26_26_2 (ChainAt.cons partBoth1100k26_26_3 (ChainAt.cons partBoth1100k26_26_4 (ChainAt.cons partBoth1100k26_26_5 (ChainAt.cons partBoth1100k26_26_6 (ChainAt.cons partBoth1100k26_26_7 (ChainAt.cons partBoth1100k26_26_8 (ChainAt.cons partBoth1100k26_26_9 (ChainAt.cons partBoth1100k26_26_10 (ChainAt.cons partBoth1100k26_26_11 (ChainAt.cons partBoth1100k26_26_12 (ChainAt.cons partBoth1100k26_26_13 (ChainAt.cons partBoth1100k26_26_14 (ChainAt.cons partBoth1100k26_26_15 (ChainAt.cons partBoth1100k26_26_16 (ChainAt.cons partBoth1100k26_26_17 (ChainAt.cons partBoth1100k26_26_18 (ChainAt.cons partBoth1100k26_26_19 (ChainAt.cons partBoth1100k26_26_20 (ChainAt.cons partBoth1100k26_26_21 (ChainAt.cons partBoth1100k26_26_22 (ChainAt.cons partBoth1100k26_26_23 (ChainAt.cons partBoth1100k26_26_24 (ChainAt.endAt partBoth1100k26_26_25)))))))))))))))))))))))))

theorem cBoth1100k26_27 : Covers policyBoth1100k26 27 27 := by
  refine ⟨[(181020,5,2),
    (176066,6,2),
    (150251,5,4),
    (142498,6,4),
    (137206,6,6),
    (127975,6,9),
    (122899,6,14),
    (114746,6,14),
    (107056,5,21),
    (100497,5,14),
    (93129,5,14),
    (84788,5,14),
    (74902,5,14),
    (66805,5,9),
    (61963,5,6),
    (54931,5,6),
    (43371,5,6),
    (38633,5,4),
    (33486,4,4),
    (26372,4,4),
    (16154,4,4),
    (670,3,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableBoth1100k26 : Table policyBoth1100k26 26 27 := by
  intro h hh hm
  by_cases h26 : h ≤ 26
  · exact ⟨_,_,by omega,h26,cBoth1100k26_26⟩
  exact ⟨_,_,by omega,by omega,cBoth1100k26_27⟩

end Conjectures.Erdos272.ShortBound.Ascent
