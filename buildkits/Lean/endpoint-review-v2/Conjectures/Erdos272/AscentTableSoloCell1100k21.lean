module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1150 with witness sizes from 21 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k21 : Mid.Policy := ⟨1100, 1150, 7, 5, 9715, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSoloCell1100k21_21 : Covers policySoloCell1100k21 21 22 := by
  refine ⟨[(114682,1,1),
    (70912,2,1),
    (55675,2,1),
    (36682,3,1),
    (28222,3,1),
    (19178,4,1),
    (11617,4,1),
    (4553,4,1),
    (0,2,0)],?_⟩
  decide +kernel

private theorem partSoloCell1100k21_23_0 : entry policySoloCell1100k21 23 23 254000 141956 1 1 = true := by decide +kernel

private theorem partSoloCell1100k21_23_1 : entry policySoloCell1100k21 23 23 141956 90469 2 1 = true := by decide +kernel

private theorem partSoloCell1100k21_23_2 : entry policySoloCell1100k21 23 23 90469 71276 2 1 = true := by decide +kernel

private theorem partSoloCell1100k21_23_3 : entry policySoloCell1100k21 23 23 71276 48183 3 1 = true := by decide +kernel

private theorem partSoloCell1100k21_23_4 : entry policySoloCell1100k21 23 23 48183 32945 4 1 = true := by decide +kernel

private theorem partSoloCell1100k21_23_5 : entry policySoloCell1100k21 23 23 32945 24706 4 1 = true := by decide +kernel

private theorem partSoloCell1100k21_23_6 : entry policySoloCell1100k21 23 23 24706 19680 4 1 = true := by decide +kernel

private theorem partSoloCell1100k21_23_7 : entry policySoloCell1100k21 23 23 19680 13549 5 1 = true := by decide +kernel

private theorem partSoloCell1100k21_23_8 : entry policySoloCell1100k21 23 23 13549 7459 4 0 = true := by decide +kernel

private theorem partSoloCell1100k21_23_9 : entry policySoloCell1100k21 23 23 7459 3701 2 0 = true := by decide +kernel

private theorem partSoloCell1100k21_23_10 : entry policySoloCell1100k21 23 23 3701 0 2 0 = true := by decide +kernel

theorem cSoloCell1100k21_23 : Covers policySoloCell1100k21 23 23 :=
  ChainAt.cons partSoloCell1100k21_23_0 (ChainAt.cons partSoloCell1100k21_23_1 (ChainAt.cons partSoloCell1100k21_23_2 (ChainAt.cons partSoloCell1100k21_23_3 (ChainAt.cons partSoloCell1100k21_23_4 (ChainAt.cons partSoloCell1100k21_23_5 (ChainAt.cons partSoloCell1100k21_23_6 (ChainAt.cons partSoloCell1100k21_23_7 (ChainAt.cons partSoloCell1100k21_23_8 (ChainAt.cons partSoloCell1100k21_23_9 (ChainAt.endAt partSoloCell1100k21_23_10))))))))))

private theorem partSoloCell1100k21_24_0 : entry policySoloCell1100k21 24 24 254000 171047 1 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_1 : entry policySoloCell1100k21 24 24 171047 105020 2 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_2 : entry policySoloCell1100k21 24 24 105020 66920 3 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_3 : entry policySoloCell1100k21 24 24 66920 47189 4 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_4 : entry policySoloCell1100k21 24 24 47189 38115 4 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_5 : entry policySoloCell1100k21 24 24 38115 31904 5 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_6 : entry policySoloCell1100k21 24 24 31904 27826 5 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_7 : entry policySoloCell1100k21 24 24 27826 24930 5 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_8 : entry policySoloCell1100k21 24 24 24930 22571 5 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_9 : entry policySoloCell1100k21 24 24 22571 20846 5 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_10 : entry policySoloCell1100k21 24 24 20846 19060 5 1 = true := by decide +kernel

private theorem partSoloCell1100k21_24_11 : entry policySoloCell1100k21 24 24 19060 16608 5 0 = true := by decide +kernel

private theorem partSoloCell1100k21_24_12 : entry policySoloCell1100k21 24 24 16608 12208 4 0 = true := by decide +kernel

private theorem partSoloCell1100k21_24_13 : entry policySoloCell1100k21 24 24 12208 1064 4 0 = true := by decide +kernel

private theorem partSoloCell1100k21_24_14 : entry policySoloCell1100k21 24 24 1064 0 1 1 = true := by decide +kernel

theorem cSoloCell1100k21_24 : Covers policySoloCell1100k21 24 24 :=
  ChainAt.cons partSoloCell1100k21_24_0 (ChainAt.cons partSoloCell1100k21_24_1 (ChainAt.cons partSoloCell1100k21_24_2 (ChainAt.cons partSoloCell1100k21_24_3 (ChainAt.cons partSoloCell1100k21_24_4 (ChainAt.cons partSoloCell1100k21_24_5 (ChainAt.cons partSoloCell1100k21_24_6 (ChainAt.cons partSoloCell1100k21_24_7 (ChainAt.cons partSoloCell1100k21_24_8 (ChainAt.cons partSoloCell1100k21_24_9 (ChainAt.cons partSoloCell1100k21_24_10 (ChainAt.cons partSoloCell1100k21_24_11 (ChainAt.cons partSoloCell1100k21_24_12 (ChainAt.cons partSoloCell1100k21_24_13 (ChainAt.endAt partSoloCell1100k21_24_14))))))))))))))

theorem tableSoloCell1100k21 : Table policySoloCell1100k21 21 24 := by
  intro h hh hm
  by_cases h21 : h ≤ 22
  · exact ⟨_,_,by omega,h21,cSoloCell1100k21_21⟩
  by_cases h23 : h ≤ 23
  · exact ⟨_,_,by omega,h23,cSoloCell1100k21_23⟩
  exact ⟨_,_,by omega,by omega,cSoloCell1100k21_24⟩

end Conjectures.Erdos272.ShortBound.Ascent
