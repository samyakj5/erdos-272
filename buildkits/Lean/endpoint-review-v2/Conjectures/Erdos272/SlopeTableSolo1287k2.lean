module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1287 through 1319 with witness sizes from 2 to 79. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policySolo1287k2 : Mid.Policy := ⟨1287, 1319, 7, 5, 13583, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo1287k2_2 : Covers policySolo1287k2 2 15 := by
  refine ⟨[(0,1,1)],?_⟩
  decide +kernel

theorem cSolo1287k2_16 : Covers policySolo1287k2 16 18 := by
  refine ⟨[(24505,1,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem cSolo1287k2_19 : Covers policySolo1287k2 19 21 := by
  refine ⟨[(64132,1,1),
    (29163,2,1),
    (17875,2,1),
    (555,3,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem cSolo1287k2_22 : Covers policySolo1287k2 22 23 := by
  refine ⟨[(109198,1,1),
    (57604,2,1),
    (30276,3,1),
    (19046,3,1),
    (5307,4,1),
    (2009,2,0),
    (1607,1,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem cSolo1287k2_24 : Covers policySolo1287k2 24 25 := by
  refine ⟨[(134839,1,1),
    (79360,2,1),
    (43462,3,1),
    (23517,4,1),
    (12716,4,1),
    (844,5,1),
    (0,1,1)],?_⟩
  decide +kernel

private theorem partSolo1287k2_26_0 : entry policySolo1287k2 26 28 254000 190006 1 1 = true := by decide +kernel

private theorem partSolo1287k2_26_1 : entry policySolo1287k2 26 28 190006 109464 2 1 = true := by decide +kernel

private theorem partSolo1287k2_26_2 : entry policySolo1287k2 26 28 109464 68402 3 1 = true := by decide +kernel

private theorem partSolo1287k2_26_3 : entry policySolo1287k2 26 28 68402 45909 4 1 = true := by decide +kernel

private theorem partSolo1287k2_26_4 : entry policySolo1287k2 26 28 45909 32617 5 1 = true := by decide +kernel

private theorem partSolo1287k2_26_5 : entry policySolo1287k2 26 28 32617 25524 5 1 = true := by decide +kernel

private theorem partSolo1287k2_26_6 : entry policySolo1287k2 26 28 25524 21184 5 1 = true := by decide +kernel

private theorem partSolo1287k2_26_7 : entry policySolo1287k2 26 28 21184 17971 5 1 = true := by decide +kernel

private theorem partSolo1287k2_26_8 : entry policySolo1287k2 26 28 17971 14319 5 0 = true := by decide +kernel

private theorem partSolo1287k2_26_9 : entry policySolo1287k2 26 28 14319 7590 4 0 = true := by decide +kernel

private theorem partSolo1287k2_26_10 : entry policySolo1287k2 26 28 7590 3700 2 0 = true := by decide +kernel

private theorem partSolo1287k2_26_11 : entry policySolo1287k2 26 28 3700 0 2 0 = true := by decide +kernel

theorem cSolo1287k2_26 : Covers policySolo1287k2 26 28 :=
  ChainAt.cons partSolo1287k2_26_0 (ChainAt.cons partSolo1287k2_26_1 (ChainAt.cons partSolo1287k2_26_2 (ChainAt.cons partSolo1287k2_26_3 (ChainAt.cons partSolo1287k2_26_4 (ChainAt.cons partSolo1287k2_26_5 (ChainAt.cons partSolo1287k2_26_6 (ChainAt.cons partSolo1287k2_26_7 (ChainAt.cons partSolo1287k2_26_8 (ChainAt.cons partSolo1287k2_26_9 (ChainAt.cons partSolo1287k2_26_10 (ChainAt.endAt partSolo1287k2_26_11)))))))))))

private theorem partSolo1287k2_29_0 : entry policySolo1287k2 29 30 254000 137824 2 1 = true := by decide +kernel

private theorem partSolo1287k2_29_1 : entry policySolo1287k2 29 30 137824 98405 3 1 = true := by decide +kernel

private theorem partSolo1287k2_29_2 : entry policySolo1287k2 29 30 98405 66514 4 1 = true := by decide +kernel

private theorem partSolo1287k2_29_3 : entry policySolo1287k2 29 30 66514 49256 5 1 = true := by decide +kernel

private theorem partSolo1287k2_29_4 : entry policySolo1287k2 29 30 49256 39811 6 1 = true := by decide +kernel

private theorem partSolo1287k2_29_5 : entry policySolo1287k2 29 30 39811 35076 6 1 = true := by decide +kernel

private theorem partSolo1287k2_29_6 : entry policySolo1287k2 29 30 35076 32484 5 0 = true := by decide +kernel

private theorem partSolo1287k2_29_7 : entry policySolo1287k2 29 30 32484 28717 5 0 = true := by decide +kernel

private theorem partSolo1287k2_29_8 : entry policySolo1287k2 29 30 28717 23049 5 0 = true := by decide +kernel

private theorem partSolo1287k2_29_9 : entry policySolo1287k2 29 30 23049 16350 4 0 = true := by decide +kernel

private theorem partSolo1287k2_29_10 : entry policySolo1287k2 29 30 16350 3808 4 0 = true := by decide +kernel

private theorem partSolo1287k2_29_11 : entry policySolo1287k2 29 30 3808 0 2 0 = true := by decide +kernel

theorem cSolo1287k2_29 : Covers policySolo1287k2 29 30 :=
  ChainAt.cons partSolo1287k2_29_0 (ChainAt.cons partSolo1287k2_29_1 (ChainAt.cons partSolo1287k2_29_2 (ChainAt.cons partSolo1287k2_29_3 (ChainAt.cons partSolo1287k2_29_4 (ChainAt.cons partSolo1287k2_29_5 (ChainAt.cons partSolo1287k2_29_6 (ChainAt.cons partSolo1287k2_29_7 (ChainAt.cons partSolo1287k2_29_8 (ChainAt.cons partSolo1287k2_29_9 (ChainAt.cons partSolo1287k2_29_10 (ChainAt.endAt partSolo1287k2_29_11)))))))))))

private theorem partSolo1287k2_31_0 : entry policySolo1287k2 31 35 254000 188969 2 1 = true := by decide +kernel

private theorem partSolo1287k2_31_1 : entry policySolo1287k2 31 35 188969 138009 3 1 = true := by decide +kernel

private theorem partSolo1287k2_31_2 : entry policySolo1287k2 31 35 138009 110985 4 1 = true := by decide +kernel

private theorem partSolo1287k2_31_3 : entry policySolo1287k2 31 35 110985 86941 5 1 = true := by decide +kernel

private theorem partSolo1287k2_31_4 : entry policySolo1287k2 31 35 86941 72912 6 1 = true := by decide +kernel

private theorem partSolo1287k2_31_5 : entry policySolo1287k2 31 35 72912 66220 7 1 = true := by decide +kernel

private theorem partSolo1287k2_31_6 : entry policySolo1287k2 31 35 66220 63539 6 0 = true := by decide +kernel

private theorem partSolo1287k2_31_7 : entry policySolo1287k2 31 35 63539 60648 6 0 = true := by decide +kernel

private theorem partSolo1287k2_31_8 : entry policySolo1287k2 31 35 60648 57603 6 0 = true := by decide +kernel

private theorem partSolo1287k2_31_9 : entry policySolo1287k2 31 35 57603 54368 6 0 = true := by decide +kernel

private theorem partSolo1287k2_31_10 : entry policySolo1287k2 31 35 54368 50869 6 0 = true := by decide +kernel

private theorem partSolo1287k2_31_11 : entry policySolo1287k2 31 35 50869 47047 6 0 = true := by decide +kernel

private theorem partSolo1287k2_31_12 : entry policySolo1287k2 31 35 47047 42710 6 0 = true := by decide +kernel

private theorem partSolo1287k2_31_13 : entry policySolo1287k2 31 35 42710 38462 5 0 = true := by decide +kernel

private theorem partSolo1287k2_31_14 : entry policySolo1287k2 31 35 38462 33225 5 0 = true := by decide +kernel

private theorem partSolo1287k2_31_15 : entry policySolo1287k2 31 35 33225 26426 5 0 = true := by decide +kernel

private theorem partSolo1287k2_31_16 : entry policySolo1287k2 31 35 26426 16580 5 0 = true := by decide +kernel

private theorem partSolo1287k2_31_17 : entry policySolo1287k2 31 35 16580 3155 4 0 = true := by decide +kernel

private theorem partSolo1287k2_31_18 : entry policySolo1287k2 31 35 3155 591 1 1 = true := by decide +kernel

private theorem partSolo1287k2_31_19 : entry policySolo1287k2 31 35 591 0 1 1 = true := by decide +kernel

theorem cSolo1287k2_31 : Covers policySolo1287k2 31 35 :=
  ChainAt.cons partSolo1287k2_31_0 (ChainAt.cons partSolo1287k2_31_1 (ChainAt.cons partSolo1287k2_31_2 (ChainAt.cons partSolo1287k2_31_3 (ChainAt.cons partSolo1287k2_31_4 (ChainAt.cons partSolo1287k2_31_5 (ChainAt.cons partSolo1287k2_31_6 (ChainAt.cons partSolo1287k2_31_7 (ChainAt.cons partSolo1287k2_31_8 (ChainAt.cons partSolo1287k2_31_9 (ChainAt.cons partSolo1287k2_31_10 (ChainAt.cons partSolo1287k2_31_11 (ChainAt.cons partSolo1287k2_31_12 (ChainAt.cons partSolo1287k2_31_13 (ChainAt.cons partSolo1287k2_31_14 (ChainAt.cons partSolo1287k2_31_15 (ChainAt.cons partSolo1287k2_31_16 (ChainAt.cons partSolo1287k2_31_17 (ChainAt.cons partSolo1287k2_31_18 (ChainAt.endAt partSolo1287k2_31_19)))))))))))))))))))

private theorem partSolo1287k2_36_0 : entry policySolo1287k2 36 42 254000 163563 4 1 = true := by decide +kernel

private theorem partSolo1287k2_36_1 : entry policySolo1287k2 36 42 163563 135276 5 0 = true := by decide +kernel

private theorem partSolo1287k2_36_2 : entry policySolo1287k2 36 42 135276 111557 6 0 = true := by decide +kernel

private theorem partSolo1287k2_36_3 : entry policySolo1287k2 36 42 111557 91906 5 0 = true := by decide +kernel

private theorem partSolo1287k2_36_4 : entry policySolo1287k2 36 42 91906 73786 5 0 = true := by decide +kernel

private theorem partSolo1287k2_36_5 : entry policySolo1287k2 36 42 73786 57728 5 0 = true := by decide +kernel

private theorem partSolo1287k2_36_6 : entry policySolo1287k2 36 42 57728 42998 5 0 = true := by decide +kernel

private theorem partSolo1287k2_36_7 : entry policySolo1287k2 36 42 42998 28269 5 0 = true := by decide +kernel

private theorem partSolo1287k2_36_8 : entry policySolo1287k2 36 42 28269 14793 4 0 = true := by decide +kernel

private theorem partSolo1287k2_36_9 : entry policySolo1287k2 36 42 14793 815 3 0 = true := by decide +kernel

private theorem partSolo1287k2_36_10 : entry policySolo1287k2 36 42 815 0 1 1 = true := by decide +kernel

theorem cSolo1287k2_36 : Covers policySolo1287k2 36 42 :=
  ChainAt.cons partSolo1287k2_36_0 (ChainAt.cons partSolo1287k2_36_1 (ChainAt.cons partSolo1287k2_36_2 (ChainAt.cons partSolo1287k2_36_3 (ChainAt.cons partSolo1287k2_36_4 (ChainAt.cons partSolo1287k2_36_5 (ChainAt.cons partSolo1287k2_36_6 (ChainAt.cons partSolo1287k2_36_7 (ChainAt.cons partSolo1287k2_36_8 (ChainAt.cons partSolo1287k2_36_9 (ChainAt.endAt partSolo1287k2_36_10))))))))))

theorem cSolo1287k2_43 : Covers policySolo1287k2 43 50 := by
  refine ⟨[(161704,3,0),
    (119294,4,0),
    (87698,4,0),
    (61013,4,0),
    (39413,4,0),
    (20327,4,0),
    (5171,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem cSolo1287k2_51 : Covers policySolo1287k2 51 59 := by
  refine ⟨[(184262,2,0),
    (131980,3,0),
    (84134,4,0),
    (59688,3,0),
    (40304,3,0),
    (23683,3,0),
    (7335,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem cSolo1287k2_60 : Covers policySolo1287k2 60 70 := by
  refine ⟨[(158044,2,0),
    (100849,3,0),
    (63131,3,0),
    (38818,3,0),
    (21149,3,0),
    (6659,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem cSolo1287k2_71 : Covers policySolo1287k2 71 79 := by
  refine ⟨[(133859,2,0),
    (75016,3,0),
    (40150,3,0),
    (19207,3,0),
    (4106,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSolo1287k2 : Table policySolo1287k2 2 79 := by
  intro h hh hm
  by_cases h2 : h ≤ 15
  · exact ⟨_,_,by omega,h2,cSolo1287k2_2⟩
  by_cases h16 : h ≤ 18
  · exact ⟨_,_,by omega,h16,cSolo1287k2_16⟩
  by_cases h19 : h ≤ 21
  · exact ⟨_,_,by omega,h19,cSolo1287k2_19⟩
  by_cases h22 : h ≤ 23
  · exact ⟨_,_,by omega,h22,cSolo1287k2_22⟩
  by_cases h24 : h ≤ 25
  · exact ⟨_,_,by omega,h24,cSolo1287k2_24⟩
  by_cases h26 : h ≤ 28
  · exact ⟨_,_,by omega,h26,cSolo1287k2_26⟩
  by_cases h29 : h ≤ 30
  · exact ⟨_,_,by omega,h29,cSolo1287k2_29⟩
  by_cases h31 : h ≤ 35
  · exact ⟨_,_,by omega,h31,cSolo1287k2_31⟩
  by_cases h36 : h ≤ 42
  · exact ⟨_,_,by omega,h36,cSolo1287k2_36⟩
  by_cases h43 : h ≤ 50
  · exact ⟨_,_,by omega,h43,cSolo1287k2_43⟩
  by_cases h51 : h ≤ 59
  · exact ⟨_,_,by omega,h51,cSolo1287k2_51⟩
  by_cases h60 : h ≤ 70
  · exact ⟨_,_,by omega,h60,cSolo1287k2_60⟩
  exact ⟨_,_,by omega,by omega,cSolo1287k2_71⟩

end Conjectures.Erdos272.ShortBound.Slope
