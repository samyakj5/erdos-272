module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1079 with witness sizes from 29 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1000k29 : Mid.Policy := ⟨1000, 1079, 8, 5, 9093, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo1000k29_29_0 : entry policySolo1000k29 29 30 254000 235500 1 1 = true := by decide +kernel

private theorem partSolo1000k29_29_1 : entry policySolo1000k29 29 30 235500 135687 2 1 = true := by decide +kernel

private theorem partSolo1000k29_29_2 : entry policySolo1000k29 29 30 135687 104184 3 1 = true := by decide +kernel

private theorem partSolo1000k29_29_3 : entry policySolo1000k29 29 30 104184 74164 4 1 = true := by decide +kernel

private theorem partSolo1000k29_29_4 : entry policySolo1000k29 29 30 74164 59137 5 1 = true := by decide +kernel

private theorem partSolo1000k29_29_5 : entry policySolo1000k29 29 30 59137 52909 5 1 = true := by decide +kernel

private theorem partSolo1000k29_29_6 : entry policySolo1000k29 29 30 52909 50258 5 1 = true := by decide +kernel

private theorem partSolo1000k29_29_7 : entry policySolo1000k29 29 30 50258 48590 6 1 = true := by decide +kernel

private theorem partSolo1000k29_29_8 : entry policySolo1000k29 29 30 48590 47205 5 0 = true := by decide +kernel

private theorem partSolo1000k29_29_9 : entry policySolo1000k29 29 30 47205 45290 5 0 = true := by decide +kernel

private theorem partSolo1000k29_29_10 : entry policySolo1000k29 29 30 45290 43024 5 0 = true := by decide +kernel

private theorem partSolo1000k29_29_11 : entry policySolo1000k29 29 30 43024 40108 5 0 = true := by decide +kernel

private theorem partSolo1000k29_29_12 : entry policySolo1000k29 29 30 40108 36601 5 0 = true := by decide +kernel

private theorem partSolo1000k29_29_13 : entry policySolo1000k29 29 30 36601 31773 5 0 = true := by decide +kernel

private theorem partSolo1000k29_29_14 : entry policySolo1000k29 29 30 31773 24920 5 0 = true := by decide +kernel

private theorem partSolo1000k29_29_15 : entry policySolo1000k29 29 30 24920 16897 4 0 = true := by decide +kernel

private theorem partSolo1000k29_29_16 : entry policySolo1000k29 29 30 16897 2956 4 0 = true := by decide +kernel

private theorem partSolo1000k29_29_17 : entry policySolo1000k29 29 30 2956 0 1 1 = true := by decide +kernel

theorem cSolo1000k29_29 : Covers policySolo1000k29 29 30 :=
  ChainAt.cons partSolo1000k29_29_0 (ChainAt.cons partSolo1000k29_29_1 (ChainAt.cons partSolo1000k29_29_2 (ChainAt.cons partSolo1000k29_29_3 (ChainAt.cons partSolo1000k29_29_4 (ChainAt.cons partSolo1000k29_29_5 (ChainAt.cons partSolo1000k29_29_6 (ChainAt.cons partSolo1000k29_29_7 (ChainAt.cons partSolo1000k29_29_8 (ChainAt.cons partSolo1000k29_29_9 (ChainAt.cons partSolo1000k29_29_10 (ChainAt.cons partSolo1000k29_29_11 (ChainAt.cons partSolo1000k29_29_12 (ChainAt.cons partSolo1000k29_29_13 (ChainAt.cons partSolo1000k29_29_14 (ChainAt.cons partSolo1000k29_29_15 (ChainAt.cons partSolo1000k29_29_16 (ChainAt.endAt partSolo1000k29_29_17)))))))))))))))))

private theorem partSolo1000k29_31_0 : entry policySolo1000k29 31 33 254000 170784 2 1 = true := by decide +kernel

private theorem partSolo1000k29_31_1 : entry policySolo1000k29 31 33 170784 129039 3 1 = true := by decide +kernel

private theorem partSolo1000k29_31_2 : entry policySolo1000k29 31 33 129039 109558 4 1 = true := by decide +kernel

private theorem partSolo1000k29_31_3 : entry policySolo1000k29 31 33 109558 86363 5 1 = true := by decide +kernel

private theorem partSolo1000k29_31_4 : entry policySolo1000k29 31 33 86363 78004 5 1 = true := by decide +kernel

private theorem partSolo1000k29_31_5 : entry policySolo1000k29 31 33 78004 72916 5 0 = true := by decide +kernel

private theorem partSolo1000k29_31_6 : entry policySolo1000k29 31 33 72916 67747 5 0 = true := by decide +kernel

private theorem partSolo1000k29_31_7 : entry policySolo1000k29 31 33 67747 62480 5 0 = true := by decide +kernel

private theorem partSolo1000k29_31_8 : entry policySolo1000k29 31 33 62480 57165 5 0 = true := by decide +kernel

private theorem partSolo1000k29_31_9 : entry policySolo1000k29 31 33 57165 51437 5 0 = true := by decide +kernel

private theorem partSolo1000k29_31_10 : entry policySolo1000k29 31 33 51437 45138 5 0 = true := by decide +kernel

private theorem partSolo1000k29_31_11 : entry policySolo1000k29 31 33 45138 38159 5 0 = true := by decide +kernel

private theorem partSolo1000k29_31_12 : entry policySolo1000k29 31 33 38159 29602 5 0 = true := by decide +kernel

private theorem partSolo1000k29_31_13 : entry policySolo1000k29 31 33 29602 20822 4 0 = true := by decide +kernel

private theorem partSolo1000k29_31_14 : entry policySolo1000k29 31 33 20822 7916 4 0 = true := by decide +kernel

private theorem partSolo1000k29_31_15 : entry policySolo1000k29 31 33 7916 0 2 0 = true := by decide +kernel

theorem cSolo1000k29_31 : Covers policySolo1000k29 31 33 :=
  ChainAt.cons partSolo1000k29_31_0 (ChainAt.cons partSolo1000k29_31_1 (ChainAt.cons partSolo1000k29_31_2 (ChainAt.cons partSolo1000k29_31_3 (ChainAt.cons partSolo1000k29_31_4 (ChainAt.cons partSolo1000k29_31_5 (ChainAt.cons partSolo1000k29_31_6 (ChainAt.cons partSolo1000k29_31_7 (ChainAt.cons partSolo1000k29_31_8 (ChainAt.cons partSolo1000k29_31_9 (ChainAt.cons partSolo1000k29_31_10 (ChainAt.cons partSolo1000k29_31_11 (ChainAt.cons partSolo1000k29_31_12 (ChainAt.cons partSolo1000k29_31_13 (ChainAt.cons partSolo1000k29_31_14 (ChainAt.endAt partSolo1000k29_31_15)))))))))))))))

theorem tableSolo1000k29 : Table policySolo1000k29 29 33 := by
  intro h hh hm
  by_cases h29 : h ≤ 30
  · exact ⟨_,_,by omega,h29,cSolo1000k29_29⟩
  exact ⟨_,_,by omega,by omega,cSolo1000k29_31⟩

end Conjectures.Erdos272.ShortBound.HitCheck
