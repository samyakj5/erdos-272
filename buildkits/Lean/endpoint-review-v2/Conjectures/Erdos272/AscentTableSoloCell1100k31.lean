module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 31 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k31 : Mid.Policy := ⟨1100, 1199, 7, 5, 10836, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1100k31_31_0 : entry policySoloCell1100k31 31 33 254000 155843 3 1 = true := by decide +kernel

private theorem partSoloCell1100k31_31_1 : entry policySoloCell1100k31 31 33 155843 129252 4 1 = true := by decide +kernel

private theorem partSoloCell1100k31_31_2 : entry policySoloCell1100k31 31 33 129252 116893 5 1 = true := by decide +kernel

private theorem partSoloCell1100k31_31_3 : entry policySoloCell1100k31 31 33 116893 101033 6 1 = true := by decide +kernel

private theorem partSoloCell1100k31_31_4 : entry policySoloCell1100k31 31 33 101033 92307 6 1 = true := by decide +kernel

private theorem partSoloCell1100k31_31_5 : entry policySoloCell1100k31 31 33 92307 88709 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_6 : entry policySoloCell1100k31 31 33 88709 85229 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_7 : entry policySoloCell1100k31 31 33 85229 81884 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_8 : entry policySoloCell1100k31 31 33 81884 78587 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_9 : entry policySoloCell1100k31 31 33 78587 75381 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_10 : entry policySoloCell1100k31 31 33 75381 72081 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_11 : entry policySoloCell1100k31 31 33 72081 68818 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_12 : entry policySoloCell1100k31 31 33 68818 65426 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_13 : entry policySoloCell1100k31 31 33 65426 62007 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_14 : entry policySoloCell1100k31 31 33 62007 58397 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_15 : entry policySoloCell1100k31 31 33 58397 54619 6 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_16 : entry policySoloCell1100k31 31 33 54619 51326 5 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_17 : entry policySoloCell1100k31 31 33 51326 47588 5 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_18 : entry policySoloCell1100k31 31 33 47588 43369 5 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_19 : entry policySoloCell1100k31 31 33 43369 38048 5 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_20 : entry policySoloCell1100k31 31 33 38048 31329 5 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_21 : entry policySoloCell1100k31 31 33 31329 22458 5 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_22 : entry policySoloCell1100k31 31 33 22458 12122 4 0 = true := by decide +kernel

private theorem partSoloCell1100k31_31_23 : entry policySoloCell1100k31 31 33 12122 0 3 0 = true := by decide +kernel

theorem cSoloCell1100k31_31 : Covers policySoloCell1100k31 31 33 :=
  ChainAt.cons partSoloCell1100k31_31_0 (ChainAt.cons partSoloCell1100k31_31_1 (ChainAt.cons partSoloCell1100k31_31_2 (ChainAt.cons partSoloCell1100k31_31_3 (ChainAt.cons partSoloCell1100k31_31_4 (ChainAt.cons partSoloCell1100k31_31_5 (ChainAt.cons partSoloCell1100k31_31_6 (ChainAt.cons partSoloCell1100k31_31_7 (ChainAt.cons partSoloCell1100k31_31_8 (ChainAt.cons partSoloCell1100k31_31_9 (ChainAt.cons partSoloCell1100k31_31_10 (ChainAt.cons partSoloCell1100k31_31_11 (ChainAt.cons partSoloCell1100k31_31_12 (ChainAt.cons partSoloCell1100k31_31_13 (ChainAt.cons partSoloCell1100k31_31_14 (ChainAt.cons partSoloCell1100k31_31_15 (ChainAt.cons partSoloCell1100k31_31_16 (ChainAt.cons partSoloCell1100k31_31_17 (ChainAt.cons partSoloCell1100k31_31_18 (ChainAt.cons partSoloCell1100k31_31_19 (ChainAt.cons partSoloCell1100k31_31_20 (ChainAt.cons partSoloCell1100k31_31_21 (ChainAt.cons partSoloCell1100k31_31_22 (ChainAt.endAt partSoloCell1100k31_31_23)))))))))))))))))))))))

theorem tableSoloCell1100k31 : Table policySoloCell1100k31 31 33 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSoloCell1100k31_31⟩

end Conjectures.Erdos272.ShortBound.Ascent
