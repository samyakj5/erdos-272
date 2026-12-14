module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1117 through 1150 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1117k27 : Mid.Policy := ⟨1117, 1150, 7, 5, 9959, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1117k27_27_0 : entry policySoloCell1117k27 27 27 254000 230735 1 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_1 : entry policySoloCell1117k27 27 27 230735 131728 2 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_2 : entry policySoloCell1117k27 27 27 131728 100029 3 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_3 : entry policySoloCell1117k27 27 27 100029 68366 4 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_4 : entry policySoloCell1117k27 27 27 68366 52738 5 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_5 : entry policySoloCell1117k27 27 27 52738 45728 5 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_6 : entry policySoloCell1117k27 27 27 45728 42467 5 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_7 : entry policySoloCell1117k27 27 27 42467 40335 6 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_8 : entry policySoloCell1117k27 27 27 40335 39021 6 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_9 : entry policySoloCell1117k27 27 27 39021 38166 6 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_10 : entry policySoloCell1117k27 27 27 38166 37720 6 1 = true := by decide +kernel

private theorem partSoloCell1117k27_27_11 : entry policySoloCell1117k27 27 27 37720 37335 5 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_12 : entry policySoloCell1117k27 27 27 37335 36591 5 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_13 : entry policySoloCell1117k27 27 27 36591 35568 5 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_14 : entry policySoloCell1117k27 27 27 35568 34175 5 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_15 : entry policySoloCell1117k27 27 27 34175 32246 5 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_16 : entry policySoloCell1117k27 27 27 32246 29103 5 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_17 : entry policySoloCell1117k27 27 27 29103 24326 5 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_18 : entry policySoloCell1117k27 27 27 24326 18332 4 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_19 : entry policySoloCell1117k27 27 27 18332 7246 4 0 = true := by decide +kernel

private theorem partSoloCell1117k27_27_20 : entry policySoloCell1117k27 27 27 7246 0 2 0 = true := by decide +kernel

theorem cSoloCell1117k27_27 : Covers policySoloCell1117k27 27 27 :=
  ChainAt.cons partSoloCell1117k27_27_0 (ChainAt.cons partSoloCell1117k27_27_1 (ChainAt.cons partSoloCell1117k27_27_2 (ChainAt.cons partSoloCell1117k27_27_3 (ChainAt.cons partSoloCell1117k27_27_4 (ChainAt.cons partSoloCell1117k27_27_5 (ChainAt.cons partSoloCell1117k27_27_6 (ChainAt.cons partSoloCell1117k27_27_7 (ChainAt.cons partSoloCell1117k27_27_8 (ChainAt.cons partSoloCell1117k27_27_9 (ChainAt.cons partSoloCell1117k27_27_10 (ChainAt.cons partSoloCell1117k27_27_11 (ChainAt.cons partSoloCell1117k27_27_12 (ChainAt.cons partSoloCell1117k27_27_13 (ChainAt.cons partSoloCell1117k27_27_14 (ChainAt.cons partSoloCell1117k27_27_15 (ChainAt.cons partSoloCell1117k27_27_16 (ChainAt.cons partSoloCell1117k27_27_17 (ChainAt.cons partSoloCell1117k27_27_18 (ChainAt.cons partSoloCell1117k27_27_19 (ChainAt.endAt partSoloCell1117k27_27_20))))))))))))))))))))

theorem tableSoloCell1117k27 : Table policySoloCell1117k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSoloCell1117k27_27⟩

end Conjectures.Erdos272.ShortBound.Ascent
