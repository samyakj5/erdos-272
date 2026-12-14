module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 999 with witness sizes from 37 to 44. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k37 : Mid.Policy := ⟨900, 999, 8, 5, 11439, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo900k37_37_0 : entry policySolo900k37 37 42 254000 185985 4 2 = true := by decide +kernel

private theorem partSolo900k37_37_1 : entry policySolo900k37 37 42 185985 173076 6 2 = true := by decide +kernel

private theorem partSolo900k37_37_2 : entry policySolo900k37 37 42 173076 165720 6 2 = true := by decide +kernel

private theorem partSolo900k37_37_3 : entry policySolo900k37 37 42 165720 161755 6 2 = true := by decide +kernel

private theorem partSolo900k37_37_4 : entry policySolo900k37 37 42 161755 159195 6 2 = true := by decide +kernel

private theorem partSolo900k37_37_5 : entry policySolo900k37 37 42 159195 147268 5 4 = true := by decide +kernel

private theorem partSolo900k37_37_6 : entry policySolo900k37 37 42 147268 139602 6 4 = true := by decide +kernel

private theorem partSolo900k37_37_7 : entry policySolo900k37 37 42 139602 129471 6 6 = true := by decide +kernel

private theorem partSolo900k37_37_8 : entry policySolo900k37 37 42 129471 118249 6 9 = true := by decide +kernel

private theorem partSolo900k37_37_9 : entry policySolo900k37 37 42 118249 110599 5 6 = true := by decide +kernel

private theorem partSolo900k37_37_10 : entry policySolo900k37 37 42 110599 102040 6 6 = true := by decide +kernel

private theorem partSolo900k37_37_11 : entry policySolo900k37 37 42 102040 95879 6 6 = true := by decide +kernel

private theorem partSolo900k37_37_12 : entry policySolo900k37 37 42 95879 87519 5 9 = true := by decide +kernel

private theorem partSolo900k37_37_13 : entry policySolo900k37 37 42 87519 81026 5 9 = true := by decide +kernel

private theorem partSolo900k37_37_14 : entry policySolo900k37 37 42 81026 75217 5 9 = true := by decide +kernel

private theorem partSolo900k37_37_15 : entry policySolo900k37 37 42 75217 68273 5 14 = true := by decide +kernel

private theorem partSolo900k37_37_16 : entry policySolo900k37 37 42 68273 63044 5 14 = true := by decide +kernel

private theorem partSolo900k37_37_17 : entry policySolo900k37 37 42 63044 57163 5 21 = true := by decide +kernel

private theorem partSolo900k37_37_18 : entry policySolo900k37 37 42 57163 52066 5 21 = true := by decide +kernel

private theorem partSolo900k37_37_19 : entry policySolo900k37 37 42 52066 47907 5 14 = true := by decide +kernel

private theorem partSolo900k37_37_20 : entry policySolo900k37 37 42 47907 44460 5 14 = true := by decide +kernel

private theorem partSolo900k37_37_21 : entry policySolo900k37 37 42 44460 41608 5 14 = true := by decide +kernel

private theorem partSolo900k37_37_22 : entry policySolo900k37 37 42 41608 39242 5 9 = true := by decide +kernel

private theorem partSolo900k37_37_23 : entry policySolo900k37 37 42 39242 37031 5 9 = true := by decide +kernel

private theorem partSolo900k37_37_24 : entry policySolo900k37 37 42 37031 31813 5 21 = true := by decide +kernel

private theorem partSolo900k37_37_25 : entry policySolo900k37 37 42 31813 26946 5 21 = true := by decide +kernel

private theorem partSolo900k37_37_26 : entry policySolo900k37 37 42 26946 21995 5 14 = true := by decide +kernel

private theorem partSolo900k37_37_27 : entry policySolo900k37 37 42 21995 17663 4 14 = true := by decide +kernel

private theorem partSolo900k37_37_28 : entry policySolo900k37 37 42 17663 12478 4 14 = true := by decide +kernel

private theorem partSolo900k37_37_29 : entry policySolo900k37 37 42 12478 5876 4 14 = true := by decide +kernel

private theorem partSolo900k37_37_30 : entry policySolo900k37 37 42 5876 605 3 9 = true := by decide +kernel

private theorem partSolo900k37_37_31 : entry policySolo900k37 37 42 605 0 1 2 = true := by decide +kernel

theorem cSolo900k37_37 : Covers policySolo900k37 37 42 :=
  ChainAt.cons partSolo900k37_37_0 (ChainAt.cons partSolo900k37_37_1 (ChainAt.cons partSolo900k37_37_2 (ChainAt.cons partSolo900k37_37_3 (ChainAt.cons partSolo900k37_37_4 (ChainAt.cons partSolo900k37_37_5 (ChainAt.cons partSolo900k37_37_6 (ChainAt.cons partSolo900k37_37_7 (ChainAt.cons partSolo900k37_37_8 (ChainAt.cons partSolo900k37_37_9 (ChainAt.cons partSolo900k37_37_10 (ChainAt.cons partSolo900k37_37_11 (ChainAt.cons partSolo900k37_37_12 (ChainAt.cons partSolo900k37_37_13 (ChainAt.cons partSolo900k37_37_14 (ChainAt.cons partSolo900k37_37_15 (ChainAt.cons partSolo900k37_37_16 (ChainAt.cons partSolo900k37_37_17 (ChainAt.cons partSolo900k37_37_18 (ChainAt.cons partSolo900k37_37_19 (ChainAt.cons partSolo900k37_37_20 (ChainAt.cons partSolo900k37_37_21 (ChainAt.cons partSolo900k37_37_22 (ChainAt.cons partSolo900k37_37_23 (ChainAt.cons partSolo900k37_37_24 (ChainAt.cons partSolo900k37_37_25 (ChainAt.cons partSolo900k37_37_26 (ChainAt.cons partSolo900k37_37_27 (ChainAt.cons partSolo900k37_37_28 (ChainAt.cons partSolo900k37_37_29 (ChainAt.cons partSolo900k37_37_30 (ChainAt.endAt partSolo900k37_37_31)))))))))))))))))))))))))))))))

theorem cSolo900k37_43 : Covers policySolo900k37 43 44 := by
  refine ⟨[(153977,4,2),
    (128431,5,2),
    (116895,5,2),
    (104713,5,2),
    (97545,5,2),
    (93368,5,2),
    (90839,5,2),
    (72172,5,4),
    (59344,5,4),
    (51138,5,4),
    (45909,5,4),
    (42431,5,4),
    (34278,5,6),
    (29040,4,6),
    (24624,4,6),
    (20850,4,6),
    (13084,4,9),
    (7110,3,9),
    (3134,3,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo900k37 : Table policySolo900k37 37 44 := by
  intro h hh hm
  by_cases h37 : h ≤ 42
  · exact ⟨_,_,by omega,h37,cSolo900k37_37⟩
  exact ⟨_,_,by omega,by omega,cSolo900k37_43⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
