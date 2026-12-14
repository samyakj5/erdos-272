module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove10b13n604k27 : Mid.Policy := ⟨604, 631, 27, 14, 13409, 94810, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove10b13n604k27_27_0 : entry policyMangrove10b13n604k27 27 27 254000 188303 1 1 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_1 : entry policyMangrove10b13n604k27 27 27 188303 118349 2 1 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_2 : entry policyMangrove10b13n604k27 27 27 118349 86969 3 1 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_3 : entry policyMangrove10b13n604k27 27 27 86969 64472 4 998 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_4 : entry policyMangrove10b13n604k27 27 27 64472 56338 4 998 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_5 : entry policyMangrove10b13n604k27 27 27 56338 51075 5 998 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_6 : entry policyMangrove10b13n604k27 27 27 51075 48536 5 998 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_7 : entry policyMangrove10b13n604k27 27 27 48536 47394 5 998 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_8 : entry policyMangrove10b13n604k27 27 27 47394 46289 5 998 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_9 : entry policyMangrove10b13n604k27 27 27 46289 45418 5 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_10 : entry policyMangrove10b13n604k27 27 27 45418 44507 5 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_11 : entry policyMangrove10b13n604k27 27 27 44507 42954 5 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_12 : entry policyMangrove10b13n604k27 27 27 42954 41322 5 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_13 : entry policyMangrove10b13n604k27 27 27 41322 39571 5 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_14 : entry policyMangrove10b13n604k27 27 27 39571 37626 4 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_15 : entry policyMangrove10b13n604k27 27 27 37626 35278 4 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_16 : entry policyMangrove10b13n604k27 27 27 35278 32501 4 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_17 : entry policyMangrove10b13n604k27 27 27 32501 28403 4 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_18 : entry policyMangrove10b13n604k27 27 27 28403 22441 4 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_19 : entry policyMangrove10b13n604k27 27 27 22441 13782 4 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_20 : entry policyMangrove10b13n604k27 27 27 13782 899 3 0 = true := by decide +kernel

private theorem partMangrove10b13n604k27_27_21 : entry policyMangrove10b13n604k27 27 27 899 0 1 1 = true := by decide +kernel

theorem cMangrove10b13n604k27_27 : Covers policyMangrove10b13n604k27 27 27 :=
  ChainAt.cons partMangrove10b13n604k27_27_0 (ChainAt.cons partMangrove10b13n604k27_27_1 (ChainAt.cons partMangrove10b13n604k27_27_2 (ChainAt.cons partMangrove10b13n604k27_27_3 (ChainAt.cons partMangrove10b13n604k27_27_4 (ChainAt.cons partMangrove10b13n604k27_27_5 (ChainAt.cons partMangrove10b13n604k27_27_6 (ChainAt.cons partMangrove10b13n604k27_27_7 (ChainAt.cons partMangrove10b13n604k27_27_8 (ChainAt.cons partMangrove10b13n604k27_27_9 (ChainAt.cons partMangrove10b13n604k27_27_10 (ChainAt.cons partMangrove10b13n604k27_27_11 (ChainAt.cons partMangrove10b13n604k27_27_12 (ChainAt.cons partMangrove10b13n604k27_27_13 (ChainAt.cons partMangrove10b13n604k27_27_14 (ChainAt.cons partMangrove10b13n604k27_27_15 (ChainAt.cons partMangrove10b13n604k27_27_16 (ChainAt.cons partMangrove10b13n604k27_27_17 (ChainAt.cons partMangrove10b13n604k27_27_18 (ChainAt.cons partMangrove10b13n604k27_27_19 (ChainAt.cons partMangrove10b13n604k27_27_20 (ChainAt.endAt partMangrove10b13n604k27_27_21)))))))))))))))))))))

theorem tableMangrove10b13n604k27 : Table policyMangrove10b13n604k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove10b13n604k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
