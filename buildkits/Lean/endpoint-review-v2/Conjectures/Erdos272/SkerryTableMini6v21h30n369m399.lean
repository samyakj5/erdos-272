module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 6 and an avoider of size between 21 and 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini6v21h30n369m399_0 : entry 369 399 30 6735 86082 6 6 21 254000 132958 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_1 : entry 369 399 30 6735 86082 6 6 21 132958 69444 1 2 732603 0 1000000 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_2 : entry 369 399 30 6735 86082 6 6 21 69444 45652 1 3 530379 0 1000000 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_3 : entry 369 399 30 6735 86082 6 6 21 45652 36066 1 4 430661 0 1000000 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_4 : entry 369 399 30 6735 86082 6 6 21 36066 31892 1 4 383156 0 1000000 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_5 : entry 369 399 30 6735 86082 6 6 21 31892 30070 1 4 360501 0 1000000 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_7 : entry 369 399 30 6735 86082 6 6 21 30070 26353 1 4 350149 0 31033 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_9 : entry 369 399 30 6735 86082 6 6 21 26353 19046 2 4 328007 0 15516 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_10 : entry 369 399 30 6735 86082 6 6 21 19046 6652 2 4 279349 0 15516 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_11 : entry 369 399 30 6735 86082 6 6 21 6652 0 2 5 166454 0 15516 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_12 : entry 369 399 30 6735 86082 6 6 21 26353 20119 2 4 292018 15516 31033 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_13 : entry 369 399 30 6735 86082 6 6 21 20119 10659 2 4 241751 15516 31033 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_14 : entry 369 399 30 6735 86082 6 6 21 10659 0 2 5 127684 15516 31033 = true := by
  decide +kernel

private theorem chainMini6v21h30n369m399_8 : ChainAt 369 399 30 6735 86082 6 6 21 26353 0 31033 :=
  ChainAt.split (mid:=15516) (ChainAt.cons partMini6v21h30n369m399_9 (ChainAt.cons partMini6v21h30n369m399_10 (ChainAt.endAt partMini6v21h30n369m399_11))) (ChainAt.cons partMini6v21h30n369m399_12 (ChainAt.cons partMini6v21h30n369m399_13 (ChainAt.endAt partMini6v21h30n369m399_14)))

private theorem partMini6v21h30n369m399_15 : entry 369 399 30 6735 86082 6 6 21 30070 27399 1 4 277631 31033 1000000 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_17 : entry 369 399 30 6735 86082 6 6 21 27399 21432 2 4 254579 31033 43711 = true := by
  decide +kernel

private theorem partMini6v21h30n369m399_18 : entry 369 399 30 6735 86082 6 6 21 21432 11880 2 4 191291 31033 43711 = true := by
  decide +kernel

private theorem chainMini6v21h30n369m399_19 : ChainAt 369 399 30 6735 86082 6 6 21 11880 31033 43711 :=
  ChainAt.close (by decide +kernel : min 43711 (Maple.exteriorCost 11880) < 31033)

private theorem partMini6v21h30n369m399_20 : entry 369 399 30 6735 86082 6 6 21 27399 19683 2 5 202238 43711 1000000 = true := by
  decide +kernel

private theorem chainMini6v21h30n369m399_21 : ChainAt 369 399 30 6735 86082 6 6 21 19683 43711 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 19683) < 43711)

private theorem chainMini6v21h30n369m399_16 : ChainAt 369 399 30 6735 86082 6 6 21 27399 31033 1000000 :=
  ChainAt.split (mid:=43711) (ChainAt.cons partMini6v21h30n369m399_17 (ChainAt.cons partMini6v21h30n369m399_18 (chainMini6v21h30n369m399_19))) (ChainAt.cons partMini6v21h30n369m399_20 (chainMini6v21h30n369m399_21))

private theorem chainMini6v21h30n369m399_6 : ChainAt 369 399 30 6735 86082 6 6 21 30070 0 1000000 :=
  ChainAt.split (mid:=31033) (ChainAt.cons partMini6v21h30n369m399_7 (chainMini6v21h30n369m399_8)) (ChainAt.cons partMini6v21h30n369m399_15 (chainMini6v21h30n369m399_16))

theorem coverMini6v21h30n369m399 : Covers 369 399 30 6735 86082 6 6 21 :=
  ChainAt.cons partMini6v21h30n369m399_0 (ChainAt.cons partMini6v21h30n369m399_1 (ChainAt.cons partMini6v21h30n369m399_2 (ChainAt.cons partMini6v21h30n369m399_3 (ChainAt.cons partMini6v21h30n369m399_4 (ChainAt.cons partMini6v21h30n369m399_5 (chainMini6v21h30n369m399_6))))))

private theorem gainMini6v21h30n369m399 : WorstPoint.Gram.checkGain false 6 5331 369 31 = true := by
  decide +kernel

private theorem tollMini6v21h30n369m399 : PairRay.CrestPrime.toll 369 399 6 399 ≤ 6735*369 := by
  decide +kernel

theorem rangeMini6v21h30n369m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 369 ≤ n) (hM : n ≤ 399)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 21 ≤ B.card) (hB : B.card ≤ 30) :
    F.card ≤ szabo n :=
  finish (N:=369) (M:=399) (k:=6) (H:=6) (p:=6735) (L:=86082) (m:=30) (v:=21) (P:=5331)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini6v21h30n369m399 (by decide) gainMini6v21h30n369m399
    (by decide) (by decide) coverMini6v21h30n369m399

end Conjectures.Erdos272.ShortBound.Skerry
