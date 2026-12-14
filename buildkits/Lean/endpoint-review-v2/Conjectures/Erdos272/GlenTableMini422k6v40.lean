module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 6 and 6 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini422k6v40_0 : entry 422 449 44 6023 86150 6 6 40 254000 92945 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini422k6v40_1 : entry 422 449 44 6023 86150 6 6 40 92945 52137 1 4 612238 0 1000000 = true := by
  decide +kernel

private theorem partMini422k6v40_2 : entry 422 449 44 6023 86150 6 6 40 52137 43053 1 5 459171 0 1000000 = true := by
  decide +kernel

private theorem partMini422k6v40_3 : entry 422 449 44 6023 86150 6 6 40 43053 40882 1 5 417485 0 1000000 = true := by
  decide +kernel

private theorem partMini422k6v40_5 : entry 422 449 44 6023 86150 6 6 40 40882 37485 1 5 406886 0 42706 = true := by
  decide +kernel

private theorem partMini422k6v40_7 : entry 422 449 44 6023 86150 6 6 40 37485 35402 1 6 389721 0 21353 = true := by
  decide +kernel

private theorem partMini422k6v40_8 : entry 422 449 44 6023 86150 6 6 40 35402 33301 2 6 378809 0 21353 = true := by
  decide +kernel

private theorem partMini422k6v40_9 : entry 422 449 44 6023 86150 6 6 40 33301 30394 2 6 367472 0 21353 = true := by
  decide +kernel

private theorem partMini422k6v40_10 : entry 422 449 44 6023 86150 6 6 40 30394 25991 2 7 351178 0 21353 = true := by
  decide +kernel

private theorem partMini422k6v40_11 : entry 422 449 44 6023 86150 6 6 40 25991 18974 2 7 324935 0 21353 = true := by
  decide +kernel

private theorem partMini422k6v40_12 : entry 422 449 44 6023 86150 6 6 40 18974 7979 2 7 277993 0 21353 = true := by
  decide +kernel

private theorem partMini422k6v40_13 : entry 422 449 44 6023 86150 6 6 40 7979 0 2 7 181151 0 21353 = true := by
  decide +kernel

private theorem partMini422k6v40_15 : entry 422 449 44 6023 86150 6 6 40 37485 34070 2 6 352015 21353 32029 = true := by
  decide +kernel

private theorem partMini422k6v40_16 : entry 422 449 44 6023 86150 6 6 40 34070 28988 2 6 330497 21353 32029 = true := by
  decide +kernel

private theorem partMini422k6v40_17 : entry 422 449 44 6023 86150 6 6 40 28988 21241 2 6 295335 21353 32029 = true := by
  decide +kernel

private theorem partMini422k6v40_18 : entry 422 449 44 6023 86150 6 6 40 21241 10298 2 7 230527 21353 32029 = true := by
  decide +kernel

private theorem chainMini422k6v40_19 : ChainAt 422 449 44 6023 86150 6 6 40 10298 21353 32029 :=
  ChainAt.close (by decide +kernel : min 32029 (Maple.exteriorCost 10298) < 21353)

private theorem partMini422k6v40_20 : entry 422 449 44 6023 86150 6 6 40 37485 34509 2 6 329331 32029 42706 = true := by
  decide +kernel

private theorem partMini422k6v40_21 : entry 422 449 44 6023 86150 6 6 40 34509 29896 2 6 308398 32029 42706 = true := by
  decide +kernel

private theorem partMini422k6v40_22 : entry 422 449 44 6023 86150 6 6 40 29896 22827 2 6 272336 32029 42706 = true := by
  decide +kernel

private theorem partMini422k6v40_23 : entry 422 449 44 6023 86150 6 6 40 22827 12979 2 7 202684 32029 42706 = true := by
  decide +kernel

private theorem chainMini422k6v40_24 : ChainAt 422 449 44 6023 86150 6 6 40 12979 32029 42706 :=
  ChainAt.close (by decide +kernel : min 42706 (Maple.exteriorCost 12979) < 32029)

private theorem chainMini422k6v40_14 : ChainAt 422 449 44 6023 86150 6 6 40 37485 21353 42706 :=
  ChainAt.split (mid:=32029) (ChainAt.cons partMini422k6v40_15 (ChainAt.cons partMini422k6v40_16 (ChainAt.cons partMini422k6v40_17 (ChainAt.cons partMini422k6v40_18 (chainMini422k6v40_19))))) (ChainAt.cons partMini422k6v40_20 (ChainAt.cons partMini422k6v40_21 (ChainAt.cons partMini422k6v40_22 (ChainAt.cons partMini422k6v40_23 (chainMini422k6v40_24)))))

private theorem chainMini422k6v40_6 : ChainAt 422 449 44 6023 86150 6 6 40 37485 0 42706 :=
  ChainAt.split (mid:=21353) (ChainAt.cons partMini422k6v40_7 (ChainAt.cons partMini422k6v40_8 (ChainAt.cons partMini422k6v40_9 (ChainAt.cons partMini422k6v40_10 (ChainAt.cons partMini422k6v40_11 (ChainAt.cons partMini422k6v40_12 (ChainAt.endAt partMini422k6v40_13))))))) (chainMini422k6v40_14)

private theorem partMini422k6v40_25 : entry 422 449 44 6023 86150 6 6 40 40882 38464 1 6 327943 42706 1000000 = true := by
  decide +kernel

private theorem partMini422k6v40_28 : entry 422 449 44 6023 86150 6 6 40 38464 35474 2 6 310287 42706 52064 = true := by
  decide +kernel

private theorem partMini422k6v40_29 : entry 422 449 44 6023 86150 6 6 40 35474 30570 2 6 286677 42706 52064 = true := by
  decide +kernel

private theorem partMini422k6v40_30 : entry 422 449 44 6023 86150 6 6 40 30570 23418 2 6 241909 42706 52064 = true := by
  decide +kernel

private theorem partMini422k6v40_31 : entry 422 449 44 6023 86150 6 6 40 23418 11826 2 7 145625 42706 52064 = true := by
  decide +kernel

private theorem chainMini422k6v40_32 : ChainAt 422 449 44 6023 86150 6 6 40 11826 42706 52064 :=
  ChainAt.close (by decide +kernel : min 52064 (Maple.exteriorCost 11826) < 42706)

private theorem partMini422k6v40_33 : entry 422 449 44 6023 86150 6 6 40 38464 35112 2 6 283559 52064 61423 = true := by
  decide +kernel

private theorem partMini422k6v40_34 : entry 422 449 44 6023 86150 6 6 40 35112 29700 2 6 252126 52064 61423 = true := by
  decide +kernel

private theorem partMini422k6v40_35 : entry 422 449 44 6023 86150 6 6 40 29700 21468 2 6 186408 52064 61423 = true := by
  decide +kernel

private theorem chainMini422k6v40_36 : ChainAt 422 449 44 6023 86150 6 6 40 21468 52064 61423 :=
  ChainAt.close (by decide +kernel : min 61423 (Maple.exteriorCost 21468) < 52064)

private theorem chainMini422k6v40_27 : ChainAt 422 449 44 6023 86150 6 6 40 38464 42706 61423 :=
  ChainAt.split (mid:=52064) (ChainAt.cons partMini422k6v40_28 (ChainAt.cons partMini422k6v40_29 (ChainAt.cons partMini422k6v40_30 (ChainAt.cons partMini422k6v40_31 (chainMini422k6v40_32))))) (ChainAt.cons partMini422k6v40_33 (ChainAt.cons partMini422k6v40_34 (ChainAt.cons partMini422k6v40_35 (chainMini422k6v40_36))))

private theorem partMini422k6v40_37 : entry 422 449 44 6023 86150 6 6 40 38464 36311 1 6 250425 61423 1000000 = true := by
  decide +kernel

private theorem partMini422k6v40_38 : entry 422 449 44 6023 86150 6 6 40 36311 32254 2 6 225697 61423 1000000 = true := by
  decide +kernel

private theorem partMini422k6v40_39 : entry 422 449 44 6023 86150 6 6 40 32254 23335 2 7 163637 61423 1000000 = true := by
  decide +kernel

private theorem chainMini422k6v40_40 : ChainAt 422 449 44 6023 86150 6 6 40 23335 61423 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23335) < 61423)

private theorem chainMini422k6v40_26 : ChainAt 422 449 44 6023 86150 6 6 40 38464 42706 1000000 :=
  ChainAt.split (mid:=61423) (chainMini422k6v40_27) (ChainAt.cons partMini422k6v40_37 (ChainAt.cons partMini422k6v40_38 (ChainAt.cons partMini422k6v40_39 (chainMini422k6v40_40))))

private theorem chainMini422k6v40_4 : ChainAt 422 449 44 6023 86150 6 6 40 40882 0 1000000 :=
  ChainAt.split (mid:=42706) (ChainAt.cons partMini422k6v40_5 (chainMini422k6v40_6)) (ChainAt.cons partMini422k6v40_25 (chainMini422k6v40_26))

theorem coverMini422k6v40 : Covers 422 449 44 6023 86150 6 6 40 :=
  ChainAt.cons partMini422k6v40_0 (ChainAt.cons partMini422k6v40_1 (ChainAt.cons partMini422k6v40_2 (ChainAt.cons partMini422k6v40_3 (chainMini422k6v40_4))))


private theorem gainMini422k6v40 : WorstPoint.Gram.checkGain false 6 5470 422 28 = true := by
  decide +kernel

private theorem tollMini422k6v40 : PairRay.CrestPrime.toll 422 449 6 449 ≤ 6023*422 := by
  decide +kernel

theorem rangeMini422k6v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 422 ≤ n) (hM : n ≤ 449)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=422) (M:=449) (k:=6) (H:=6) (p:=6023) (L:=86150) (m:=44) (v:=40) (P:=5470)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini422k6v40 (by decide) gainMini422k6v40
    (by decide) (by decide) coverMini422k6v40

end Conjectures.Erdos272.ShortBound.Glen
