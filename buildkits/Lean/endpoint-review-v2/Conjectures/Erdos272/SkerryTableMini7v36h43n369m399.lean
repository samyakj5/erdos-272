module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 7 and an avoider of size between 36 and 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini7v36h43n369m399_0 : entry 369 399 43 8586 88059 7 7 36 254000 128911 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_1 : entry 369 399 43 8586 88059 7 7 36 128911 89741 1 4 721418 0 1000000 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_2 : entry 369 399 43 8586 88059 7 7 36 89741 73401 1 4 602471 0 1000000 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_3 : entry 369 399 43 8586 88059 7 7 36 73401 68620 1 5 545187 0 1000000 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_5 : entry 369 399 43 8586 88059 7 7 36 68620 65358 1 5 527243 0 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_7 : entry 369 399 43 8586 88059 7 7 36 65358 61128 1 6 514639 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_8 : entry 369 399 43 8586 88059 7 7 36 61128 57002 2 6 497816 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_9 : entry 369 399 43 8586 88059 7 7 36 57002 52516 2 7 480836 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_10 : entry 369 399 43 8586 88059 7 7 36 52516 47193 2 7 461662 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_11 : entry 369 399 43 8586 88059 7 7 36 47193 41314 2 7 437813 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_12 : entry 369 399 43 8586 88059 7 7 36 41314 34849 2 7 409851 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_13 : entry 369 399 43 8586 88059 7 7 36 34849 28580 2 7 376692 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_14 : entry 369 399 43 8586 88059 7 7 36 28580 23391 2 7 341447 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_15 : entry 369 399 43 8586 88059 7 7 36 23391 19257 2 7 309217 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_16 : entry 369 399 43 8586 88059 7 7 36 19257 15928 2 7 280874 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_17 : entry 369 399 43 8586 88059 7 7 36 15928 12188 2 7 255747 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_18 : entry 369 399 43 8586 88059 7 7 36 12188 7363 2 7 224133 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_19 : entry 369 399 43 8586 88059 7 7 36 7363 1219 2 7 174950 0 37056 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_20 : entry 369 399 43 8586 88059 7 7 36 1219 0 2 7 73163 0 37056 = true := by
  decide +kernel

private theorem chainMini7v36h43n369m399_13 : ChainAt 369 399 43 8586 88059 7 7 36 34849 0 37056 :=
  ChainAt.cons partMini7v36h43n369m399_13 (ChainAt.cons partMini7v36h43n369m399_14 (ChainAt.cons partMini7v36h43n369m399_15 (ChainAt.cons partMini7v36h43n369m399_16 (ChainAt.cons partMini7v36h43n369m399_17 (ChainAt.cons partMini7v36h43n369m399_18 (ChainAt.cons partMini7v36h43n369m399_19 (ChainAt.endAt partMini7v36h43n369m399_20)))))))

private theorem partMini7v36h43n369m399_22 : entry 369 399 43 8586 88059 7 7 36 65358 61430 2 6 474779 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_23 : entry 369 399 43 8586 88059 7 7 36 61430 56600 2 6 456301 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_24 : entry 369 399 43 8586 88059 7 7 36 56600 51273 2 6 432387 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_25 : entry 369 399 43 8586 88059 7 7 36 51273 45807 2 6 404194 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_26 : entry 369 399 43 8586 88059 7 7 36 45807 40331 2 6 372790 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_27 : entry 369 399 43 8586 88059 7 7 36 40331 34733 2 6 338023 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_28 : entry 369 399 43 8586 88059 7 7 36 34733 29732 2 7 297671 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_29 : entry 369 399 43 8586 88059 7 7 36 29732 25230 2 7 255307 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_30 : entry 369 399 43 8586 88059 7 7 36 25230 20305 2 7 208263 37056 55584 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_31 : entry 369 399 43 8586 88059 7 7 36 20305 13445 2 7 132484 37056 55584 = true := by
  decide +kernel

private theorem chainMini7v36h43n369m399_32 : ChainAt 369 399 43 8586 88059 7 7 36 13445 37056 55584 :=
  ChainAt.close (by decide +kernel : min 55584 (Maple.exteriorCost 13445) < 37056)

private theorem chainMini7v36h43n369m399_27 : ChainAt 369 399 43 8586 88059 7 7 36 40331 37056 55584 :=
  ChainAt.cons partMini7v36h43n369m399_27 (ChainAt.cons partMini7v36h43n369m399_28 (ChainAt.cons partMini7v36h43n369m399_29 (ChainAt.cons partMini7v36h43n369m399_30 (ChainAt.cons partMini7v36h43n369m399_31 (chainMini7v36h43n369m399_32)))))

private theorem partMini7v36h43n369m399_33 : entry 369 399 43 8586 88059 7 7 36 65358 63094 1 5 450522 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_34 : entry 369 399 43 8586 88059 7 7 36 63094 60411 2 6 438784 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_35 : entry 369 399 43 8586 88059 7 7 36 60411 56900 2 6 424385 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_36 : entry 369 399 43 8586 88059 7 7 36 56900 53193 2 6 404637 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_37 : entry 369 399 43 8586 88059 7 7 36 53193 49088 2 6 382482 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_38 : entry 369 399 43 8586 88059 7 7 36 49088 44659 2 6 356027 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_39 : entry 369 399 43 8586 88059 7 7 36 44659 40255 2 6 324545 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_40 : entry 369 399 43 8586 88059 7 7 36 40255 36128 2 7 289009 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_41 : entry 369 399 43 8586 88059 7 7 36 36128 32177 2 7 249794 55584 74113 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_42 : entry 369 399 43 8586 88059 7 7 36 32177 26709 2 7 202549 55584 74113 = true := by
  decide +kernel

private theorem chainMini7v36h43n369m399_43 : ChainAt 369 399 43 8586 88059 7 7 36 26709 55584 74113 :=
  ChainAt.close (by decide +kernel : min 74113 (Maple.exteriorCost 26709) < 55584)

private theorem chainMini7v36h43n369m399_38 : ChainAt 369 399 43 8586 88059 7 7 36 49088 55584 74113 :=
  ChainAt.cons partMini7v36h43n369m399_38 (ChainAt.cons partMini7v36h43n369m399_39 (ChainAt.cons partMini7v36h43n369m399_40 (ChainAt.cons partMini7v36h43n369m399_41 (ChainAt.cons partMini7v36h43n369m399_42 (chainMini7v36h43n369m399_43)))))

private theorem chainMini7v36h43n369m399_21 : ChainAt 369 399 43 8586 88059 7 7 36 65358 37056 74113 :=
  ChainAt.split (mid:=55584) (ChainAt.cons partMini7v36h43n369m399_22 (ChainAt.cons partMini7v36h43n369m399_23 (ChainAt.cons partMini7v36h43n369m399_24 (ChainAt.cons partMini7v36h43n369m399_25 (ChainAt.cons partMini7v36h43n369m399_26 (chainMini7v36h43n369m399_27)))))) (ChainAt.cons partMini7v36h43n369m399_33 (ChainAt.cons partMini7v36h43n369m399_34 (ChainAt.cons partMini7v36h43n369m399_35 (ChainAt.cons partMini7v36h43n369m399_36 (ChainAt.cons partMini7v36h43n369m399_37 (chainMini7v36h43n369m399_38))))))

private theorem chainMini7v36h43n369m399_6 : ChainAt 369 399 43 8586 88059 7 7 36 65358 0 74113 :=
  ChainAt.split (mid:=37056) (ChainAt.cons partMini7v36h43n369m399_7 (ChainAt.cons partMini7v36h43n369m399_8 (ChainAt.cons partMini7v36h43n369m399_9 (ChainAt.cons partMini7v36h43n369m399_10 (ChainAt.cons partMini7v36h43n369m399_11 (ChainAt.cons partMini7v36h43n369m399_12 (chainMini7v36h43n369m399_13))))))) (chainMini7v36h43n369m399_21)

private theorem partMini7v36h43n369m399_44 : entry 369 399 43 8586 88059 7 7 36 68620 65171 1 5 440417 74113 1000000 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_46 : entry 369 399 43 8586 88059 7 7 36 65171 63256 1 6 420887 74113 107139 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_48 : entry 369 399 43 8586 88059 7 7 36 63256 60550 2 6 409548 74113 90626 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_49 : entry 369 399 43 8586 88059 7 7 36 60550 57324 2 6 392831 74113 90626 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_50 : entry 369 399 43 8586 88059 7 7 36 57324 53959 2 6 371663 74113 90626 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_51 : entry 369 399 43 8586 88059 7 7 36 53959 50151 2 6 347823 74113 90626 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_52 : entry 369 399 43 8586 88059 7 7 36 50151 46373 2 7 318011 74113 90626 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_53 : entry 369 399 43 8586 88059 7 7 36 46373 42318 2 7 284229 74113 90626 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_54 : entry 369 399 43 8586 88059 7 7 36 42318 37688 2 7 240355 74113 90626 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_55 : entry 369 399 43 8586 88059 7 7 36 37688 30690 2 7 166995 74113 90626 = true := by
  decide +kernel

private theorem chainMini7v36h43n369m399_56 : ChainAt 369 399 43 8586 88059 7 7 36 30690 74113 90626 :=
  ChainAt.close (by decide +kernel : min 90626 (Maple.exteriorCost 30690) < 74113)

private theorem chainMini7v36h43n369m399_52 : ChainAt 369 399 43 8586 88059 7 7 36 50151 74113 90626 :=
  ChainAt.cons partMini7v36h43n369m399_52 (ChainAt.cons partMini7v36h43n369m399_53 (ChainAt.cons partMini7v36h43n369m399_54 (ChainAt.cons partMini7v36h43n369m399_55 (chainMini7v36h43n369m399_56))))

private theorem partMini7v36h43n369m399_57 : entry 369 399 43 8586 88059 7 7 36 63256 58716 2 6 376777 90626 107139 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_58 : entry 369 399 43 8586 88059 7 7 36 58716 53577 2 7 342607 90626 107139 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_59 : entry 369 399 43 8586 88059 7 7 36 53577 47918 2 7 297108 90626 107139 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_60 : entry 369 399 43 8586 88059 7 7 36 47918 40406 2 7 230464 90626 107139 = true := by
  decide +kernel

private theorem chainMini7v36h43n369m399_61 : ChainAt 369 399 43 8586 88059 7 7 36 40406 90626 107139 :=
  ChainAt.close (by decide +kernel : min 107139 (Maple.exteriorCost 40406) < 90626)

private theorem chainMini7v36h43n369m399_47 : ChainAt 369 399 43 8586 88059 7 7 36 63256 74113 107139 :=
  ChainAt.split (mid:=90626) (ChainAt.cons partMini7v36h43n369m399_48 (ChainAt.cons partMini7v36h43n369m399_49 (ChainAt.cons partMini7v36h43n369m399_50 (ChainAt.cons partMini7v36h43n369m399_51 (chainMini7v36h43n369m399_52))))) (ChainAt.cons partMini7v36h43n369m399_57 (ChainAt.cons partMini7v36h43n369m399_58 (ChainAt.cons partMini7v36h43n369m399_59 (ChainAt.cons partMini7v36h43n369m399_60 (chainMini7v36h43n369m399_61)))))

private theorem partMini7v36h43n369m399_62 : entry 369 399 43 8586 88059 7 7 36 65171 60216 1 6 351066 107139 1000000 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_63 : entry 369 399 43 8586 88059 7 7 36 60216 56578 2 7 305575 107139 1000000 = true := by
  decide +kernel

private theorem partMini7v36h43n369m399_64 : entry 369 399 43 8586 88059 7 7 36 56578 50618 2 7 263812 107139 1000000 = true := by
  decide +kernel

private theorem chainMini7v36h43n369m399_65 : ChainAt 369 399 43 8586 88059 7 7 36 50618 107139 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 50618) < 107139)

private theorem chainMini7v36h43n369m399_45 : ChainAt 369 399 43 8586 88059 7 7 36 65171 74113 1000000 :=
  ChainAt.split (mid:=107139) (ChainAt.cons partMini7v36h43n369m399_46 (chainMini7v36h43n369m399_47)) (ChainAt.cons partMini7v36h43n369m399_62 (ChainAt.cons partMini7v36h43n369m399_63 (ChainAt.cons partMini7v36h43n369m399_64 (chainMini7v36h43n369m399_65))))

private theorem chainMini7v36h43n369m399_4 : ChainAt 369 399 43 8586 88059 7 7 36 68620 0 1000000 :=
  ChainAt.split (mid:=74113) (ChainAt.cons partMini7v36h43n369m399_5 (chainMini7v36h43n369m399_6)) (ChainAt.cons partMini7v36h43n369m399_44 (chainMini7v36h43n369m399_45))

theorem coverMini7v36h43n369m399 : Covers 369 399 43 8586 88059 7 7 36 :=
  ChainAt.cons partMini7v36h43n369m399_0 (ChainAt.cons partMini7v36h43n369m399_1 (ChainAt.cons partMini7v36h43n369m399_2 (ChainAt.cons partMini7v36h43n369m399_3 (chainMini7v36h43n369m399_4))))

private theorem gainMini7v36h43n369m399 : WorstPoint.Gram.checkGain false 7 8487 369 31 = true := by
  decide +kernel

private theorem tollMini7v36h43n369m399 : PairRay.CrestPrime.toll 369 399 7 399 ≤ 8586*369 := by
  decide +kernel

theorem rangeMini7v36h43n369m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 369 ≤ n) (hM : n ≤ 399)
    (hy : 7 ≤ Y.card) (hY : Y.card ≤ 7) (hb : 36 ≤ B.card) (hB : B.card ≤ 43) :
    F.card ≤ szabo n :=
  finish (N:=369) (M:=399) (k:=7) (H:=7) (p:=8586) (L:=88059) (m:=43) (v:=36) (P:=8487)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini7v36h43n369m399 (by decide) gainMini7v36h43n369m399
    (by decide) (by decide) coverMini7v36h43n369m399

end Conjectures.Erdos272.ShortBound.Skerry
