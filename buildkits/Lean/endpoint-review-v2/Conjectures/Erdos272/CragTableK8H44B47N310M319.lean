module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 8 to 8 and 44 to 47. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 64000
set_option maxHeartbeats 150000000


private theorem part_0 : entry 310 319 47 8 8 44 955642 1100085 132653 254000 162010 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 47 8 8 44 955642 1100085 132653 162010 122662 0 4 808344 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 47 8 8 44 955642 1100085 132653 122662 111292 0 6 703797 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 47 8 8 44 955642 1100085 132653 111292 107262 0 6 670544 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 310 319 47 8 8 44 955642 1100085 132653 107262 103079 0 7 658352 0 122193 = true := by
  decide +kernel

private theorem part_7 : entry 310 319 47 8 8 44 955642 1100085 132653 103079 93662 0 8 645453 0 61096 = true := by
  decide +kernel

private theorem part_8 : entry 310 319 47 8 8 44 955642 1100085 132653 93662 87845 2 8 615419 0 61096 = true := by
  decide +kernel

private theorem part_9 : entry 310 319 47 8 8 44 955642 1100085 132653 87845 81813 2 8 596108 0 61096 = true := by
  decide +kernel

private theorem part_10 : entry 310 319 47 8 8 44 955642 1100085 132653 81813 0 2 8 575394 0 61096 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 87845 0 61096 :=
  ChainAt.cons part_9 (ChainAt.endAt part_10)

private theorem part_11 : entry 310 319 47 8 8 44 955642 1100085 132653 103079 100084 0 7 606516 61096 122193 = true := by
  decide +kernel

private theorem part_13 : entry 310 319 47 8 8 44 955642 1100085 132653 100084 93758 2 7 595351 61096 91644 = true := by
  decide +kernel

private theorem part_14 : entry 310 319 47 8 8 44 955642 1100085 132653 93758 87487 2 7 570961 61096 91644 = true := by
  decide +kernel

private theorem part_15 : entry 310 319 47 8 8 44 955642 1100085 132653 87487 81830 2 7 545563 61096 91644 = true := by
  decide +kernel

private theorem part_16 : entry 310 319 47 8 8 44 955642 1100085 132653 81830 76957 2 7 521443 61096 91644 = true := by
  decide +kernel

private theorem part_17 : entry 310 319 47 8 8 44 955642 1100085 132653 76957 73352 2 7 499596 61096 91644 = true := by
  decide +kernel

private theorem part_18 : entry 310 319 47 8 8 44 955642 1100085 132653 73352 0 2 7 482699 61096 91644 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 100084 61096 91644 :=
  ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.endAt part_18)))))

private theorem part_19 : entry 310 319 47 8 8 44 955642 1100085 132653 100084 98159 2 7 569791 91644 122193 = true := by
  decide +kernel

private theorem part_20 : entry 310 319 47 8 8 44 955642 1100085 132653 98159 96631 2 7 561612 91644 122193 = true := by
  decide +kernel

private theorem part_21 : entry 310 319 47 8 8 44 955642 1100085 132653 96631 94724 2 7 555016 91644 122193 = true := by
  decide +kernel

private theorem part_22 : entry 310 319 47 8 8 44 955642 1100085 132653 94724 92586 2 7 546649 91644 122193 = true := by
  decide +kernel

private theorem part_23 : entry 310 319 47 8 8 44 955642 1100085 132653 92586 91012 2 7 537081 91644 122193 = true := by
  decide +kernel

private theorem part_24 : entry 310 319 47 8 8 44 955642 1100085 132653 91012 89249 2 7 529902 91644 122193 = true := by
  decide +kernel

private theorem part_25 : entry 310 319 47 8 8 44 955642 1100085 132653 89249 87446 2 7 521718 91644 122193 = true := by
  decide +kernel

private theorem part_26 : entry 310 319 47 8 8 44 955642 1100085 132653 87446 86118 2 7 513183 91644 122193 = true := by
  decide +kernel

private theorem part_27 : entry 310 319 47 8 8 44 955642 1100085 132653 86118 84691 2 8 506783 91644 122193 = true := by
  decide +kernel

private theorem part_29 : entry 310 319 47 8 8 44 955642 1100085 132653 84691 80857 2 8 499793 91644 106918 = true := by
  decide +kernel

private theorem part_30 : entry 310 319 47 8 8 44 955642 1100085 132653 80857 77357 2 8 480386 91644 106918 = true := by
  decide +kernel

private theorem part_31 : entry 310 319 47 8 8 44 955642 1100085 132653 77357 74635 2 8 461774 91644 106918 = true := by
  decide +kernel

private theorem part_32 : entry 310 319 47 8 8 44 955642 1100085 132653 74635 72499 2 8 446618 91644 106918 = true := by
  decide +kernel

private theorem part_33 : entry 310 319 47 8 8 44 955642 1100085 132653 72499 0 2 8 434252 91644 106918 = true := by
  decide +kernel

private theorem chain_29 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 84691 91644 106918 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.endAt part_33))))

private theorem part_34 : entry 310 319 47 8 8 44 955642 1100085 132653 84691 81163 2 7 479521 106918 122193 = true := by
  decide +kernel

private theorem part_35 : entry 310 319 47 8 8 44 955642 1100085 132653 81163 78389 2 7 459892 106918 122193 = true := by
  decide +kernel

private theorem part_36 : entry 310 319 47 8 8 44 955642 1100085 132653 78389 75884 2 8 443646 106918 122193 = true := by
  decide +kernel

private theorem part_37 : entry 310 319 47 8 8 44 955642 1100085 132653 75884 73965 2 8 428264 106918 122193 = true := by
  decide +kernel

private theorem part_38 : entry 310 319 47 8 8 44 955642 1100085 132653 73965 0 2 8 415957 106918 122193 = true := by
  decide +kernel

private theorem chain_34 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 84691 106918 122193 :=
  ChainAt.cons part_34 (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.endAt part_38))))

private theorem chain_28 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 84691 91644 122193 :=
  ChainAt.split (mid:=106918) (chain_29) (chain_34)

private theorem chain_19 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 100084 91644 122193 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (chain_28)))))))))

private theorem chain_12 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 100084 61096 122193 :=
  ChainAt.split (mid:=91644) (chain_13) (chain_19)

private theorem chain_6 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 103079 0 122193 :=
  ChainAt.split (mid:=61096) (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9))) (ChainAt.cons part_11 (chain_12))

private theorem part_39 : entry 310 319 47 8 8 44 955642 1100085 132653 107262 101295 0 7 572286 122193 1000000 = true := by
  decide +kernel

private theorem part_40 : entry 310 319 47 8 8 44 955642 1100085 132653 101295 99418 0 7 544723 122193 1000000 = true := by
  decide +kernel

private theorem part_42 : entry 310 319 47 8 8 44 955642 1100085 132653 99418 97431 0 8 535670 122193 173048 = true := by
  decide +kernel

private theorem part_44 : entry 310 319 47 8 8 44 955642 1100085 132653 97431 94445 2 8 525864 122193 147620 = true := by
  decide +kernel

private theorem part_45 : entry 310 319 47 8 8 44 955642 1100085 132653 94445 91565 2 8 510658 122193 147620 = true := by
  decide +kernel

private theorem part_46 : entry 310 319 47 8 8 44 955642 1100085 132653 91565 88538 2 8 495399 122193 147620 = true := by
  decide +kernel

private theorem part_47 : entry 310 319 47 8 8 44 955642 1100085 132653 88538 85967 2 8 478652 122193 147620 = true := by
  decide +kernel

private theorem part_48 : entry 310 319 47 8 8 44 955642 1100085 132653 85967 83716 2 8 463778 122193 147620 = true := by
  decide +kernel

private theorem part_49 : entry 310 319 47 8 8 44 955642 1100085 132653 83716 81875 2 8 450195 122193 147620 = true := by
  decide +kernel

private theorem part_50 : entry 310 319 47 8 8 44 955642 1100085 132653 81875 80324 2 8 438649 122193 147620 = true := by
  decide +kernel

private theorem part_51 : entry 310 319 47 8 8 44 955642 1100085 132653 80324 79002 2 8 428581 122193 147620 = true := by
  decide +kernel

private theorem part_53 : entry 310 319 47 8 8 44 955642 1100085 132653 79002 75753 2 8 419727 122193 134906 = true := by
  decide +kernel

private theorem part_54 : entry 310 319 47 8 8 44 955642 1100085 132653 75753 0 2 8 396742 122193 134906 = true := by
  decide +kernel

private theorem chain_53 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 79002 122193 134906 :=
  ChainAt.cons part_53 (ChainAt.endAt part_54)

private theorem part_55 : entry 310 319 47 8 8 44 955642 1100085 132653 79002 0 2 8 392003 134906 147620 = true := by
  decide +kernel

private theorem chain_52 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 79002 122193 147620 :=
  ChainAt.split (mid:=134906) (chain_53) (ChainAt.endAt part_55)

private theorem part_56 : entry 310 319 47 8 8 44 955642 1100085 132653 97431 92888 2 7 491947 147620 173048 = true := by
  decide +kernel

private theorem part_57 : entry 310 319 47 8 8 44 955642 1100085 132653 92888 88894 2 7 464170 147620 173048 = true := by
  decide +kernel

private theorem part_58 : entry 310 319 47 8 8 44 955642 1100085 132653 88894 85522 2 8 437534 147620 173048 = true := by
  decide +kernel

private theorem part_59 : entry 310 319 47 8 8 44 955642 1100085 132653 85522 82546 2 8 412946 147620 173048 = true := by
  decide +kernel

private theorem part_60 : entry 310 319 47 8 8 44 955642 1100085 132653 82546 0 2 8 389147 147620 173048 = true := by
  decide +kernel

private theorem chain_43 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 97431 122193 173048 :=
  ChainAt.split (mid:=147620) (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (chain_52))))))))) (ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.endAt part_60)))))

private theorem part_61 : entry 310 319 47 8 8 44 955642 1100085 132653 99418 94545 0 7 461902 173048 1000000 = true := by
  decide +kernel

private theorem part_62 : entry 310 319 47 8 8 44 955642 1100085 132653 94545 92642 0 8 425440 173048 1000000 = true := by
  decide +kernel

private theorem part_63 : entry 310 319 47 8 8 44 955642 1100085 132653 92642 90488 2 8 409658 173048 1000000 = true := by
  decide +kernel

private theorem part_64 : entry 310 319 47 8 8 44 955642 1100085 132653 90488 87634 2 8 390396 173048 1000000 = true := by
  decide +kernel

private theorem part_65 : entry 310 319 47 8 8 44 955642 1100085 132653 87634 83754 2 8 361816 173048 1000000 = true := by
  decide +kernel

private theorem part_66 : entry 310 319 47 8 8 44 955642 1100085 132653 83754 0 2 8 313735 173048 1000000 = true := by
  decide +kernel

private theorem chain_62 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 94545 173048 1000000 :=
  ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.cons part_64 (ChainAt.cons part_65 (ChainAt.endAt part_66))))

private theorem chain_41 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 99418 122193 1000000 :=
  ChainAt.split (mid:=173048) (ChainAt.cons part_42 (chain_43)) (ChainAt.cons part_61 (chain_62))

private theorem chain_4 : ChainAt 310 319 47 8 8 44 955642 1100085 132653 107262 0 1000000 :=
  ChainAt.split (mid:=122193) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_39 (ChainAt.cons part_40 (chain_41)))

private theorem covered : Covers 310 319 47 8 8 44 955642 1100085 132653 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 310 8 47 44 955642 1100085 132653 10 = true := by
  decide +kernel

theorem closeK8H44B47N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 44 ≤ B.card) (hu : B.card ≤ 47) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 44) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
