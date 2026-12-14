module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 36 to 36. -/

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


private theorem part_0 : entry 300 319 36 8 8 36 982296 1121936 102819 254000 157330 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 36 8 8 36 982296 1121936 102819 157330 107682 0 4 796631 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 36 8 8 36 982296 1121936 102819 107682 89862 0 5 659633 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 36 8 8 36 982296 1121936 102819 89862 83381 0 6 602874 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 36 8 8 36 982296 1121936 102819 83381 81433 0 6 580850 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 36 8 8 36 982296 1121936 102819 81433 78199 0 6 574064 0 89431 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 36 8 8 36 982296 1121936 102819 78199 70015 2 7 562616 0 44715 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 36 8 8 36 982296 1121936 102819 70015 61879 2 7 532541 0 44715 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 36 8 8 36 982296 1121936 102819 61879 55068 2 7 500844 0 44715 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 36 8 8 36 982296 1121936 102819 55068 50091 2 7 472666 0 44715 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 36 8 8 36 982296 1121936 102819 50091 0 2 7 450955 0 44715 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 70015 0 44715 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem part_13 : entry 300 319 36 8 8 36 982296 1121936 102819 78199 75826 0 6 522776 44715 89431 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 36 8 8 36 982296 1121936 102819 75826 68223 2 7 512671 44715 67073 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 36 8 8 36 982296 1121936 102819 68223 61404 2 7 478702 44715 67073 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 36 8 8 36 982296 1121936 102819 61404 56597 2 7 445775 44715 67073 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 36 8 8 36 982296 1121936 102819 56597 53301 2 7 420819 44715 67073 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 36 8 8 36 982296 1121936 102819 53301 51096 2 7 402695 44715 67073 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 36 8 8 36 982296 1121936 102819 51096 49734 2 7 390034 44715 67073 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 36 8 8 36 982296 1121936 102819 49734 0 2 7 381974 44715 55894 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 36 8 8 36 982296 1121936 102819 49734 0 2 7 359682 55894 67073 = true := by
  decide +kernel

private theorem chain_21 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 49734 44715 67073 :=
  ChainAt.split (mid:=55894) (ChainAt.endAt part_22) (ChainAt.endAt part_23)

private theorem part_24 : entry 300 319 36 8 8 36 982296 1121936 102819 75826 71693 2 6 487129 67073 89431 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 36 8 8 36 982296 1121936 102819 71693 68302 2 6 466797 67073 89431 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 36 8 8 36 982296 1121936 102819 68302 65100 2 6 449302 67073 89431 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 36 8 8 36 982296 1121936 102819 65100 62731 2 6 432005 67073 89431 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 36 8 8 36 982296 1121936 102819 62731 60978 2 6 418656 67073 89431 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 36 8 8 36 982296 1121936 102819 60978 59467 2 7 408438 67073 89431 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 36 8 8 36 982296 1121936 102819 59467 56151 2 7 399377 67073 78252 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 36 8 8 36 982296 1121936 102819 56151 53786 2 7 378558 67073 78252 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 36 8 8 36 982296 1121936 102819 53786 52082 2 7 362806 67073 78252 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 36 8 8 36 982296 1121936 102819 52082 50780 2 7 350908 67073 78252 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 36 8 8 36 982296 1121936 102819 50780 48746 2 7 341466 67073 72662 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 36 8 8 36 982296 1121936 102819 48746 0 2 7 326018 67073 72662 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 36 8 8 36 982296 1121936 102819 50780 0 2 7 327145 72662 78252 = true := by
  decide +kernel

private theorem chain_35 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 50780 67073 78252 :=
  ChainAt.split (mid:=72662) (ChainAt.cons part_36 (ChainAt.endAt part_37)) (ChainAt.endAt part_38)

private theorem chain_33 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 53786 67073 78252 :=
  ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35))

private theorem part_39 : entry 300 319 36 8 8 36 982296 1121936 102819 59467 57018 2 7 377369 78252 89431 = true := by
  decide +kernel

private theorem part_40 : entry 300 319 36 8 8 36 982296 1121936 102819 57018 55246 2 7 360318 78252 89431 = true := by
  decide +kernel

private theorem part_41 : entry 300 319 36 8 8 36 982296 1121936 102819 55246 53814 2 7 347299 78252 89431 = true := by
  decide +kernel

private theorem part_43 : entry 300 319 36 8 8 36 982296 1121936 102819 53814 51687 2 7 336293 78252 83841 = true := by
  decide +kernel

private theorem part_44 : entry 300 319 36 8 8 36 982296 1121936 102819 51687 0 2 7 319005 78252 83841 = true := by
  decide +kernel

private theorem part_45 : entry 300 319 36 8 8 36 982296 1121936 102819 53814 52019 2 7 320849 83841 89431 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 36 8 8 36 982296 1121936 102819 52019 0 2 7 304944 83841 89431 = true := by
  decide +kernel

private theorem chain_42 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 53814 78252 89431 :=
  ChainAt.split (mid:=83841) (ChainAt.cons part_43 (ChainAt.endAt part_44)) (ChainAt.cons part_45 (ChainAt.endAt part_46))

private theorem chain_41 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 55246 78252 89431 :=
  ChainAt.cons part_41 (chain_42)

private theorem chain_30 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 59467 67073 89431 :=
  ChainAt.split (mid:=78252) (ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33))) (ChainAt.cons part_39 (ChainAt.cons part_40 (chain_41)))

private theorem chain_14 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 75826 44715 89431 :=
  ChainAt.split (mid:=67073) (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (chain_21))))))) (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.cons part_29 (chain_30)))))))

private theorem chain_7 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 78199 0 89431 :=
  ChainAt.split (mid:=44715) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_13 (chain_14))

private theorem part_47 : entry 300 319 36 8 8 36 982296 1121936 102819 81433 77157 0 6 486298 89431 1000000 = true := by
  decide +kernel

private theorem part_48 : entry 300 319 36 8 8 36 982296 1121936 102819 77157 75627 0 6 463931 89431 1000000 = true := by
  decide +kernel

private theorem part_50 : entry 300 319 36 8 8 36 982296 1121936 102819 75627 74081 0 6 455593 89431 127136 = true := by
  decide +kernel

private theorem part_52 : entry 300 319 36 8 8 36 982296 1121936 102819 74081 70563 2 6 446969 89431 108283 = true := by
  decide +kernel

private theorem part_53 : entry 300 319 36 8 8 36 982296 1121936 102819 70563 67519 2 6 426514 89431 108283 = true := by
  decide +kernel

private theorem part_54 : entry 300 319 36 8 8 36 982296 1121936 102819 67519 65202 2 7 407745 89431 108283 = true := by
  decide +kernel

private theorem part_55 : entry 300 319 36 8 8 36 982296 1121936 102819 65202 63432 2 7 392672 89431 108283 = true := by
  decide +kernel

private theorem part_56 : entry 300 319 36 8 8 36 982296 1121936 102819 63432 62066 2 7 380626 89431 108283 = true := by
  decide +kernel

private theorem part_57 : entry 300 319 36 8 8 36 982296 1121936 102819 62066 60864 2 7 370974 89431 108283 = true := by
  decide +kernel

private theorem part_59 : entry 300 319 36 8 8 36 982296 1121936 102819 60864 58302 2 7 362194 89431 98857 = true := by
  decide +kernel

private theorem part_60 : entry 300 319 36 8 8 36 982296 1121936 102819 58302 56278 2 7 342453 89431 98857 = true := by
  decide +kernel

private theorem part_61 : entry 300 319 36 8 8 36 982296 1121936 102819 56278 54781 2 7 325677 89431 98857 = true := by
  decide +kernel

private theorem part_63 : entry 300 319 36 8 8 36 982296 1121936 102819 54781 52749 2 7 312447 89431 94144 = true := by
  decide +kernel

private theorem part_64 : entry 300 319 36 8 8 36 982296 1121936 102819 52749 0 2 7 293095 89431 94144 = true := by
  decide +kernel

private theorem part_65 : entry 300 319 36 8 8 36 982296 1121936 102819 54781 0 2 7 296725 94144 98857 = true := by
  decide +kernel

private theorem chain_62 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 54781 89431 98857 :=
  ChainAt.split (mid:=94144) (ChainAt.cons part_63 (ChainAt.endAt part_64)) (ChainAt.endAt part_65)

private theorem chain_60 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 58302 89431 98857 :=
  ChainAt.cons part_60 (ChainAt.cons part_61 (chain_62))

private theorem part_66 : entry 300 319 36 8 8 36 982296 1121936 102819 60864 57842 2 7 337807 98857 108283 = true := by
  decide +kernel

private theorem part_67 : entry 300 319 36 8 8 36 982296 1121936 102819 57842 55520 2 7 310582 98857 108283 = true := by
  decide +kernel

private theorem part_68 : entry 300 319 36 8 8 36 982296 1121936 102819 55520 0 2 7 286958 98857 108283 = true := by
  decide +kernel

private theorem chain_67 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 57842 98857 108283 :=
  ChainAt.cons part_67 (ChainAt.endAt part_68)

private theorem chain_58 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 60864 89431 108283 :=
  ChainAt.split (mid:=98857) (ChainAt.cons part_59 (chain_60)) (ChainAt.cons part_66 (chain_67))

private theorem part_69 : entry 300 319 36 8 8 36 982296 1121936 102819 74081 69541 2 7 414079 108283 127136 = true := by
  decide +kernel

private theorem part_70 : entry 300 319 36 8 8 36 982296 1121936 102819 69541 65612 2 7 382400 108283 127136 = true := by
  decide +kernel

private theorem part_71 : entry 300 319 36 8 8 36 982296 1121936 102819 65612 62585 2 7 351633 108283 127136 = true := by
  decide +kernel

private theorem part_72 : entry 300 319 36 8 8 36 982296 1121936 102819 62585 60124 2 7 324923 108283 127136 = true := by
  decide +kernel

private theorem part_73 : entry 300 319 36 8 8 36 982296 1121936 102819 60124 58097 2 7 300443 108283 127136 = true := by
  decide +kernel

private theorem part_74 : entry 300 319 36 8 8 36 982296 1121936 102819 58097 0 2 7 277591 108283 127136 = true := by
  decide +kernel

private theorem chain_51 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 74081 89431 127136 :=
  ChainAt.split (mid:=108283) (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (chain_58))))))) (ChainAt.cons part_69 (ChainAt.cons part_70 (ChainAt.cons part_71 (ChainAt.cons part_72 (ChainAt.cons part_73 (ChainAt.endAt part_74))))))

private theorem chain_50 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 75627 89431 127136 :=
  ChainAt.cons part_50 (chain_51)

private theorem part_75 : entry 300 319 36 8 8 36 982296 1121936 102819 75627 70116 0 7 384241 127136 1000000 = true := by
  decide +kernel

private theorem part_76 : entry 300 319 36 8 8 36 982296 1121936 102819 70116 67518 0 7 336275 127136 1000000 = true := by
  decide +kernel

private theorem part_77 : entry 300 319 36 8 8 36 982296 1121936 102819 67518 64074 2 7 309254 127136 1000000 = true := by
  decide +kernel

private theorem part_78 : entry 300 319 36 8 8 36 982296 1121936 102819 64074 0 2 7 265332 127136 1000000 = true := by
  decide +kernel

private theorem chain_75 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 75627 127136 1000000 :=
  ChainAt.cons part_75 (ChainAt.cons part_76 (ChainAt.cons part_77 (ChainAt.endAt part_78)))

private theorem chain_49 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 75627 89431 1000000 :=
  ChainAt.split (mid:=127136) (chain_50) (chain_75)

private theorem chain_5 : ChainAt 300 319 36 8 8 36 982296 1121936 102819 81433 0 1000000 :=
  ChainAt.split (mid:=89431) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_47 (ChainAt.cons part_48 (chain_49)))

private theorem covered : Covers 300 319 36 8 8 36 982296 1121936 102819 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 36 36 982296 1121936 102819 20 = true := by
  decide +kernel

theorem closeK8H36B36N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 36 ≤ B.card) (hu : B.card ≤ 36) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 36) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
