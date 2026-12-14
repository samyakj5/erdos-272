module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 17 to 19. -/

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


private theorem part_0 : entry 300 319 19 8 8 17 1033332 1149813 54372 254000 180479 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 19 8 8 17 1033332 1149813 54372 180479 130983 0 2 852991 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 19 8 8 17 1033332 1149813 54372 130983 102738 0 2 727166 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 19 8 8 17 1033332 1149813 54372 102738 80227 0 3 644390 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 19 8 8 17 1033332 1149813 54372 80227 67948 0 3 569822 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 19 8 8 17 1033332 1149813 54372 67948 60972 0 4 524671 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 19 8 8 17 1033332 1149813 54372 60972 55966 0 4 497185 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 19 8 8 17 1033332 1149813 54372 55966 53158 0 4 476477 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 19 8 8 17 1033332 1149813 54372 53158 50300 0 4 464455 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 19 8 8 17 1033332 1149813 54372 50300 48779 0 4 451888 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 19 8 8 17 1033332 1149813 54372 48779 47525 0 4 445054 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 19 8 8 17 1033332 1149813 54372 47525 42665 0 4 439339 0 50028 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 19 8 8 17 1033332 1149813 54372 42665 40586 0 4 416445 0 50028 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 19 8 8 17 1033332 1149813 54372 40586 38926 2 4 406254 0 50028 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 19 8 8 17 1033332 1149813 54372 38926 37405 2 4 397928 0 50028 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 19 8 8 17 1033332 1149813 54372 37405 28861 2 4 390142 0 25014 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 19 8 8 17 1033332 1149813 54372 28861 22349 2 4 343105 0 25014 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 19 8 8 17 1033332 1149813 54372 22349 17621 2 5 302326 0 25014 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 19 8 8 17 1033332 1149813 54372 17621 13704 2 5 268823 0 25014 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 19 8 8 17 1033332 1149813 54372 13704 10389 2 5 237463 0 25014 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 19 8 8 17 1033332 1149813 54372 10389 6856 2 5 207187 0 25014 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 19 8 8 17 1033332 1149813 54372 6856 2019 2 5 168936 0 25014 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 19 8 8 17 1033332 1149813 54372 2019 0 3 5 93201 0 25014 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 300 319 19 8 8 17 1033332 1149813 54372 22349 0 25014 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.endAt part_24)))))

private theorem part_25 : entry 300 319 19 8 8 17 1033332 1149813 54372 37405 33473 2 5 344920 25014 50028 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 19 8 8 17 1033332 1149813 54372 33473 29868 2 5 319020 25014 50028 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 19 8 8 17 1033332 1149813 54372 29868 26696 2 5 293055 25014 50028 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 19 8 8 17 1033332 1149813 54372 26696 23949 2 5 267893 25014 50028 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 19 8 8 17 1033332 1149813 54372 23949 21348 2 5 243740 25014 50028 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 19 8 8 17 1033332 1149813 54372 21348 17603 2 5 218058 25014 50028 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 19 8 8 17 1033332 1149813 54372 17603 12183 2 5 173296 25014 50028 = true := by
  decide +kernel

private theorem chain_32 : ChainAt 300 319 19 8 8 17 1033332 1149813 54372 12183 25014 50028 :=
  ChainAt.close (by decide +kernel : min 50028 (Maple.exteriorCost 12183) < 25014)

private theorem chain_27 : ChainAt 300 319 19 8 8 17 1033332 1149813 54372 29868 25014 50028 :=
  ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (chain_32)))))

private theorem chain_16 : ChainAt 300 319 19 8 8 17 1033332 1149813 54372 37405 0 50028 :=
  ChainAt.split (mid:=25014) (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19))) (ChainAt.cons part_25 (ChainAt.cons part_26 (chain_27)))

private theorem part_33 : entry 300 319 19 8 8 17 1033332 1149813 54372 47525 40690 0 4 357578 50028 1000000 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 19 8 8 17 1033332 1149813 54372 40690 36420 0 4 308719 50028 1000000 = true := by
  decide +kernel

private theorem part_35 : entry 300 319 19 8 8 17 1033332 1149813 54372 36420 32845 0 5 272741 50028 1000000 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 19 8 8 17 1033332 1149813 54372 32845 27448 2 5 237283 50028 1000000 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 19 8 8 17 1033332 1149813 54372 27448 18101 2 5 163992 50028 1000000 = true := by
  decide +kernel

private theorem chain_38 : ChainAt 300 319 19 8 8 17 1033332 1149813 54372 18101 50028 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18101) < 50028)

private theorem chain_11 : ChainAt 300 319 19 8 8 17 1033332 1149813 54372 47525 0 1000000 :=
  ChainAt.split (mid:=50028) (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (chain_16))))) (ChainAt.cons part_33 (ChainAt.cons part_34 (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (chain_38))))))

private theorem chain_9 : ChainAt 300 319 19 8 8 17 1033332 1149813 54372 50300 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (chain_11))

private theorem covered : Covers 300 319 19 8 8 17 1033332 1149813 54372 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 300 8 19 17 1033332 1149813 54372 20 = true := by
  decide +kernel

theorem closeK8H17B19N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 17 ≤ B.card) (hu : B.card ≤ 19) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 17) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
