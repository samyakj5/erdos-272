module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 309, with avoiders of sizes 8 to 8 and 40 to 40. -/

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


private theorem part_0 : entry 300 309 40 8 8 40 970750 1130647 117206 254000 160625 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 309 40 8 8 40 970750 1130647 117206 160625 114187 0 4 804895 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 309 40 8 8 40 970750 1130647 117206 114187 98044 0 6 679166 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 309 40 8 8 40 970750 1130647 117206 98044 93297 0 6 629574 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 309 40 8 8 40 970750 1130647 117206 93297 91926 0 6 614226 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 309 40 8 8 40 970750 1130647 117206 91926 88611 0 6 609721 0 102415 = true := by
  decide +kernel

private theorem part_8 : entry 300 309 40 8 8 40 970750 1130647 117206 88611 77375 2 7 598686 0 51207 = true := by
  decide +kernel

private theorem part_9 : entry 300 309 40 8 8 40 970750 1130647 117206 77375 66880 2 8 559662 0 51207 = true := by
  decide +kernel

private theorem part_10 : entry 300 309 40 8 8 40 970750 1130647 117206 66880 0 2 8 520558 0 51207 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 77375 0 51207 :=
  ChainAt.cons part_9 (ChainAt.endAt part_10)

private theorem part_11 : entry 300 309 40 8 8 40 970750 1130647 117206 88611 85967 2 7 559172 51207 102415 = true := by
  decide +kernel

private theorem part_12 : entry 300 309 40 8 8 40 970750 1130647 117206 85967 84065 2 7 548582 51207 102415 = true := by
  decide +kernel

private theorem part_13 : entry 300 309 40 8 8 40 970750 1130647 117206 84065 81837 2 7 540821 51207 102415 = true := by
  decide +kernel

private theorem part_14 : entry 300 309 40 8 8 40 970750 1130647 117206 81837 79594 2 7 531570 51207 102415 = true := by
  decide +kernel

private theorem part_15 : entry 300 309 40 8 8 40 970750 1130647 117206 79594 77979 2 7 522071 51207 102415 = true := by
  decide +kernel

private theorem part_16 : entry 300 309 40 8 8 40 970750 1130647 117206 77979 76260 2 7 515111 51207 102415 = true := by
  decide +kernel

private theorem part_17 : entry 300 309 40 8 8 40 970750 1130647 117206 76260 75022 2 7 507585 51207 102415 = true := by
  decide +kernel

private theorem part_18 : entry 300 309 40 8 8 40 970750 1130647 117206 75022 73601 2 7 502086 51207 102415 = true := by
  decide +kernel

private theorem part_20 : entry 300 309 40 8 8 40 970750 1130647 117206 73601 65133 2 7 495690 51207 76811 = true := by
  decide +kernel

private theorem part_21 : entry 300 309 40 8 8 40 970750 1130647 117206 65133 0 2 7 455466 51207 76811 = true := by
  decide +kernel

private theorem part_22 : entry 300 309 40 8 8 40 970750 1130647 117206 73601 69185 2 7 463136 76811 102415 = true := by
  decide +kernel

private theorem part_23 : entry 300 309 40 8 8 40 970750 1130647 117206 69185 65651 2 7 439336 76811 102415 = true := by
  decide +kernel

private theorem part_24 : entry 300 309 40 8 8 40 970750 1130647 117206 65651 63160 2 7 419088 76811 102415 = true := by
  decide +kernel

private theorem part_25 : entry 300 309 40 8 8 40 970750 1130647 117206 63160 61368 2 7 404056 76811 102415 = true := by
  decide +kernel

private theorem part_26 : entry 300 309 40 8 8 40 970750 1130647 117206 61368 60061 2 7 392795 76811 102415 = true := by
  decide +kernel

private theorem part_27 : entry 300 309 40 8 8 40 970750 1130647 117206 60061 0 2 7 384320 76811 102415 = true := by
  decide +kernel

private theorem chain_24 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 65651 76811 102415 :=
  ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.endAt part_27)))

private theorem chain_19 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 73601 51207 102415 :=
  ChainAt.split (mid:=76811) (ChainAt.cons part_20 (ChainAt.endAt part_21)) (ChainAt.cons part_22 (ChainAt.cons part_23 (chain_24)))

private theorem chain_12 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 85967 51207 102415 :=
  ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19)))))))

private theorem chain_7 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 88611 0 102415 :=
  ChainAt.split (mid:=51207) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_11 (chain_12))

private theorem part_28 : entry 300 309 40 8 8 40 970750 1130647 117206 91926 87920 0 6 522118 102415 1000000 = true := by
  decide +kernel

private theorem part_29 : entry 300 309 40 8 8 40 970750 1130647 117206 87920 86656 0 6 502409 102415 1000000 = true := by
  decide +kernel

private theorem part_31 : entry 300 309 40 8 8 40 970750 1130647 117206 86656 85065 0 7 495984 102415 147049 = true := by
  decide +kernel

private theorem part_32 : entry 300 309 40 8 8 40 970750 1130647 117206 85065 83796 2 7 487743 102415 147049 = true := by
  decide +kernel

private theorem part_34 : entry 300 309 40 8 8 40 970750 1130647 117206 83796 78708 2 7 481040 102415 124732 = true := by
  decide +kernel

private theorem part_35 : entry 300 309 40 8 8 40 970750 1130647 117206 78708 74042 2 7 452867 102415 124732 = true := by
  decide +kernel

private theorem part_36 : entry 300 309 40 8 8 40 970750 1130647 117206 74042 70289 2 7 424853 102415 124732 = true := by
  decide +kernel

private theorem part_37 : entry 300 309 40 8 8 40 970750 1130647 117206 70289 67504 2 7 400393 102415 124732 = true := by
  decide +kernel

private theorem part_38 : entry 300 309 40 8 8 40 970750 1130647 117206 67504 65383 2 7 380840 102415 124732 = true := by
  decide +kernel

private theorem part_39 : entry 300 309 40 8 8 40 970750 1130647 117206 65383 63807 2 7 364961 102415 124732 = true := by
  decide +kernel

private theorem part_40 : entry 300 309 40 8 8 40 970750 1130647 117206 63807 62606 2 7 352502 102415 124732 = true := by
  decide +kernel

private theorem part_41 : entry 300 309 40 8 8 40 970750 1130647 117206 62606 0 2 7 342568 102415 124732 = true := by
  decide +kernel

private theorem part_42 : entry 300 309 40 8 8 40 970750 1130647 117206 83796 76829 2 7 446309 124732 147049 = true := by
  decide +kernel

private theorem part_43 : entry 300 309 40 8 8 40 970750 1130647 117206 76829 71003 2 7 399009 124732 147049 = true := by
  decide +kernel

private theorem part_44 : entry 300 309 40 8 8 40 970750 1130647 117206 71003 0 2 7 351910 124732 147049 = true := by
  decide +kernel

private theorem chain_33 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 83796 102415 147049 :=
  ChainAt.split (mid:=124732) (ChainAt.cons part_34 (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.endAt part_41)))))))) (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.endAt part_44)))

private theorem chain_31 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 86656 102415 147049 :=
  ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33))

private theorem part_45 : entry 300 309 40 8 8 40 970750 1130647 117206 86656 81011 0 7 422687 147049 1000000 = true := by
  decide +kernel

private theorem part_46 : entry 300 309 40 8 8 40 970750 1130647 117206 81011 76729 2 7 377472 147049 1000000 = true := by
  decide +kernel

private theorem part_47 : entry 300 309 40 8 8 40 970750 1130647 117206 76729 71156 2 7 335967 147049 1000000 = true := by
  decide +kernel

private theorem part_48 : entry 300 309 40 8 8 40 970750 1130647 117206 71156 0 2 8 260608 147049 1000000 = true := by
  decide +kernel

private theorem chain_45 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 86656 147049 1000000 :=
  ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.endAt part_48)))

private theorem chain_30 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 86656 102415 1000000 :=
  ChainAt.split (mid:=147049) (chain_31) (chain_45)

private theorem chain_5 : ChainAt 300 309 40 8 8 40 970750 1130647 117206 91926 0 1000000 :=
  ChainAt.split (mid:=102415) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_28 (ChainAt.cons part_29 (chain_30)))

private theorem covered : Covers 300 309 40 8 8 40 970750 1130647 117206 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 40 40 970750 1130647 117206 10 = true := by
  decide +kernel

theorem closeK8H40B40N300M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 309) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 40 ≤ B.card) (hu : B.card ≤ 40) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 40) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
