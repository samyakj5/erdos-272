module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 6 and 6 and an avoider of size at least 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k6v21_0 : entry 400 424 36 6343 85769 6 6 21 254000 134831 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_1 : entry 400 424 36 6343 85769 6 6 21 134831 75015 1 2 736887 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_2 : entry 400 424 36 6343 85769 6 6 21 75015 54326 1 2 550278 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_3 : entry 400 424 36 6343 85769 6 6 21 54326 46994 1 3 468659 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_4 : entry 400 424 36 6343 85769 6 6 21 46994 43713 1 3 436062 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_5 : entry 400 424 36 6343 85769 6 6 21 43713 41598 1 4 420654 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_7 : entry 400 424 36 6343 85769 6 6 21 41598 37941 1 4 410412 0 43490 = true := by
  decide +kernel

private theorem partMini400k6v21_9 : entry 400 424 36 6343 85769 6 6 21 37941 33133 1 4 392069 0 21745 = true := by
  decide +kernel

private theorem partMini400k6v21_11 : entry 400 424 36 6343 85769 6 6 21 33133 29293 2 4 366550 0 10872 = true := by
  decide +kernel

private theorem partMini400k6v21_12 : entry 400 424 36 6343 85769 6 6 21 29293 23312 2 4 344804 0 10872 = true := by
  decide +kernel

private theorem partMini400k6v21_13 : entry 400 424 36 6343 85769 6 6 21 23312 13133 2 4 307866 0 10872 = true := by
  decide +kernel

private theorem partMini400k6v21_14 : entry 400 424 36 6343 85769 6 6 21 13133 0 2 4 231699 0 10872 = true := by
  decide +kernel

private theorem chainMini400k6v21_13 : ChainAt 400 424 36 6343 85769 6 6 21 23312 0 10872 :=
  ChainAt.cons partMini400k6v21_13 (ChainAt.endAt partMini400k6v21_14)

private theorem partMini400k6v21_15 : entry 400 424 36 6343 85769 6 6 21 33133 30420 2 4 346398 10872 21745 = true := by
  decide +kernel

private theorem partMini400k6v21_16 : entry 400 424 36 6343 85769 6 6 21 30420 25944 2 4 329686 10872 21745 = true := by
  decide +kernel

private theorem partMini400k6v21_17 : entry 400 424 36 6343 85769 6 6 21 25944 18600 2 4 299991 10872 21745 = true := by
  decide +kernel

private theorem partMini400k6v21_18 : entry 400 424 36 6343 85769 6 6 21 18600 7633 2 4 243099 10872 21745 = true := by
  decide +kernel

private theorem partMini400k6v21_19 : entry 400 424 36 6343 85769 6 6 21 7633 0 2 5 107745 10872 21745 = true := by
  decide +kernel

private theorem chainMini400k6v21_17 : ChainAt 400 424 36 6343 85769 6 6 21 25944 10872 21745 :=
  ChainAt.cons partMini400k6v21_17 (ChainAt.cons partMini400k6v21_18 (ChainAt.endAt partMini400k6v21_19))

private theorem chainMini400k6v21_10 : ChainAt 400 424 36 6343 85769 6 6 21 33133 0 21745 :=
  ChainAt.split (mid:=10872) (ChainAt.cons partMini400k6v21_11 (ChainAt.cons partMini400k6v21_12 (chainMini400k6v21_13))) (ChainAt.cons partMini400k6v21_15 (ChainAt.cons partMini400k6v21_16 (chainMini400k6v21_17)))

private theorem partMini400k6v21_20 : entry 400 424 36 6343 85769 6 6 21 37941 36073 1 4 354013 21745 43490 = true := by
  decide +kernel

private theorem partMini400k6v21_22 : entry 400 424 36 6343 85769 6 6 21 36073 34116 1 4 342483 21745 32617 = true := by
  decide +kernel

private theorem partMini400k6v21_24 : entry 400 424 36 6343 85769 6 6 21 34116 30365 2 4 329936 21745 27181 = true := by
  decide +kernel

private theorem partMini400k6v21_25 : entry 400 424 36 6343 85769 6 6 21 30365 24595 2 4 304322 21745 27181 = true := by
  decide +kernel

private theorem partMini400k6v21_26 : entry 400 424 36 6343 85769 6 6 21 24595 15536 2 4 259539 21745 27181 = true := by
  decide +kernel

private theorem partMini400k6v21_27 : entry 400 424 36 6343 85769 6 6 21 15536 2993 2 4 162545 21745 27181 = true := by
  decide +kernel

private theorem chainMini400k6v21_28 : ChainAt 400 424 36 6343 85769 6 6 21 2993 21745 27181 :=
  ChainAt.close (by decide +kernel : min 27181 (Maple.exteriorCost 2993) < 21745)

private theorem chainMini400k6v21_24 : ChainAt 400 424 36 6343 85769 6 6 21 34116 21745 27181 :=
  ChainAt.cons partMini400k6v21_24 (ChainAt.cons partMini400k6v21_25 (ChainAt.cons partMini400k6v21_26 (ChainAt.cons partMini400k6v21_27 (chainMini400k6v21_28))))

private theorem partMini400k6v21_29 : entry 400 424 36 6343 85769 6 6 21 34116 31640 2 4 317502 27181 32617 = true := by
  decide +kernel

private theorem partMini400k6v21_30 : entry 400 424 36 6343 85769 6 6 21 31640 27518 2 4 299750 27181 32617 = true := by
  decide +kernel

private theorem partMini400k6v21_31 : entry 400 424 36 6343 85769 6 6 21 27518 20994 2 4 267271 27181 32617 = true := by
  decide +kernel

private theorem partMini400k6v21_32 : entry 400 424 36 6343 85769 6 6 21 20994 11171 2 4 203902 27181 32617 = true := by
  decide +kernel

private theorem chainMini400k6v21_33 : ChainAt 400 424 36 6343 85769 6 6 21 11171 27181 32617 :=
  ChainAt.close (by decide +kernel : min 32617 (Maple.exteriorCost 11171) < 27181)

private theorem chainMini400k6v21_29 : ChainAt 400 424 36 6343 85769 6 6 21 34116 27181 32617 :=
  ChainAt.cons partMini400k6v21_29 (ChainAt.cons partMini400k6v21_30 (ChainAt.cons partMini400k6v21_31 (ChainAt.cons partMini400k6v21_32 (chainMini400k6v21_33))))

private theorem chainMini400k6v21_23 : ChainAt 400 424 36 6343 85769 6 6 21 34116 21745 32617 :=
  ChainAt.split (mid:=27181) (chainMini400k6v21_24) (chainMini400k6v21_29)

private theorem partMini400k6v21_36 : entry 400 424 36 6343 85769 6 6 21 36073 33863 1 4 318176 32617 35335 = true := by
  decide +kernel

private theorem partMini400k6v21_37 : entry 400 424 36 6343 85769 6 6 21 33863 30509 2 4 302104 32617 35335 = true := by
  decide +kernel

private theorem partMini400k6v21_38 : entry 400 424 36 6343 85769 6 6 21 30509 24908 2 4 275671 32617 35335 = true := by
  decide +kernel

private theorem partMini400k6v21_39 : entry 400 424 36 6343 85769 6 6 21 24908 16167 2 4 223431 32617 35335 = true := by
  decide +kernel

private theorem partMini400k6v21_40 : entry 400 424 36 6343 85769 6 6 21 16167 1566 2 5 57430 32617 35335 = true := by
  decide +kernel

private theorem chainMini400k6v21_41 : ChainAt 400 424 36 6343 85769 6 6 21 1566 32617 35335 :=
  ChainAt.close (by decide +kernel : min 35335 (Maple.exteriorCost 1566) < 32617)

private theorem chainMini400k6v21_36 : ChainAt 400 424 36 6343 85769 6 6 21 36073 32617 35335 :=
  ChainAt.cons partMini400k6v21_36 (ChainAt.cons partMini400k6v21_37 (ChainAt.cons partMini400k6v21_38 (ChainAt.cons partMini400k6v21_39 (ChainAt.cons partMini400k6v21_40 (chainMini400k6v21_41)))))

private theorem partMini400k6v21_42 : entry 400 424 36 6343 85769 6 6 21 36073 34336 1 4 311460 35335 38053 = true := by
  decide +kernel

private theorem partMini400k6v21_43 : entry 400 424 36 6343 85769 6 6 21 34336 31464 2 4 298455 35335 38053 = true := by
  decide +kernel

private theorem partMini400k6v21_44 : entry 400 424 36 6343 85769 6 6 21 31464 26669 2 4 275395 35335 38053 = true := by
  decide +kernel

private theorem partMini400k6v21_45 : entry 400 424 36 6343 85769 6 6 21 26669 18937 2 4 230850 35335 38053 = true := by
  decide +kernel

private theorem partMini400k6v21_46 : entry 400 424 36 6343 85769 6 6 21 18937 6792 2 5 117375 35335 38053 = true := by
  decide +kernel

private theorem chainMini400k6v21_47 : ChainAt 400 424 36 6343 85769 6 6 21 6792 35335 38053 :=
  ChainAt.close (by decide +kernel : min 38053 (Maple.exteriorCost 6792) < 35335)

private theorem chainMini400k6v21_42 : ChainAt 400 424 36 6343 85769 6 6 21 36073 35335 38053 :=
  ChainAt.cons partMini400k6v21_42 (ChainAt.cons partMini400k6v21_43 (ChainAt.cons partMini400k6v21_44 (ChainAt.cons partMini400k6v21_45 (ChainAt.cons partMini400k6v21_46 (chainMini400k6v21_47)))))

private theorem chainMini400k6v21_35 : ChainAt 400 424 36 6343 85769 6 6 21 36073 32617 38053 :=
  ChainAt.split (mid:=35335) (chainMini400k6v21_36) (chainMini400k6v21_42)

private theorem partMini400k6v21_49 : entry 400 424 36 6343 85769 6 6 21 36073 34320 1 4 304436 38053 40771 = true := by
  decide +kernel

private theorem partMini400k6v21_50 : entry 400 424 36 6343 85769 6 6 21 34320 31488 2 4 290797 38053 40771 = true := by
  decide +kernel

private theorem partMini400k6v21_51 : entry 400 424 36 6343 85769 6 6 21 31488 26463 2 5 267035 38053 40771 = true := by
  decide +kernel

private theorem partMini400k6v21_52 : entry 400 424 36 6343 85769 6 6 21 26463 18102 2 5 217172 38053 40771 = true := by
  decide +kernel

private theorem chainMini400k6v21_53 : ChainAt 400 424 36 6343 85769 6 6 21 18102 38053 40771 :=
  ChainAt.close (by decide +kernel : min 40771 (Maple.exteriorCost 18102) < 38053)

private theorem chainMini400k6v21_49 : ChainAt 400 424 36 6343 85769 6 6 21 36073 38053 40771 :=
  ChainAt.cons partMini400k6v21_49 (ChainAt.cons partMini400k6v21_50 (ChainAt.cons partMini400k6v21_51 (ChainAt.cons partMini400k6v21_52 (chainMini400k6v21_53))))

private theorem partMini400k6v21_54 : entry 400 424 36 6343 85769 6 6 21 36073 33643 2 4 297067 40771 43490 = true := by
  decide +kernel

private theorem partMini400k6v21_55 : entry 400 424 36 6343 85769 6 6 21 33643 29416 2 4 277135 40771 43490 = true := by
  decide +kernel

private theorem partMini400k6v21_56 : entry 400 424 36 6343 85769 6 6 21 29416 22378 2 4 237653 40771 43490 = true := by
  decide +kernel

private theorem partMini400k6v21_57 : entry 400 424 36 6343 85769 6 6 21 22378 10816 2 5 141416 40771 43490 = true := by
  decide +kernel

private theorem chainMini400k6v21_58 : ChainAt 400 424 36 6343 85769 6 6 21 10816 40771 43490 :=
  ChainAt.close (by decide +kernel : min 43490 (Maple.exteriorCost 10816) < 40771)

private theorem chainMini400k6v21_54 : ChainAt 400 424 36 6343 85769 6 6 21 36073 40771 43490 :=
  ChainAt.cons partMini400k6v21_54 (ChainAt.cons partMini400k6v21_55 (ChainAt.cons partMini400k6v21_56 (ChainAt.cons partMini400k6v21_57 (chainMini400k6v21_58))))

private theorem chainMini400k6v21_48 : ChainAt 400 424 36 6343 85769 6 6 21 36073 38053 43490 :=
  ChainAt.split (mid:=40771) (chainMini400k6v21_49) (chainMini400k6v21_54)

private theorem chainMini400k6v21_34 : ChainAt 400 424 36 6343 85769 6 6 21 36073 32617 43490 :=
  ChainAt.split (mid:=38053) (chainMini400k6v21_35) (chainMini400k6v21_48)

private theorem chainMini400k6v21_21 : ChainAt 400 424 36 6343 85769 6 6 21 36073 21745 43490 :=
  ChainAt.split (mid:=32617) (ChainAt.cons partMini400k6v21_22 (chainMini400k6v21_23)) (chainMini400k6v21_34)

private theorem chainMini400k6v21_8 : ChainAt 400 424 36 6343 85769 6 6 21 37941 0 43490 :=
  ChainAt.split (mid:=21745) (ChainAt.cons partMini400k6v21_9 (chainMini400k6v21_10)) (ChainAt.cons partMini400k6v21_20 (chainMini400k6v21_21))

private theorem partMini400k6v21_59 : entry 400 424 36 6343 85769 6 6 21 41598 37291 1 4 331128 43490 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_60 : entry 400 424 36 6343 85769 6 6 21 37291 35176 1 4 299122 43490 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_62 : entry 400 424 36 6343 85769 6 6 21 35176 33349 1 4 281820 43490 58254 = true := by
  decide +kernel

private theorem partMini400k6v21_64 : entry 400 424 36 6343 85769 6 6 21 33349 29732 2 4 265780 43490 50872 = true := by
  decide +kernel

private theorem partMini400k6v21_65 : entry 400 424 36 6343 85769 6 6 21 29732 23617 2 4 229945 43490 50872 = true := by
  decide +kernel

private theorem partMini400k6v21_66 : entry 400 424 36 6343 85769 6 6 21 23617 12852 2 5 142838 43490 50872 = true := by
  decide +kernel

private theorem chainMini400k6v21_67 : ChainAt 400 424 36 6343 85769 6 6 21 12852 43490 50872 :=
  ChainAt.close (by decide +kernel : min 50872 (Maple.exteriorCost 12852) < 43490)

private theorem chainMini400k6v21_65 : ChainAt 400 424 36 6343 85769 6 6 21 29732 43490 50872 :=
  ChainAt.cons partMini400k6v21_65 (ChainAt.cons partMini400k6v21_66 (chainMini400k6v21_67))

private theorem partMini400k6v21_68 : entry 400 424 36 6343 85769 6 6 21 33349 28607 2 4 238413 50872 58254 = true := by
  decide +kernel

private theorem partMini400k6v21_69 : entry 400 424 36 6343 85769 6 6 21 28607 20837 2 4 176952 50872 58254 = true := by
  decide +kernel

private theorem chainMini400k6v21_70 : ChainAt 400 424 36 6343 85769 6 6 21 20837 50872 58254 :=
  ChainAt.close (by decide +kernel : min 58254 (Maple.exteriorCost 20837) < 50872)

private theorem chainMini400k6v21_69 : ChainAt 400 424 36 6343 85769 6 6 21 28607 50872 58254 :=
  ChainAt.cons partMini400k6v21_69 (chainMini400k6v21_70)

private theorem chainMini400k6v21_63 : ChainAt 400 424 36 6343 85769 6 6 21 33349 43490 58254 :=
  ChainAt.split (mid:=50872) (ChainAt.cons partMini400k6v21_64 (chainMini400k6v21_65)) (ChainAt.cons partMini400k6v21_68 (chainMini400k6v21_69))

private theorem partMini400k6v21_71 : entry 400 424 36 6343 85769 6 6 21 35176 31852 1 4 226855 58254 1000000 = true := by
  decide +kernel

private theorem partMini400k6v21_72 : entry 400 424 36 6343 85769 6 6 21 31852 25647 2 4 180310 58254 1000000 = true := by
  decide +kernel

private theorem chainMini400k6v21_73 : ChainAt 400 424 36 6343 85769 6 6 21 25647 58254 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 25647) < 58254)

private theorem chainMini400k6v21_61 : ChainAt 400 424 36 6343 85769 6 6 21 35176 43490 1000000 :=
  ChainAt.split (mid:=58254) (ChainAt.cons partMini400k6v21_62 (chainMini400k6v21_63)) (ChainAt.cons partMini400k6v21_71 (ChainAt.cons partMini400k6v21_72 (chainMini400k6v21_73)))

private theorem chainMini400k6v21_6 : ChainAt 400 424 36 6343 85769 6 6 21 41598 0 1000000 :=
  ChainAt.split (mid:=43490) (ChainAt.cons partMini400k6v21_7 (chainMini400k6v21_8)) (ChainAt.cons partMini400k6v21_59 (ChainAt.cons partMini400k6v21_60 (chainMini400k6v21_61)))

theorem coverMini400k6v21 : Covers 400 424 36 6343 85769 6 6 21 :=
  ChainAt.cons partMini400k6v21_0 (ChainAt.cons partMini400k6v21_1 (ChainAt.cons partMini400k6v21_2 (ChainAt.cons partMini400k6v21_3 (ChainAt.cons partMini400k6v21_4 (ChainAt.cons partMini400k6v21_5 (chainMini400k6v21_6))))))


private theorem gainMini400k6v21 : WorstPoint.Gram.checkGain false 6 4831 400 25 = true := by
  decide +kernel

private theorem tollMini400k6v21 : PairRay.CrestPrime.toll 400 424 6 424 ≤ 6343*400 := by
  decide +kernel

theorem rangeMini400k6v21 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 424)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 21 ≤ B.card) (hB : B.card ≤ 36) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=424) (k:=6) (H:=6) (p:=6343) (L:=85769) (m:=36) (v:=21) (P:=4831)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k6v21 (by decide) gainMini400k6v21
    (by decide) (by decide) coverMini400k6v21

end Conjectures.Erdos272.ShortBound.Glen
