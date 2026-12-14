module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 450 to 499, witness sizes 6 to 8. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k6h8 : Mid.Policy := ⟨450, 499, 12, 6, 9054, 87898, false⟩

private theorem gainS450k6h8 : WorstPoint.Gram.checkGain true 6 8989 450 50 = true := by
  decide +kernel

private theorem tollS450k6h8 : WorstPoint.crestToll policyS450k6h8 9 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k6h8_0 : entry true policyS450k6h8 6 8 254000 56547 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS450k6h8_5 : entry true policyS450k6h8 6 8 56547 55525 2 956187 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_6 : entry true policyS450k6h8 6 8 55525 53920 2 947551 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_7 : entry true policyS450k6h8 6 8 53920 52182 2 933829 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_8 : entry true policyS450k6h8 6 8 52182 49799 2 918737 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_9 : entry true policyS450k6h8 6 8 49799 46357 2 897629 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_10 : entry true policyS450k6h8 6 8 46357 42339 2 866229 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_11 : entry true policyS450k6h8 6 8 42339 37417 2 828059 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_12 : entry true policyS450k6h8 6 8 37417 31480 2 778741 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_13 : entry true policyS450k6h8 6 8 31480 25236 2 714707 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_14 : entry true policyS450k6h8 6 8 25236 19289 2 640435 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_15 : entry true policyS450k6h8 6 8 19289 13823 2 560541 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_16 : entry true policyS450k6h8 6 8 13823 8909 2 475287 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_17 : entry true policyS450k6h8 6 8 8909 5160 2 382551 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_18 : entry true policyS450k6h8 6 8 5160 2378 2 292335 0 7520 = true := by
  decide +kernel

private theorem partS450k6h8_19 : entry true policyS450k6h8 6 8 2378 0 2 200061 0 7520 = true := by
  decide +kernel

private theorem chainS450k6h8_13 : ChainAt true policyS450k6h8 6 8 31480 0 7520 :=
  ChainAt.cons partS450k6h8_13 (ChainAt.cons partS450k6h8_14 (ChainAt.cons partS450k6h8_15 (ChainAt.cons partS450k6h8_16 (ChainAt.cons partS450k6h8_17 (ChainAt.cons partS450k6h8_18 (ChainAt.endAt partS450k6h8_19))))))

private theorem partS450k6h8_20 : entry true policyS450k6h8 6 8 56547 54971 2 939181 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_21 : entry true policyS450k6h8 6 8 54971 52777 2 925361 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_22 : entry true policyS450k6h8 6 8 52777 49915 2 905761 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_23 : entry true policyS450k6h8 6 8 49915 46035 2 879523 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_24 : entry true policyS450k6h8 6 8 46035 41272 2 842615 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_25 : entry true policyS450k6h8 6 8 41272 35750 2 794909 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_26 : entry true policyS450k6h8 6 8 35750 29334 2 735631 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_27 : entry true policyS450k6h8 6 8 29334 22953 2 659893 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_28 : entry true policyS450k6h8 6 8 22953 16919 2 574401 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_29 : entry true policyS450k6h8 6 8 16919 11355 2 479139 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_30 : entry true policyS450k6h8 6 8 11355 6620 2 368963 7520 15041 = true := by
  decide +kernel

private theorem partS450k6h8_31 : entry true policyS450k6h8 6 8 6620 2632 2 234485 7520 15041 = true := by
  decide +kernel

private theorem chainS450k6h8_32 : ChainAt true policyS450k6h8 6 8 2632 7520 15041 :=
  ChainAt.close (by decide +kernel : min 15041 (Maple.exteriorCost 2632) < 7520)

private theorem chainS450k6h8_28 : ChainAt true policyS450k6h8 6 8 22953 7520 15041 :=
  ChainAt.cons partS450k6h8_28 (ChainAt.cons partS450k6h8_29 (ChainAt.cons partS450k6h8_30 (ChainAt.cons partS450k6h8_31 (chainS450k6h8_32))))

private theorem chainS450k6h8_4 : ChainAt true policyS450k6h8 6 8 56547 0 15041 :=
  ChainAt.split (mid:=7520) (ChainAt.cons partS450k6h8_5 (ChainAt.cons partS450k6h8_6 (ChainAt.cons partS450k6h8_7 (ChainAt.cons partS450k6h8_8 (ChainAt.cons partS450k6h8_9 (ChainAt.cons partS450k6h8_10 (ChainAt.cons partS450k6h8_11 (ChainAt.cons partS450k6h8_12 (chainS450k6h8_13))))))))) (ChainAt.cons partS450k6h8_20 (ChainAt.cons partS450k6h8_21 (ChainAt.cons partS450k6h8_22 (ChainAt.cons partS450k6h8_23 (ChainAt.cons partS450k6h8_24 (ChainAt.cons partS450k6h8_25 (ChainAt.cons partS450k6h8_26 (ChainAt.cons partS450k6h8_27 (chainS450k6h8_28)))))))))

private theorem partS450k6h8_34 : entry true policyS450k6h8 6 8 56547 54359 2 921271 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_35 : entry true policyS450k6h8 6 8 54359 51480 2 901295 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_36 : entry true policyS450k6h8 6 8 51480 47493 2 874285 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_37 : entry true policyS450k6h8 6 8 47493 42583 2 835375 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_38 : entry true policyS450k6h8 6 8 42583 36590 2 784687 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_39 : entry true policyS450k6h8 6 8 36590 29714 2 717739 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_40 : entry true policyS450k6h8 6 8 29714 22791 2 631743 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_41 : entry true policyS450k6h8 6 8 22791 16004 2 530293 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_42 : entry true policyS450k6h8 6 8 16004 9441 2 404733 15041 22562 = true := by
  decide +kernel

private theorem partS450k6h8_43 : entry true policyS450k6h8 6 8 9441 3037 2 212941 15041 22562 = true := by
  decide +kernel

private theorem chainS450k6h8_44 : ChainAt true policyS450k6h8 6 8 3037 15041 22562 :=
  ChainAt.close (by decide +kernel : min 22562 (Maple.exteriorCost 3037) < 15041)

private theorem chainS450k6h8_42 : ChainAt true policyS450k6h8 6 8 16004 15041 22562 :=
  ChainAt.cons partS450k6h8_42 (ChainAt.cons partS450k6h8_43 (chainS450k6h8_44))

private theorem partS450k6h8_45 : entry true policyS450k6h8 6 8 56547 52628 2 902353 22562 30083 = true := by
  decide +kernel

private theorem partS450k6h8_46 : entry true policyS450k6h8 6 8 52628 47489 2 864735 22562 30083 = true := by
  decide +kernel

private theorem partS450k6h8_47 : entry true policyS450k6h8 6 8 47489 41020 2 812599 22562 30083 = true := by
  decide +kernel

private theorem partS450k6h8_48 : entry true policyS450k6h8 6 8 41020 33326 2 741401 22562 30083 = true := by
  decide +kernel

private theorem partS450k6h8_49 : entry true policyS450k6h8 6 8 33326 24880 2 645741 22562 30083 = true := by
  decide +kernel

private theorem partS450k6h8_50 : entry true policyS450k6h8 6 8 24880 16379 2 518763 22562 30083 = true := by
  decide +kernel

private theorem partS450k6h8_51 : entry true policyS450k6h8 6 8 16379 7949 2 339269 22562 30083 = true := by
  decide +kernel

private theorem chainS450k6h8_52 : ChainAt true policyS450k6h8 6 8 7949 22562 30083 :=
  ChainAt.close (by decide +kernel : min 30083 (Maple.exteriorCost 7949) < 22562)

private theorem chainS450k6h8_33 : ChainAt true policyS450k6h8 6 8 56547 15041 30083 :=
  ChainAt.split (mid:=22562) (ChainAt.cons partS450k6h8_34 (ChainAt.cons partS450k6h8_35 (ChainAt.cons partS450k6h8_36 (ChainAt.cons partS450k6h8_37 (ChainAt.cons partS450k6h8_38 (ChainAt.cons partS450k6h8_39 (ChainAt.cons partS450k6h8_40 (ChainAt.cons partS450k6h8_41 (chainS450k6h8_42))))))))) (ChainAt.cons partS450k6h8_45 (ChainAt.cons partS450k6h8_46 (ChainAt.cons partS450k6h8_47 (ChainAt.cons partS450k6h8_48 (ChainAt.cons partS450k6h8_49 (ChainAt.cons partS450k6h8_50 (ChainAt.cons partS450k6h8_51 (chainS450k6h8_52))))))))

private theorem chainS450k6h8_3 : ChainAt true policyS450k6h8 6 8 56547 0 30083 :=
  ChainAt.split (mid:=15041) (chainS450k6h8_4) (chainS450k6h8_33)

private theorem partS450k6h8_54 : entry true policyS450k6h8 6 8 56547 53023 2 882301 30083 45125 = true := by
  decide +kernel

private theorem partS450k6h8_55 : entry true policyS450k6h8 6 8 53023 48478 2 847041 30083 45125 = true := by
  decide +kernel

private theorem partS450k6h8_56 : entry true policyS450k6h8 6 8 48478 42727 2 799065 30083 45125 = true := by
  decide +kernel

private theorem partS450k6h8_57 : entry true policyS450k6h8 6 8 42727 35884 2 733441 30083 45125 = true := by
  decide +kernel

private theorem partS450k6h8_58 : entry true policyS450k6h8 6 8 35884 28265 2 645771 30083 45125 = true := by
  decide +kernel

private theorem partS450k6h8_59 : entry true policyS450k6h8 6 8 28265 20313 2 529061 30083 45125 = true := by
  decide +kernel

private theorem partS450k6h8_60 : entry true policyS450k6h8 6 8 20313 11036 2 361755 30083 45125 = true := by
  decide +kernel

private theorem chainS450k6h8_61 : ChainAt true policyS450k6h8 6 8 11036 30083 45125 :=
  ChainAt.close (by decide +kernel : min 45125 (Maple.exteriorCost 11036) < 30083)

private theorem partS450k6h8_62 : entry true policyS450k6h8 6 8 56547 52443 2 838149 45125 60167 = true := by
  decide +kernel

private theorem partS450k6h8_63 : entry true policyS450k6h8 6 8 52443 47289 2 792557 45125 60167 = true := by
  decide +kernel

private theorem partS450k6h8_64 : entry true policyS450k6h8 6 8 47289 40749 2 730681 45125 60167 = true := by
  decide +kernel

private theorem partS450k6h8_65 : entry true policyS450k6h8 6 8 40749 33004 2 642179 45125 60167 = true := by
  decide +kernel

private theorem partS450k6h8_66 : entry true policyS450k6h8 6 8 33004 24270 2 513831 45125 60167 = true := by
  decide +kernel

private theorem partS450k6h8_67 : entry true policyS450k6h8 6 8 24270 12022 2 283573 45125 60167 = true := by
  decide +kernel

private theorem chainS450k6h8_68 : ChainAt true policyS450k6h8 6 8 12022 45125 60167 :=
  ChainAt.close (by decide +kernel : min 60167 (Maple.exteriorCost 12022) < 45125)

private theorem chainS450k6h8_53 : ChainAt true policyS450k6h8 6 8 56547 30083 60167 :=
  ChainAt.split (mid:=45125) (ChainAt.cons partS450k6h8_54 (ChainAt.cons partS450k6h8_55 (ChainAt.cons partS450k6h8_56 (ChainAt.cons partS450k6h8_57 (ChainAt.cons partS450k6h8_58 (ChainAt.cons partS450k6h8_59 (ChainAt.cons partS450k6h8_60 (chainS450k6h8_61)))))))) (ChainAt.cons partS450k6h8_62 (ChainAt.cons partS450k6h8_63 (ChainAt.cons partS450k6h8_64 (ChainAt.cons partS450k6h8_65 (ChainAt.cons partS450k6h8_66 (ChainAt.cons partS450k6h8_67 (chainS450k6h8_68)))))))

private theorem chainS450k6h8_2 : ChainAt true policyS450k6h8 6 8 56547 0 60167 :=
  ChainAt.split (mid:=30083) (chainS450k6h8_3) (chainS450k6h8_53)

private theorem partS450k6h8_70 : entry true policyS450k6h8 6 8 56547 52997 2 787073 60167 90251 = true := by
  decide +kernel

private theorem partS450k6h8_71 : entry true policyS450k6h8 6 8 52997 48198 2 742665 60167 90251 = true := by
  decide +kernel

private theorem partS450k6h8_72 : entry true policyS450k6h8 6 8 48198 41982 2 676981 60167 90251 = true := by
  decide +kernel

private theorem partS450k6h8_73 : entry true policyS450k6h8 6 8 41982 33945 2 577947 60167 90251 = true := by
  decide +kernel

private theorem partS450k6h8_74 : entry true policyS450k6h8 6 8 33945 20657 2 401495 60167 90251 = true := by
  decide +kernel

private theorem chainS450k6h8_75 : ChainAt true policyS450k6h8 6 8 20657 60167 90251 :=
  ChainAt.close (by decide +kernel : min 90251 (Maple.exteriorCost 20657) < 60167)

private theorem partS450k6h8_76 : entry true policyS450k6h8 6 8 56547 48674 2 649535 90251 1000000 = true := by
  decide +kernel

private theorem partS450k6h8_77 : entry true policyS450k6h8 6 8 48674 34101 2 484431 90251 1000000 = true := by
  decide +kernel

private theorem chainS450k6h8_78 : ChainAt true policyS450k6h8 6 8 34101 90251 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 34101) < 90251)

private theorem chainS450k6h8_69 : ChainAt true policyS450k6h8 6 8 56547 60167 1000000 :=
  ChainAt.split (mid:=90251) (ChainAt.cons partS450k6h8_70 (ChainAt.cons partS450k6h8_71 (ChainAt.cons partS450k6h8_72 (ChainAt.cons partS450k6h8_73 (ChainAt.cons partS450k6h8_74 (chainS450k6h8_75)))))) (ChainAt.cons partS450k6h8_76 (ChainAt.cons partS450k6h8_77 (chainS450k6h8_78)))

private theorem chainS450k6h8_1 : ChainAt true policyS450k6h8 6 8 56547 0 1000000 :=
  ChainAt.split (mid:=60167) (chainS450k6h8_2) (chainS450k6h8_69)

private theorem coverS450k6h8 : Covers true policyS450k6h8 6 8 :=
  ChainAt.cons partS450k6h8_0 (chainS450k6h8_1)

theorem rangeS450k6h8 : Section true 450 499 6 8 :=
  section_of (N:=450) (M:=499) (k:=6) (H:=8) (p:=9054) (u:=87898) (P:=8989) coverS450k6h8 tollS450k6h8 gainS450k6h8
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
