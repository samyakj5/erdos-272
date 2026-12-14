module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 604 to 631, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP604k16h16 : Mid.Policy := ⟨604, 631, 8, 5, 9569, 97139, false⟩

private theorem gainP604k16h16 : WorstPoint.Gram.checkGain false 16 33317 604 28 = true := by
  decide +kernel

private theorem tollP604k16h16 : WorstPoint.crestToll policyP604k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP604k16h16_0 : entry false policyP604k16h16 16 16 254000 159244 3 999 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_1 : entry false policyP604k16h16 16 16 159244 130602 3 1599727 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_2 : entry false policyP604k16h16 16 16 130602 117209 3 1449067 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_3 : entry false policyP604k16h16 16 16 117209 102411 4 1372943 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_4 : entry false policyP604k16h16 16 16 102411 90890 4 1283581 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_5 : entry false policyP604k16h16 16 16 90890 82455 4 1209431 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_6 : entry false policyP604k16h16 16 16 82455 76288 4 1152111 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_7 : entry false policyP604k16h16 16 16 76288 71742 4 1108323 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_8 : entry false policyP604k16h16 16 16 71742 68527 4 1074899 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_9 : entry false policyP604k16h16 16 16 68527 66042 4 1050619 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_10 : entry false policyP604k16h16 16 16 66042 64212 4 1031457 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_11 : entry false policyP604k16h16 16 16 64212 62910 4 1017115 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_12 : entry false policyP604k16h16 16 16 62910 62000 4 1006787 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_13 : entry false policyP604k16h16 16 16 62000 61344 4 999503 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_14 : entry false policyP604k16h16 16 16 61344 60887 4 994221 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_15 : entry false policyP604k16h16 16 16 60887 60560 4 990523 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_16 : entry false policyP604k16h16 16 16 60560 60312 4 987869 0 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_18 : entry false policyP604k16h16 16 16 60312 56271 4 985853 0 64468 = true := by
  decide +kernel

private theorem partP604k16h16_19 : entry false policyP604k16h16 16 16 56271 53787 4 952373 0 64468 = true := by
  decide +kernel

private theorem partP604k16h16_20 : entry false policyP604k16h16 16 16 53787 52292 4 931193 0 64468 = true := by
  decide +kernel

private theorem partP604k16h16_21 : entry false policyP604k16h16 16 16 52292 51381 4 918209 0 64468 = true := by
  decide +kernel

private theorem partP604k16h16_22 : entry false policyP604k16h16 16 16 51381 50834 4 910207 0 64468 = true := by
  decide +kernel

private theorem partP604k16h16_23 : entry false policyP604k16h16 16 16 50834 50495 4 905367 0 64468 = true := by
  decide +kernel

private theorem partP604k16h16_25 : entry false policyP604k16h16 16 16 50495 48309 4 902355 0 32234 = true := by
  decide +kernel

private theorem partP604k16h16_26 : entry false policyP604k16h16 16 16 48309 46989 4 882685 0 32234 = true := by
  decide +kernel

private theorem partP604k16h16_27 : entry false policyP604k16h16 16 16 46989 46115 4 870589 0 32234 = true := by
  decide +kernel

private theorem partP604k16h16_28 : entry false policyP604k16h16 16 16 46115 45592 4 862489 0 32234 = true := by
  decide +kernel

private theorem partP604k16h16_29 : entry false policyP604k16h16 16 16 45592 45287 4 857603 0 32234 = true := by
  decide +kernel

private theorem partP604k16h16_31 : entry false policyP604k16h16 16 16 45287 44045 4 854741 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_32 : entry false policyP604k16h16 16 16 44045 43271 4 842989 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_33 : entry false policyP604k16h16 16 16 43271 42738 4 835579 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_34 : entry false policyP604k16h16 16 16 42738 41997 4 913385743822 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_35 : entry false policyP604k16h16 16 16 41997 40622 4 916769740006 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_36 : entry false policyP604k16h16 16 16 40622 38187 4 923067732774 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_37 : entry false policyP604k16h16 16 16 38187 33787 4 934275719444 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_38 : entry false policyP604k16h16 16 16 33787 25728 4 954715693474 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_39 : entry false policyP604k16h16 16 16 25728 10642 4 992799637908 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_40 : entry false policyP604k16h16 16 16 10642 0 2 416152 0 16117 = true := by
  decide +kernel

private theorem partP604k16h16_41 : entry false policyP604k16h16 16 16 45287 44007 4 808207 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_42 : entry false policyP604k16h16 16 16 44007 43200 4 794835 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_43 : entry false policyP604k16h16 16 16 43200 42680 4 786281 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_44 : entry false policyP604k16h16 16 16 42680 42366 4 780717 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_45 : entry false policyP604k16h16 16 16 42366 41846 4 851939629276 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_46 : entry false policyP604k16h16 16 16 41846 40891 4 854289625994 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_47 : entry false policyP604k16h16 16 16 40891 39168 4 858611619862 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_48 : entry false policyP604k16h16 16 16 39168 36062 4 866437608432 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_49 : entry false policyP604k16h16 16 16 36062 30427 4 880635586524 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_50 : entry false policyP604k16h16 16 16 30427 19998 4 906693541548 16117 32234 = true := by
  decide +kernel

private theorem partP604k16h16_51 : entry false policyP604k16h16 16 16 19998 0 3 474004 16117 32234 = true := by
  decide +kernel

private theorem chainP604k16h16_30 : ChainAt false policyP604k16h16 16 16 45287 0 32234 :=
  ChainAt.split (mid:=16117) (ChainAt.cons partP604k16h16_31 (ChainAt.cons partP604k16h16_32 (ChainAt.cons partP604k16h16_33 (ChainAt.cons partP604k16h16_34 (ChainAt.cons partP604k16h16_35 (ChainAt.cons partP604k16h16_36 (ChainAt.cons partP604k16h16_37 (ChainAt.cons partP604k16h16_38 (ChainAt.cons partP604k16h16_39 (ChainAt.endAt partP604k16h16_40)))))))))) (ChainAt.cons partP604k16h16_41 (ChainAt.cons partP604k16h16_42 (ChainAt.cons partP604k16h16_43 (ChainAt.cons partP604k16h16_44 (ChainAt.cons partP604k16h16_45 (ChainAt.cons partP604k16h16_46 (ChainAt.cons partP604k16h16_47 (ChainAt.cons partP604k16h16_48 (ChainAt.cons partP604k16h16_49 (ChainAt.cons partP604k16h16_50 (ChainAt.endAt partP604k16h16_51)))))))))))

private theorem chainP604k16h16_27 : ChainAt false policyP604k16h16 16 16 46989 0 32234 :=
  ChainAt.cons partP604k16h16_27 (ChainAt.cons partP604k16h16_28 (ChainAt.cons partP604k16h16_29 (chainP604k16h16_30)))

private theorem partP604k16h16_52 : entry false policyP604k16h16 16 16 50495 48232 4 812429 32234 64468 = true := by
  decide +kernel

private theorem partP604k16h16_53 : entry false policyP604k16h16 16 16 48232 46826 4 787699 32234 64468 = true := by
  decide +kernel

private theorem partP604k16h16_54 : entry false policyP604k16h16 16 16 46826 45748 4 771897 32234 64468 = true := by
  decide +kernel

private theorem partP604k16h16_55 : entry false policyP604k16h16 16 16 45748 45052 4 759537 32234 64468 = true := by
  decide +kernel

private theorem partP604k16h16_56 : entry false policyP604k16h16 16 16 45052 44621 4 751439 32234 64468 = true := by
  decide +kernel

private theorem partP604k16h16_57 : entry false policyP604k16h16 16 16 44621 44346 4 746375 32234 64468 = true := by
  decide +kernel

private theorem partP604k16h16_59 : entry false policyP604k16h16 16 16 44346 43060 4 743125 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_60 : entry false policyP604k16h16 16 16 43060 42173 4 727711 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_61 : entry false policyP604k16h16 16 16 42173 41587 4 716865 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_62 : entry false policyP604k16h16 16 16 41587 40761 4 792825502422 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_63 : entry false policyP604k16h16 16 16 40761 39239 4 796525495740 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_64 : entry false policyP604k16h16 16 16 39239 36464 4 803363482984 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_65 : entry false policyP604k16h16 16 16 36464 31342 4 815897458078 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_66 : entry false policyP604k16h16 16 16 31342 21752 4 839271405000 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_67 : entry false policyP604k16h16 16 16 21752 0 4 375088 32234 48351 = true := by
  decide +kernel

private theorem partP604k16h16_68 : entry false policyP604k16h16 16 16 44346 42356 4 676477 48351 64468 = true := by
  decide +kernel

private theorem partP604k16h16_69 : entry false policyP604k16h16 16 16 42356 40738 5 648155 48351 64468 = true := by
  decide +kernel

private theorem partP604k16h16_70 : entry false policyP604k16h16 16 16 40738 38931 5 623999 48351 64468 = true := by
  decide +kernel

private theorem partP604k16h16_71 : entry false policyP604k16h16 16 16 38931 35813 4 742521338152 48351 64468 = true := by
  decide +kernel

private theorem partP604k16h16_72 : entry false policyP604k16h16 16 16 35813 29858 4 756469298892 48351 64468 = true := by
  decide +kernel

private theorem partP604k16h16_73 : entry false policyP604k16h16 16 16 29858 15741 4 416870 48351 64468 = true := by
  decide +kernel

private theorem chainP604k16h16_74 : ChainAt false policyP604k16h16 16 16 15741 48351 64468 :=
  ChainAt.close (by decide +kernel : min 64468 (Maple.exteriorCost 15741) < 48351)

private theorem chainP604k16h16_58 : ChainAt false policyP604k16h16 16 16 44346 32234 64468 :=
  ChainAt.split (mid:=48351) (ChainAt.cons partP604k16h16_59 (ChainAt.cons partP604k16h16_60 (ChainAt.cons partP604k16h16_61 (ChainAt.cons partP604k16h16_62 (ChainAt.cons partP604k16h16_63 (ChainAt.cons partP604k16h16_64 (ChainAt.cons partP604k16h16_65 (ChainAt.cons partP604k16h16_66 (ChainAt.endAt partP604k16h16_67))))))))) (ChainAt.cons partP604k16h16_68 (ChainAt.cons partP604k16h16_69 (ChainAt.cons partP604k16h16_70 (ChainAt.cons partP604k16h16_71 (ChainAt.cons partP604k16h16_72 (ChainAt.cons partP604k16h16_73 (chainP604k16h16_74)))))))

private theorem chainP604k16h16_54 : ChainAt false policyP604k16h16 16 16 46826 32234 64468 :=
  ChainAt.cons partP604k16h16_54 (ChainAt.cons partP604k16h16_55 (ChainAt.cons partP604k16h16_56 (ChainAt.cons partP604k16h16_57 (chainP604k16h16_58))))

private theorem chainP604k16h16_24 : ChainAt false policyP604k16h16 16 16 50495 0 64468 :=
  ChainAt.split (mid:=32234) (ChainAt.cons partP604k16h16_25 (ChainAt.cons partP604k16h16_26 (chainP604k16h16_27))) (ChainAt.cons partP604k16h16_52 (ChainAt.cons partP604k16h16_53 (chainP604k16h16_54)))

private theorem partP604k16h16_75 : entry false policyP604k16h16 16 16 60312 55952 4 814997 64468 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_76 : entry false policyP604k16h16 16 16 55952 52258 4 761823 64468 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_77 : entry false policyP604k16h16 16 16 52258 49023 4 712973 64468 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_78 : entry false policyP604k16h16 16 16 49023 46230 4 666535 64468 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_79 : entry false policyP604k16h16 16 16 46230 43587 4 622917 64468 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_80 : entry false policyP604k16h16 16 16 43587 40135 5 577725 64468 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_81 : entry false policyP604k16h16 16 16 40135 34907 5 510655 64468 1000000 = true := by
  decide +kernel

private theorem partP604k16h16_82 : entry false policyP604k16h16 16 16 34907 23688 4 698651074802 64468 1000000 = true := by
  decide +kernel

private theorem chainP604k16h16_83 : ChainAt false policyP604k16h16 16 16 23688 64468 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23688) < 64468)

private theorem chainP604k16h16_17 : ChainAt false policyP604k16h16 16 16 60312 0 1000000 :=
  ChainAt.split (mid:=64468) (ChainAt.cons partP604k16h16_18 (ChainAt.cons partP604k16h16_19 (ChainAt.cons partP604k16h16_20 (ChainAt.cons partP604k16h16_21 (ChainAt.cons partP604k16h16_22 (ChainAt.cons partP604k16h16_23 (chainP604k16h16_24))))))) (ChainAt.cons partP604k16h16_75 (ChainAt.cons partP604k16h16_76 (ChainAt.cons partP604k16h16_77 (ChainAt.cons partP604k16h16_78 (ChainAt.cons partP604k16h16_79 (ChainAt.cons partP604k16h16_80 (ChainAt.cons partP604k16h16_81 (ChainAt.cons partP604k16h16_82 (chainP604k16h16_83)))))))))

private theorem chainP604k16h16_13 : ChainAt false policyP604k16h16 16 16 62000 0 1000000 :=
  ChainAt.cons partP604k16h16_13 (ChainAt.cons partP604k16h16_14 (ChainAt.cons partP604k16h16_15 (ChainAt.cons partP604k16h16_16 (chainP604k16h16_17))))

private theorem coverP604k16h16 : Covers false policyP604k16h16 16 16 :=
  ChainAt.cons partP604k16h16_0 (ChainAt.cons partP604k16h16_1 (ChainAt.cons partP604k16h16_2 (ChainAt.cons partP604k16h16_3 (ChainAt.cons partP604k16h16_4 (ChainAt.cons partP604k16h16_5 (ChainAt.cons partP604k16h16_6 (ChainAt.cons partP604k16h16_7 (ChainAt.cons partP604k16h16_8 (ChainAt.cons partP604k16h16_9 (ChainAt.cons partP604k16h16_10 (ChainAt.cons partP604k16h16_11 (ChainAt.cons partP604k16h16_12 (chainP604k16h16_13)))))))))))))

theorem rangeP604k16h16 : Section false 604 631 16 16 :=
  section_of (p:=9569) (u:=97139) (P:=33317) coverP604k16h16 tollP604k16h16 gainP604k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
