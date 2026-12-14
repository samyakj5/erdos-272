module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 583 to 589, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP583k19h19 : Mid.Policy := ⟨583, 589, 8, 5, 10798, 100266, false⟩

private theorem gainP583k19h19 : WorstPoint.Gram.checkGain false 19 38813 583 7 = true := by
  decide +kernel

private theorem tollP583k19h19 : WorstPoint.crestToll policyP583k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP583k19h19_0 : entry false policyP583k19h19 19 19 254000 174739 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_1 : entry false policyP583k19h19 19 19 174739 157700 4 1675583 0 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_2 : entry false policyP583k19h19 19 19 157700 150056 4 1591971 0 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_3 : entry false policyP583k19h19 19 19 150056 146155 5 1552995 0 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_4 : entry false policyP583k19h19 19 19 146155 144027 5 1532721 0 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_5 : entry false policyP583k19h19 19 19 144027 142688 5 1521547 0 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_6 : entry false policyP583k19h19 19 19 142688 142022 5 1514475 0 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_7 : entry false policyP583k19h19 19 19 142022 141680 5 1510945 0 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_9 : entry false policyP583k19h19 19 19 141680 132214 5 1509129 0 170880 = true := by
  decide +kernel

private theorem partP583k19h19_10 : entry false policyP583k19h19 19 19 132214 128475 5 1457961 0 170880 = true := by
  decide +kernel

private theorem partP583k19h19_11 : entry false policyP583k19h19 19 19 128475 126540 5 1437249 0 170880 = true := by
  decide +kernel

private theorem partP583k19h19_12 : entry false policyP583k19h19 19 19 126540 125847 5 1426411 0 170880 = true := by
  decide +kernel

private theorem partP583k19h19_13 : entry false policyP583k19h19 19 19 125847 125603 5 1422509 0 170880 = true := by
  decide +kernel

private theorem partP583k19h19_15 : entry false policyP583k19h19 19 19 125603 118909 5 1421133 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_16 : entry false policyP583k19h19 19 19 118909 112473 5 1382839 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_17 : entry false policyP583k19h19 19 19 112473 108306 5 1344991 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_18 : entry false policyP583k19h19 19 19 108306 106066 5 1319907 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_19 : entry false policyP583k19h19 19 19 106066 103668 5 583721889942 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_20 : entry false policyP583k19h19 19 19 103668 100826 5 592951884362 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_21 : entry false policyP583k19h19 19 19 100826 97552 5 603943877578 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_22 : entry false policyP583k19h19 19 19 97552 93691 5 616681869524 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_23 : entry false policyP583k19h19 19 19 93691 89235 5 631805859674 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_24 : entry false policyP583k19h19 19 19 89235 83890 5 649399847798 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_25 : entry false policyP583k19h19 19 19 83890 77811 5 670709832770 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_26 : entry false policyP583k19h19 19 19 77811 70716 5 695225814520 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_27 : entry false policyP583k19h19 19 19 70716 62379 4 1067210 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_28 : entry false policyP583k19h19 19 19 62379 50564 4 1002542 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_29 : entry false policyP583k19h19 19 19 50564 33694 4 902968 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_30 : entry false policyP583k19h19 19 19 33694 6880 4 737748 0 85440 = true := by
  decide +kernel

private theorem partP583k19h19_31 : entry false policyP583k19h19 19 19 6880 0 2 335294 0 85440 = true := by
  decide +kernel

private theorem chainP583k19h19_27 : ChainAt false policyP583k19h19 19 19 70716 0 85440 :=
  ChainAt.cons partP583k19h19_27 (ChainAt.cons partP583k19h19_28 (ChainAt.cons partP583k19h19_29 (ChainAt.cons partP583k19h19_30 (ChainAt.endAt partP583k19h19_31))))

private theorem partP583k19h19_32 : entry false policyP583k19h19 19 19 125603 117734 5 1338577 85440 170880 = true := by
  decide +kernel

private theorem partP583k19h19_33 : entry false policyP583k19h19 19 19 117734 113223 5 1283185 85440 170880 = true := by
  decide +kernel

private theorem partP583k19h19_34 : entry false policyP583k19h19 19 19 113223 110503 5 1250147 85440 170880 = true := by
  decide +kernel

private theorem partP583k19h19_35 : entry false policyP583k19h19 19 19 110503 108928 5 1229725 85440 170880 = true := by
  decide +kernel

private theorem partP583k19h19_36 : entry false policyP583k19h19 19 19 108928 108043 5 1217717 85440 170880 = true := by
  decide +kernel

private theorem partP583k19h19_37 : entry false policyP583k19h19 19 19 108043 107567 5 1210909 85440 170880 = true := by
  decide +kernel

private theorem partP583k19h19_38 : entry false policyP583k19h19 19 19 107567 107309 5 1207229 85440 170880 = true := by
  decide +kernel

private theorem partP583k19h19_40 : entry false policyP583k19h19 19 19 107309 104619 5 1205229 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_41 : entry false policyP583k19h19 19 19 104619 102236 5 275721459856 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_42 : entry false policyP583k19h19 19 19 102236 99388 5 284553449628 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_43 : entry false policyP583k19h19 19 19 99388 96009 5 295155436958 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_44 : entry false policyP583k19h19 19 19 96009 91918 5 307803421248 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_45 : entry false policyP583k19h19 19 19 91918 87041 5 323217401138 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_46 : entry false policyP583k19h19 19 19 87041 81115 5 341739375394 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_47 : entry false policyP583k19h19 19 19 81115 73983 5 364469341056 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_48 : entry false policyP583k19h19 19 19 73983 65097 5 392159294154 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_49 : entry false policyP583k19h19 19 19 65097 53116 5 796670 85440 128160 = true := by
  decide +kernel

private theorem partP583k19h19_50 : entry false policyP583k19h19 19 19 53116 33399 5 616586 85440 128160 = true := by
  decide +kernel

private theorem chainP583k19h19_51 : ChainAt false policyP583k19h19 19 19 33399 85440 128160 :=
  ChainAt.close (by decide +kernel : min 128160 (Maple.exteriorCost 33399) < 85440)

private theorem chainP583k19h19_44 : ChainAt false policyP583k19h19 19 19 96009 85440 128160 :=
  ChainAt.cons partP583k19h19_44 (ChainAt.cons partP583k19h19_45 (ChainAt.cons partP583k19h19_46 (ChainAt.cons partP583k19h19_47 (ChainAt.cons partP583k19h19_48 (ChainAt.cons partP583k19h19_49 (ChainAt.cons partP583k19h19_50 (chainP583k19h19_51)))))))

private theorem partP583k19h19_52 : entry false policyP583k19h19 19 19 107309 104770 5 1130099 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_53 : entry false policyP583k19h19 19 19 104770 102986 5 1106437 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_54 : entry false policyP583k19h19 19 19 102986 101809 5 1089407 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_55 : entry false policyP583k19h19 19 19 101809 101052 5 1077979 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_56 : entry false policyP583k19h19 19 19 101052 100591 5 1070543 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_57 : entry false policyP583k19h19 19 19 100591 100328 5 1065981 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_58 : entry false policyP583k19h19 19 19 100328 100023 5 138597201962 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_59 : entry false policyP583k19h19 19 19 100023 99645 5 139713200036 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_60 : entry false policyP583k19h19 19 19 99645 99192 5 141097197632 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_61 : entry false policyP583k19h19 19 19 99192 98640 5 142757194730 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_62 : entry false policyP583k19h19 19 19 98640 97969 5 144781191160 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_63 : entry false policyP583k19h19 19 19 97969 96992 5 147245186770 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_64 : entry false policyP583k19h19 19 19 96992 95865 5 150837180272 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_65 : entry false policyP583k19h19 19 19 95865 94467 5 154989172618 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_66 : entry false policyP583k19h19 19 19 94467 92682 5 160149162874 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_67 : entry false policyP583k19h19 19 19 92682 90501 5 166755150002 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_68 : entry false policyP583k19h19 19 19 90501 87784 5 174855133566 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_69 : entry false policyP583k19h19 19 19 87784 84298 5 184989111876 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_70 : entry false policyP583k19h19 19 19 84298 79883 5 198061081740 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_71 : entry false policyP583k19h19 19 19 79883 73431 5 824232 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_72 : entry false policyP583k19h19 19 19 73431 62756 5 723852 128160 170880 = true := by
  decide +kernel

private theorem partP583k19h19_73 : entry false policyP583k19h19 19 19 62756 40447 5 280694751514 128160 170880 = true := by
  decide +kernel

private theorem chainP583k19h19_74 : ChainAt false policyP583k19h19 19 19 40447 128160 170880 :=
  ChainAt.close (by decide +kernel : min 170880 (Maple.exteriorCost 40447) < 128160)

private theorem chainP583k19h19_70 : ChainAt false policyP583k19h19 19 19 84298 128160 170880 :=
  ChainAt.cons partP583k19h19_70 (ChainAt.cons partP583k19h19_71 (ChainAt.cons partP583k19h19_72 (ChainAt.cons partP583k19h19_73 (chainP583k19h19_74))))

private theorem chainP583k19h19_56 : ChainAt false policyP583k19h19 19 19 101052 128160 170880 :=
  ChainAt.cons partP583k19h19_56 (ChainAt.cons partP583k19h19_57 (ChainAt.cons partP583k19h19_58 (ChainAt.cons partP583k19h19_59 (ChainAt.cons partP583k19h19_60 (ChainAt.cons partP583k19h19_61 (ChainAt.cons partP583k19h19_62 (ChainAt.cons partP583k19h19_63 (ChainAt.cons partP583k19h19_64 (ChainAt.cons partP583k19h19_65 (ChainAt.cons partP583k19h19_66 (ChainAt.cons partP583k19h19_67 (ChainAt.cons partP583k19h19_68 (ChainAt.cons partP583k19h19_69 (chainP583k19h19_70))))))))))))))

private theorem chainP583k19h19_39 : ChainAt false policyP583k19h19 19 19 107309 85440 170880 :=
  ChainAt.split (mid:=128160) (ChainAt.cons partP583k19h19_40 (ChainAt.cons partP583k19h19_41 (ChainAt.cons partP583k19h19_42 (ChainAt.cons partP583k19h19_43 (chainP583k19h19_44))))) (ChainAt.cons partP583k19h19_52 (ChainAt.cons partP583k19h19_53 (ChainAt.cons partP583k19h19_54 (ChainAt.cons partP583k19h19_55 (chainP583k19h19_56)))))

private theorem chainP583k19h19_14 : ChainAt false policyP583k19h19 19 19 125603 0 170880 :=
  ChainAt.split (mid:=85440) (ChainAt.cons partP583k19h19_15 (ChainAt.cons partP583k19h19_16 (ChainAt.cons partP583k19h19_17 (ChainAt.cons partP583k19h19_18 (ChainAt.cons partP583k19h19_19 (ChainAt.cons partP583k19h19_20 (ChainAt.cons partP583k19h19_21 (ChainAt.cons partP583k19h19_22 (ChainAt.cons partP583k19h19_23 (ChainAt.cons partP583k19h19_24 (ChainAt.cons partP583k19h19_25 (ChainAt.cons partP583k19h19_26 (chainP583k19h19_27))))))))))))) (ChainAt.cons partP583k19h19_32 (ChainAt.cons partP583k19h19_33 (ChainAt.cons partP583k19h19_34 (ChainAt.cons partP583k19h19_35 (ChainAt.cons partP583k19h19_36 (ChainAt.cons partP583k19h19_37 (ChainAt.cons partP583k19h19_38 (chainP583k19h19_39))))))))

private theorem chainP583k19h19_13 : ChainAt false policyP583k19h19 19 19 125847 0 170880 :=
  ChainAt.cons partP583k19h19_13 (chainP583k19h19_14)

private theorem partP583k19h19_75 : entry false policyP583k19h19 19 19 141680 132333 5 1353557 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_76 : entry false policyP583k19h19 19 19 132333 125527 5 1276447 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_77 : entry false policyP583k19h19 19 19 125527 120213 5 1216015 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_78 : entry false policyP583k19h19 19 19 120213 116070 5 1165741 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_79 : entry false policyP583k19h19 19 19 116070 112601 5 1124297 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_80 : entry false policyP583k19h19 19 19 112601 109708 5 1087819 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_81 : entry false policyP583k19h19 19 19 109708 107264 5 1055967 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_82 : entry false policyP583k19h19 19 19 107264 105114 5 1027903 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_83 : entry false policyP583k19h19 19 19 105114 103117 5 1002223 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_84 : entry false policyP583k19h19 19 19 103117 101349 5 977437 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_85 : entry false policyP583k19h19 19 19 101349 99757 5 954651 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_86 : entry false policyP583k19h19 19 19 99757 98296 5 933381 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_87 : entry false policyP583k19h19 19 19 98296 96895 5 913159 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_88 : entry false policyP583k19h19 19 19 96895 95348 5 893067 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_89 : entry false policyP583k19h19 19 19 95348 93813 5 869989 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_90 : entry false policyP583k19h19 19 19 93813 91374 5 846038 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_91 : entry false policyP583k19h19 19 19 91374 86993 5 20512825940 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_92 : entry false policyP583k19h19 19 19 86993 78346 5 36572758204 170880 1000000 = true := by
  decide +kernel

private theorem partP583k19h19_93 : entry false policyP583k19h19 19 19 78346 57191 5 68622471302 170880 1000000 = true := by
  decide +kernel

private theorem chainP583k19h19_94 : ChainAt false policyP583k19h19 19 19 57191 170880 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 57191) < 170880)

private theorem chainP583k19h19_93 : ChainAt false policyP583k19h19 19 19 78346 170880 1000000 :=
  ChainAt.cons partP583k19h19_93 (chainP583k19h19_94)

private theorem chainP583k19h19_79 : ChainAt false policyP583k19h19 19 19 116070 170880 1000000 :=
  ChainAt.cons partP583k19h19_79 (ChainAt.cons partP583k19h19_80 (ChainAt.cons partP583k19h19_81 (ChainAt.cons partP583k19h19_82 (ChainAt.cons partP583k19h19_83 (ChainAt.cons partP583k19h19_84 (ChainAt.cons partP583k19h19_85 (ChainAt.cons partP583k19h19_86 (ChainAt.cons partP583k19h19_87 (ChainAt.cons partP583k19h19_88 (ChainAt.cons partP583k19h19_89 (ChainAt.cons partP583k19h19_90 (ChainAt.cons partP583k19h19_91 (ChainAt.cons partP583k19h19_92 (chainP583k19h19_93))))))))))))))

private theorem chainP583k19h19_8 : ChainAt false policyP583k19h19 19 19 141680 0 1000000 :=
  ChainAt.split (mid:=170880) (ChainAt.cons partP583k19h19_9 (ChainAt.cons partP583k19h19_10 (ChainAt.cons partP583k19h19_11 (ChainAt.cons partP583k19h19_12 (chainP583k19h19_13))))) (ChainAt.cons partP583k19h19_75 (ChainAt.cons partP583k19h19_76 (ChainAt.cons partP583k19h19_77 (ChainAt.cons partP583k19h19_78 (chainP583k19h19_79)))))

private theorem coverP583k19h19 : Covers false policyP583k19h19 19 19 :=
  ChainAt.cons partP583k19h19_0 (ChainAt.cons partP583k19h19_1 (ChainAt.cons partP583k19h19_2 (ChainAt.cons partP583k19h19_3 (ChainAt.cons partP583k19h19_4 (ChainAt.cons partP583k19h19_5 (ChainAt.cons partP583k19h19_6 (ChainAt.cons partP583k19h19_7 (chainP583k19h19_8))))))))

theorem rangeP583k19h19 : Section false 583 589 19 19 :=
  section_of (p:=10798) (u:=100266) (P:=38813) coverP583k19h19 tollP583k19h19 gainP583k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
