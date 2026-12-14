module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 463 to 474, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP463k18h18 : Mid.Policy := ⟨463, 474, 36, 18, 12996, 101474, false⟩

private theorem gainP463k18h18 : WorstPoint.Gram.checkGain false 18 34540 463 12 = true := by
  decide +kernel

private theorem tollP463k18h18 : WorstPoint.crestToll policyP463k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP463k18h18_1 : entry false policyP463k18h18 18 18 254000 243427 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partP463k18h18_2 : entry false policyP463k18h18 18 18 243427 241730 4 6255984789 0 500000 = true := by
  decide +kernel

private theorem partP463k18h18_4 : entry false policyP463k18h18 18 18 241730 226664 5 6055977697 0 250000 = true := by
  decide +kernel

private theorem partP463k18h18_5 : entry false policyP463k18h18 18 18 226664 215830 5 6055915425 0 250000 = true := by
  decide +kernel

private theorem partP463k18h18_6 : entry false policyP463k18h18 18 18 215830 210412 5 5655868957 0 250000 = true := by
  decide +kernel

private theorem partP463k18h18_7 : entry false policyP463k18h18 18 18 210412 207779 5 5655845483 0 250000 = true := by
  decide +kernel

private theorem partP463k18h18_9 : entry false policyP463k18h18 18 18 207779 197433 5 5453833765 0 125000 = true := by
  decide +kernel

private theorem partP463k18h18_10 : entry false policyP463k18h18 18 18 197433 190806 5 5453787791 0 125000 = true := by
  decide +kernel

private theorem partP463k18h18_11 : entry false policyP463k18h18 18 18 190806 186840 5 5253757507 0 125000 = true := by
  decide +kernel

private theorem partP463k18h18_12 : entry false policyP463k18h18 18 18 186840 182321 5 5253739253 0 125000 = true := by
  decide +kernel

private theorem partP463k18h18_13 : entry false policyP463k18h18 18 18 182321 177911 5 5253718217 0 125000 = true := by
  decide +kernel

private theorem partP463k18h18_14 : entry false policyP463k18h18 18 18 177911 175314 5 5253697433 0 125000 = true := by
  decide +kernel

private theorem partP463k18h18_15 : entry false policyP463k18h18 18 18 175314 172913 5 5053684875 0 125000 = true := by
  decide +kernel

private theorem partP463k18h18_16 : entry false policyP463k18h18 18 18 172913 171391 5 5053673367 0 125000 = true := by
  decide +kernel

private theorem partP463k18h18_18 : entry false policyP463k18h18 18 18 171391 161457 5 5053666029 0 62500 = true := by
  decide +kernel

private theorem partP463k18h18_19 : entry false policyP463k18h18 18 18 161457 153852 5 5053617323 0 62500 = true := by
  decide +kernel

private theorem partP463k18h18_20 : entry false policyP463k18h18 18 18 153852 147922 5 5053579013 0 62500 = true := by
  decide +kernel

private theorem partP463k18h18_21 : entry false policyP463k18h18 18 18 147922 143342 5 5053548479 0 62500 = true := by
  decide +kernel

private theorem partP463k18h18_22 : entry false policyP463k18h18 18 18 143342 140035 5 5053524475 0 62500 = true := by
  decide +kernel

private theorem partP463k18h18_23 : entry false policyP463k18h18 18 18 140035 137585 5 5055506907 0 62500 = true := by
  decide +kernel

private theorem partP463k18h18_24 : entry false policyP463k18h18 18 18 137585 136326 5 5055493755 0 62500 = true := by
  decide +kernel

private theorem partP463k18h18_26 : entry false policyP463k18h18 18 18 136326 128553 5 430897912792 0 31250 = true := by
  decide +kernel

private theorem partP463k18h18_27 : entry false policyP463k18h18 18 18 128553 117814 5 458885898056 0 31250 = true := by
  decide +kernel

private theorem partP463k18h18_28 : entry false policyP463k18h18 18 18 117814 101543 5 498149876110 0 31250 = true := by
  decide +kernel

private theorem partP463k18h18_29 : entry false policyP463k18h18 18 18 101543 79663 5 559029838662 0 31250 = true := by
  decide +kernel

private theorem partP463k18h18_30 : entry false policyP463k18h18 18 18 79663 51561 5 643783777768 0 31250 = true := by
  decide +kernel

private theorem partP463k18h18_31 : entry false policyP463k18h18 18 18 51561 18707 4 813429726710 0 31250 = true := by
  decide +kernel

private theorem partP463k18h18_32 : entry false policyP463k18h18 18 18 18707 0 2 552096 0 31250 = true := by
  decide +kernel

private theorem chainP463k18h18_27 : ChainAt false policyP463k18h18 18 18 128553 0 31250 :=
  ChainAt.cons partP463k18h18_27 (ChainAt.cons partP463k18h18_28 (ChainAt.cons partP463k18h18_29 (ChainAt.cons partP463k18h18_30 (ChainAt.cons partP463k18h18_31 (ChainAt.endAt partP463k18h18_32)))))

private theorem partP463k18h18_33 : entry false policyP463k18h18 18 18 136326 128181 5 317197775784 31250 62500 = true := by
  decide +kernel

private theorem partP463k18h18_34 : entry false policyP463k18h18 18 18 128181 116046 5 346135757064 31250 62500 = true := by
  decide +kernel

private theorem partP463k18h18_35 : entry false policyP463k18h18 18 18 116046 99373 5 389957726568 31250 62500 = true := by
  decide +kernel

private theorem partP463k18h18_36 : entry false policyP463k18h18 18 18 99373 77775 5 451637678392 31250 62500 = true := by
  decide +kernel

private theorem partP463k18h18_37 : entry false policyP463k18h18 18 18 77775 51241 5 534293600946 31250 62500 = true := by
  decide +kernel

private theorem partP463k18h18_38 : entry false policyP463k18h18 18 18 51241 19548 5 640649465620 31250 62500 = true := by
  decide +kernel

private theorem partP463k18h18_39 : entry false policyP463k18h18 18 18 19548 0 2 325714 31250 62500 = true := by
  decide +kernel

private theorem chainP463k18h18_34 : ChainAt false policyP463k18h18 18 18 128181 31250 62500 :=
  ChainAt.cons partP463k18h18_34 (ChainAt.cons partP463k18h18_35 (ChainAt.cons partP463k18h18_36 (ChainAt.cons partP463k18h18_37 (ChainAt.cons partP463k18h18_38 (ChainAt.endAt partP463k18h18_39)))))

private theorem chainP463k18h18_25 : ChainAt false policyP463k18h18 18 18 136326 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP463k18h18_26 (chainP463k18h18_27)) (ChainAt.cons partP463k18h18_33 (chainP463k18h18_34))

private theorem partP463k18h18_40 : entry false policyP463k18h18 18 18 171391 158238 5 5053637679 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_41 : entry false policyP463k18h18 18 18 158238 148046 5 5053565939 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_42 : entry false policyP463k18h18 18 18 148046 140335 5 5055507777 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_43 : entry false policyP463k18h18 18 18 140335 135150 5 5055462077 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_44 : entry false policyP463k18h18 18 18 135150 127919 5 5075430463 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_45 : entry false policyP463k18h18 18 18 127919 121288 5 234333614264 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_46 : entry false policyP463k18h18 18 18 121288 112477 5 257869594614 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_47 : entry false policyP463k18h18 18 18 112477 101376 5 289531566378 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_48 : entry false policyP463k18h18 18 18 101376 87162 5 330079526682 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_49 : entry false policyP463k18h18 18 18 87162 70158 5 383131467184 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_50 : entry false policyP463k18h18 18 18 70158 50114 5 928846 62500 125000 = true := by
  decide +kernel

private theorem partP463k18h18_51 : entry false policyP463k18h18 18 18 50114 21555 5 693428 62500 125000 = true := by
  decide +kernel

private theorem chainP463k18h18_52 : ChainAt false policyP463k18h18 18 18 21555 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 21555) < 62500)

private theorem chainP463k18h18_49 : ChainAt false policyP463k18h18 18 18 87162 62500 125000 :=
  ChainAt.cons partP463k18h18_49 (ChainAt.cons partP463k18h18_50 (ChainAt.cons partP463k18h18_51 (chainP463k18h18_52)))

private theorem chainP463k18h18_17 : ChainAt false policyP463k18h18 18 18 171391 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP463k18h18_18 (ChainAt.cons partP463k18h18_19 (ChainAt.cons partP463k18h18_20 (ChainAt.cons partP463k18h18_21 (ChainAt.cons partP463k18h18_22 (ChainAt.cons partP463k18h18_23 (ChainAt.cons partP463k18h18_24 (chainP463k18h18_25)))))))) (ChainAt.cons partP463k18h18_40 (ChainAt.cons partP463k18h18_41 (ChainAt.cons partP463k18h18_42 (ChainAt.cons partP463k18h18_43 (ChainAt.cons partP463k18h18_44 (ChainAt.cons partP463k18h18_45 (ChainAt.cons partP463k18h18_46 (ChainAt.cons partP463k18h18_47 (ChainAt.cons partP463k18h18_48 (chainP463k18h18_49))))))))))

private theorem chainP463k18h18_13 : ChainAt false policyP463k18h18 18 18 182321 0 125000 :=
  ChainAt.cons partP463k18h18_13 (ChainAt.cons partP463k18h18_14 (ChainAt.cons partP463k18h18_15 (ChainAt.cons partP463k18h18_16 (chainP463k18h18_17))))

private theorem partP463k18h18_53 : entry false policyP463k18h18 18 18 207779 194023 5 5453805435 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_54 : entry false policyP463k18h18 18 18 194023 181859 5 5453732483 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_55 : entry false policyP463k18h18 18 18 181859 172105 5 5453664821 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_56 : entry false policyP463k18h18 18 18 172105 164451 5 5255607913 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_57 : entry false policyP463k18h18 18 18 164451 158624 5 5255561685 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_58 : entry false policyP463k18h18 18 18 158624 154317 5 5255525359 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_59 : entry false policyP463k18h18 18 18 154317 151394 5 5255497823 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_60 : entry false policyP463k18h18 18 18 151394 145186 5 5255478781 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_61 : entry false policyP463k18h18 18 18 145186 139100 5 5255437319 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_62 : entry false policyP463k18h18 18 18 139100 133953 5 5255395201 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_63 : entry false policyP463k18h18 18 18 133953 130801 5 5275358341 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_64 : entry false policyP463k18h18 18 18 130801 127994 5 5275335133 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_65 : entry false policyP463k18h18 18 18 127994 125471 5 5275314033 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_66 : entry false policyP463k18h18 18 18 125471 123772 5 5275294701 125000 250000 = true := by
  decide +kernel

private theorem partP463k18h18_68 : entry false policyP463k18h18 18 18 123772 117324 5 27117303318 125000 187500 = true := by
  decide +kernel

private theorem partP463k18h18_69 : entry false policyP463k18h18 18 18 117324 109204 5 49595273968 125000 187500 = true := by
  decide +kernel

private theorem partP463k18h18_70 : entry false policyP463k18h18 18 18 109204 98976 5 78219233088 125000 187500 = true := by
  decide +kernel

private theorem partP463k18h18_71 : entry false policyP463k18h18 18 18 98976 86724 5 114799173612 125000 187500 = true := by
  decide +kernel

private theorem partP463k18h18_72 : entry false policyP463k18h18 18 18 86724 70995 5 925884 125000 187500 = true := by
  decide +kernel

private theorem partP463k18h18_73 : entry false policyP463k18h18 18 18 70995 46578 5 700444 125000 187500 = true := by
  decide +kernel

private theorem chainP463k18h18_74 : ChainAt false policyP463k18h18 18 18 46578 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 46578) < 125000)

private theorem chainP463k18h18_71 : ChainAt false policyP463k18h18 18 18 98976 125000 187500 :=
  ChainAt.cons partP463k18h18_71 (ChainAt.cons partP463k18h18_72 (ChainAt.cons partP463k18h18_73 (chainP463k18h18_74)))

private theorem partP463k18h18_75 : entry false policyP463k18h18 18 18 123772 114151 5 5275173297 187500 250000 = true := by
  decide +kernel

private theorem partP463k18h18_76 : entry false policyP463k18h18 18 18 114151 105031 5 1063404 187500 250000 = true := by
  decide +kernel

private theorem partP463k18h18_77 : entry false policyP463k18h18 18 18 105031 91790 5 946676 187500 250000 = true := by
  decide +kernel

private theorem partP463k18h18_78 : entry false policyP463k18h18 18 18 91790 68293 5 710554 187500 250000 = true := by
  decide +kernel

private theorem chainP463k18h18_79 : ChainAt false policyP463k18h18 18 18 68293 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 68293) < 187500)

private theorem chainP463k18h18_78 : ChainAt false policyP463k18h18 18 18 91790 187500 250000 :=
  ChainAt.cons partP463k18h18_78 (chainP463k18h18_79)

private theorem chainP463k18h18_67 : ChainAt false policyP463k18h18 18 18 123772 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP463k18h18_68 (ChainAt.cons partP463k18h18_69 (ChainAt.cons partP463k18h18_70 (chainP463k18h18_71)))) (ChainAt.cons partP463k18h18_75 (ChainAt.cons partP463k18h18_76 (ChainAt.cons partP463k18h18_77 (chainP463k18h18_78))))

private theorem chainP463k18h18_57 : ChainAt false policyP463k18h18 18 18 164451 125000 250000 :=
  ChainAt.cons partP463k18h18_57 (ChainAt.cons partP463k18h18_58 (ChainAt.cons partP463k18h18_59 (ChainAt.cons partP463k18h18_60 (ChainAt.cons partP463k18h18_61 (ChainAt.cons partP463k18h18_62 (ChainAt.cons partP463k18h18_63 (ChainAt.cons partP463k18h18_64 (ChainAt.cons partP463k18h18_65 (ChainAt.cons partP463k18h18_66 (chainP463k18h18_67))))))))))

private theorem chainP463k18h18_8 : ChainAt false policyP463k18h18 18 18 207779 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP463k18h18_9 (ChainAt.cons partP463k18h18_10 (ChainAt.cons partP463k18h18_11 (ChainAt.cons partP463k18h18_12 (chainP463k18h18_13))))) (ChainAt.cons partP463k18h18_53 (ChainAt.cons partP463k18h18_54 (ChainAt.cons partP463k18h18_55 (ChainAt.cons partP463k18h18_56 (chainP463k18h18_57)))))

private theorem partP463k18h18_80 : entry false policyP463k18h18 18 18 241730 218119 5 1960227 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_81 : entry false policyP463k18h18 18 18 218119 201730 5 5855829911 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_82 : entry false policyP463k18h18 18 18 201730 189972 5 5855726455 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_83 : entry false policyP463k18h18 18 18 189972 183905 5 5653646239 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_84 : entry false policyP463k18h18 18 18 183905 175871 5 5655602663 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_85 : entry false policyP463k18h18 18 18 175871 164559 5 5655542129 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_86 : entry false policyP463k18h18 18 18 164559 150826 5 5455450107 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_87 : entry false policyP463k18h18 18 18 150826 137178 5 5455324837 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_88 : entry false policyP463k18h18 18 18 137178 122922 5 5475177445 250000 500000 = true := by
  decide +kernel

private theorem partP463k18h18_89 : entry false policyP463k18h18 18 18 122922 106813 5 5474976043 250000 500000 = true := by
  decide +kernel

private theorem chainP463k18h18_90 : ChainAt false policyP463k18h18 18 18 106813 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 106813) < 250000)

private theorem chainP463k18h18_89 : ChainAt false policyP463k18h18 18 18 122922 250000 500000 :=
  ChainAt.cons partP463k18h18_89 (chainP463k18h18_90)

private theorem chainP463k18h18_3 : ChainAt false policyP463k18h18 18 18 241730 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP463k18h18_4 (ChainAt.cons partP463k18h18_5 (ChainAt.cons partP463k18h18_6 (ChainAt.cons partP463k18h18_7 (chainP463k18h18_8))))) (ChainAt.cons partP463k18h18_80 (ChainAt.cons partP463k18h18_81 (ChainAt.cons partP463k18h18_82 (ChainAt.cons partP463k18h18_83 (ChainAt.cons partP463k18h18_84 (ChainAt.cons partP463k18h18_85 (ChainAt.cons partP463k18h18_86 (ChainAt.cons partP463k18h18_87 (ChainAt.cons partP463k18h18_88 (chainP463k18h18_89))))))))))

private theorem partP463k18h18_91 : entry false policyP463k18h18 18 18 254000 224043 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP463k18h18_92 : entry false policyP463k18h18 18 18 224043 192205 5 1769651 500000 1000000 = true := by
  decide +kernel

private theorem partP463k18h18_93 : entry false policyP463k18h18 18 18 192205 150295 5 1279375 500000 1000000 = true := by
  decide +kernel

private theorem chainP463k18h18_94 : ChainAt false policyP463k18h18 18 18 150295 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 150295) < 500000)

private theorem chainP463k18h18_0 : ChainAt false policyP463k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP463k18h18_1 (ChainAt.cons partP463k18h18_2 (chainP463k18h18_3))) (ChainAt.cons partP463k18h18_91 (ChainAt.cons partP463k18h18_92 (ChainAt.cons partP463k18h18_93 (chainP463k18h18_94))))

private theorem coverP463k18h18 : Covers false policyP463k18h18 18 18 :=
  chainP463k18h18_0

theorem rangeP463k18h18 : Section false 463 474 18 18 :=
  section_of (N:=463) (M:=474) (k:=18) (H:=18) (p:=12996) (u:=101474) (P:=34540) coverP463k18h18 tollP463k18h18 gainP463k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
