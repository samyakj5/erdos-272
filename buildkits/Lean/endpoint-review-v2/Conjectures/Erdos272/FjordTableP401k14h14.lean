module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordForceChain

/-! Refined column bounds for boards 401 to 401, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordForceCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyP401k14h14 : Mid.Policy := ⟨401, 401, 39, 14, 12551, 99135, false⟩

private theorem gainP401k14h14 : WorstPoint.Gram.checkGain false 14 26270 401 1 = true := by
  decide +kernel

private theorem tollP401k14h14 : WorstPoint.crestToll policyP401k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP401k14h14_1 : entry false policyP401k14h14 14 14 254000 250847 3 1999 0 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_3 : entry false policyP401k14h14 14 14 250847 236107 3 1999 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_4 : entry false policyP401k14h14 14 14 236107 227709 3 5451954085 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_5 : entry false policyP401k14h14 14 14 227709 220122 3 5449919205 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_6 : entry false policyP401k14h14 14 14 220122 212759 3 5451887139 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_7 : entry false policyP401k14h14 14 14 212759 207742 3 5451855485 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_8 : entry false policyP401k14h14 14 14 207742 206088 3 5451833601 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_10 : entry false policyP401k14h14 14 14 206088 194138 3 5051825929 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_11 : entry false policyP401k14h14 14 14 194138 186015 3 4851772295 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_12 : entry false policyP401k14h14 14 14 186015 180255 3 4851735031 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_13 : entry false policyP401k14h14 14 14 180255 175899 3 4851708109 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_14 : entry false policyP401k14h14 14 14 175899 171864 3 4651687265 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_15 : entry false policyP401k14h14 14 14 171864 168032 3 4651667911 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_16 : entry false policyP401k14h14 14 14 168032 165735 3 4651649321 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_17 : entry false policyP401k14h14 14 14 165735 163147 3 4651638075 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_18 : entry false policyP401k14h14 14 14 163147 161468 3 4651625311 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_20 : entry false policyP401k14h14 14 14 161468 150546 3 4451616775 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_21 : entry false policyP401k14h14 14 14 150546 141181 3 4251561263 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_22 : entry false policyP401k14h14 14 14 141181 134237 4 4251512215 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_23 : entry false policyP401k14h14 14 14 134237 128419 4 4251474787 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_24 : entry false policyP401k14h14 14 14 128419 123211 4 4251442675 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_25 : entry false policyP401k14h14 14 14 123211 116988 4 4251413309 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_26 : entry false policyP401k14h14 14 14 116988 109306 4 4251377393 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_27 : entry false policyP401k14h14 14 14 109306 101568 4 4271331731 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_28 : entry false policyP401k14h14 14 14 101568 94797 4 4273284063 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_29 : entry false policyP401k14h14 14 14 94797 89210 4 4273240839 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_30 : entry false policyP401k14h14 14 14 89210 85019 4 4273203995 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_31 : entry false policyP401k14h14 14 14 85019 82521 4 4273175595 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_32 : entry false policyP401k14h14 14 14 82521 80591 4 4273158333 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_33 : entry false policyP401k14h14 14 14 80591 79223 4 4273144817 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_35 : entry false policyP401k14h14 14 14 79223 73481 4 4273135137 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_36 : entry false policyP401k14h14 14 14 73481 69884 4 4275093571 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_37 : entry false policyP401k14h14 14 14 69884 67231 4 4093066517 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_38 : entry false policyP401k14h14 14 14 67231 64998 4 4093046251 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_39 : entry false policyP401k14h14 14 14 64998 63799 4 4093028883 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_41 : entry false policyP401k14h14 14 14 63799 59070 4 3893019233 0 15625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_42 : entry false policyP401k14h14 14 14 59070 56262 4 3892981067 0 15625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_43 : entry false policyP401k14h14 14 14 56262 53262 4 7004814871761652 0 15625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_44 : entry false policyP401k14h14 14 14 53262 48647 4 6588826945748500 0 15625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_45 : entry false policyP401k14h14 14 14 48647 41436 4 5944845691726990 0 15625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_46 : entry false policyP401k14h14 14 14 41436 30177 4 4928875409689714 0 15625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_47 : entry false policyP401k14h14 14 14 30177 12332 4 3302922881619440 0 15625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_48 : entry false policyP401k14h14 14 14 12332 0 2 449200 0 15625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_41 : ChainAt false policyP401k14h14 14 14 63799 0 15625 :=
  ChainAt.cons partP401k14h14_41 (ChainAt.cons partP401k14h14_42 (ChainAt.cons partP401k14h14_43 (ChainAt.cons partP401k14h14_44 (ChainAt.cons partP401k14h14_45 (ChainAt.cons partP401k14h14_46 (ChainAt.cons partP401k14h14_47 (ChainAt.endAt partP401k14h14_48)))))))

private theorem partP401k14h14_49 : entry false policyP401k14h14 14 14 63799 61772 4 4094987321 15625 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_50 : entry false policyP401k14h14 14 14 61772 60477 4 4094970039 15625 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_52 : entry false policyP401k14h14 14 14 60477 58346 4 4094958827 15625 23437 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_53 : entry false policyP401k14h14 14 14 58346 56898 4 6888745771674862 15625 23437 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_54 : entry false policyP401k14h14 14 14 56898 54636 4 6682751489667818 15625 23437 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_55 : entry false policyP401k14h14 14 14 54636 50967 4 6362760465656466 15625 23437 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_56 : entry false policyP401k14h14 14 14 50967 45155 4 5838775117637062 15625 23437 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_57 : entry false policyP401k14h14 14 14 45155 35994 4 4998798585603436 15625 23437 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_58 : entry false policyP401k14h14 14 14 35994 21015 4 3648836235541058 15625 23437 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_59 : entry false policyP401k14h14 14 14 21015 0 3 1360958783454342 15625 23437 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_60 : entry false policyP401k14h14 14 14 60477 58254 4 4094940465 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_61 : entry false policyP401k14h14 14 14 58254 56808 4 4094920125 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_62 : entry false policyP401k14h14 14 14 56808 55303 4 6402721477617612 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_63 : entry false policyP401k14h14 14 14 55303 52991 4 6188727411609488 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_64 : entry false policyP401k14h14 14 14 52991 49281 4 5854736559596556 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_65 : entry false policyP401k14h14 14 14 49281 43314 4 5316751343574558 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_66 : entry false policyP401k14h14 14 14 43314 33650 4 4442775391535372 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_67 : entry false policyP401k14h14 14 14 33650 17572 4 2990815051458158 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_68 : entry false policyP401k14h14 14 14 17572 0 3 160000320361636 23437 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_51 : ChainAt false policyP401k14h14 14 14 60477 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons partP401k14h14_52 (ChainAt.cons partP401k14h14_53 (ChainAt.cons partP401k14h14_54 (ChainAt.cons partP401k14h14_55 (ChainAt.cons partP401k14h14_56 (ChainAt.cons partP401k14h14_57 (ChainAt.cons partP401k14h14_58 (ChainAt.endAt partP401k14h14_59)))))))) (ChainAt.cons partP401k14h14_60 (ChainAt.cons partP401k14h14_61 (ChainAt.cons partP401k14h14_62 (ChainAt.cons partP401k14h14_63 (ChainAt.cons partP401k14h14_64 (ChainAt.cons partP401k14h14_65 (ChainAt.cons partP401k14h14_66 (ChainAt.cons partP401k14h14_67 (ChainAt.endAt partP401k14h14_68)))))))))

private theorem chainP401k14h14_49 : ChainAt false policyP401k14h14 14 14 63799 15625 31250 :=
  ChainAt.cons partP401k14h14_49 (ChainAt.cons partP401k14h14_50 (chainP401k14h14_51))

private theorem chainP401k14h14_40 : ChainAt false policyP401k14h14 14 14 63799 0 31250 :=
  ChainAt.split (mid:=15625) (chainP401k14h14_41) (chainP401k14h14_49)

private theorem partP401k14h14_69 : entry false policyP401k14h14 14 14 79223 74467 4 4475082657 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_70 : entry false policyP401k14h14 14 14 74467 71143 4 4475044281 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_71 : entry false policyP401k14h14 14 14 71143 68907 4 4293016355 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_72 : entry false policyP401k14h14 14 14 68907 66792 4 4292997223 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_73 : entry false policyP401k14h14 14 14 66792 65505 4 4292978755 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_75 : entry false policyP401k14h14 14 14 65505 62946 4 4294967333 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_76 : entry false policyP401k14h14 14 14 62946 61142 4 4294944173 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_77 : entry false policyP401k14h14 14 14 61142 59926 4 4094927271 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_78 : entry false policyP401k14h14 14 14 59926 58688 4 4094915825 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_79 : entry false policyP401k14h14 14 14 58688 57723 4 4094904011 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_81 : entry false policyP401k14h14 14 14 57723 55954 4 4094894685 31250 39062 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_82 : entry false policyP401k14h14 14 14 55954 53687 4 6014694569561766 31250 39062 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_83 : entry false policyP401k14h14 14 14 53687 50114 4 5686703479548172 31250 39062 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_84 : entry false policyP401k14h14 14 14 50114 44262 4 5164717609525418 31250 39062 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_85 : entry false policyP401k14h14 14 14 44262 34760 4 4300741005483984 31250 39062 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_86 : entry false policyP401k14h14 14 14 34760 18969 4 2864779667401138 31250 39062 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_87 : entry false policyP401k14h14 14 14 18969 0 3 4000008307110 31250 39062 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_88 : entry false policyP401k14h14 14 14 57723 56292 4 4094872825 39062 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_89 : entry false policyP401k14h14 14 14 56292 54985 4 5798663097511318 39062 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_90 : entry false policyP401k14h14 14 14 54985 52822 4 5608668195502922 39062 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_91 : entry false policyP401k14h14 14 14 52822 49384 4 5292676667488502 39062 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_92 : entry false policyP401k14h14 14 14 49384 43805 4 4784690209464072 39062 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_93 : entry false policyP401k14h14 14 14 43805 34627 4 3952712413419668 39062 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_94 : entry false policyP401k14h14 14 14 34627 19351 4 2548749553327762 39062 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_95 : entry false policyP401k14h14 14 14 19351 0 3 871333011232 39062 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_80 : ChainAt false policyP401k14h14 14 14 57723 31250 46875 :=
  ChainAt.split (mid:=39062) (ChainAt.cons partP401k14h14_81 (ChainAt.cons partP401k14h14_82 (ChainAt.cons partP401k14h14_83 (ChainAt.cons partP401k14h14_84 (ChainAt.cons partP401k14h14_85 (ChainAt.cons partP401k14h14_86 (ChainAt.endAt partP401k14h14_87))))))) (ChainAt.cons partP401k14h14_88 (ChainAt.cons partP401k14h14_89 (ChainAt.cons partP401k14h14_90 (ChainAt.cons partP401k14h14_91 (ChainAt.cons partP401k14h14_92 (ChainAt.cons partP401k14h14_93 (ChainAt.cons partP401k14h14_94 (ChainAt.endAt partP401k14h14_95))))))))

private theorem chainP401k14h14_75 : ChainAt false policyP401k14h14 14 14 65505 31250 46875 :=
  ChainAt.cons partP401k14h14_75 (ChainAt.cons partP401k14h14_76 (ChainAt.cons partP401k14h14_77 (ChainAt.cons partP401k14h14_78 (ChainAt.cons partP401k14h14_79 (chainP401k14h14_80)))))

private theorem partP401k14h14_96 : entry false policyP401k14h14 14 14 65505 62666 4 4292928797 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_97 : entry false policyP401k14h14 14 14 62666 60620 4 4294900821 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_98 : entry false policyP401k14h14 14 14 60620 59243 4 4294880033 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_100 : entry false policyP401k14h14 14 14 59243 56705 4 4094865523 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_101 : entry false policyP401k14h14 14 14 56705 55007 4 4094838419 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_102 : entry false policyP401k14h14 14 14 55007 53187 4 5348638049448320 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_103 : entry false policyP401k14h14 14 14 53187 50211 4 5078645131435066 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_104 : entry false policyP401k14h14 14 14 50211 45347 4 4638656779412076 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_105 : entry false policyP401k14h14 14 14 45347 37451 4 3908675975370268 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_106 : entry false policyP401k14h14 14 14 37451 24303 4 2698707579286336 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_107 : entry false policyP401k14h14 14 14 24303 0 4 612761507010102 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_108 : entry false policyP401k14h14 14 14 59243 56979 4 4294841411 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_109 : entry false policyP401k14h14 14 14 56979 55121 4 4094815701 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_110 : entry false policyP401k14h14 14 14 55121 53630 4 5102607663392510 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_111 : entry false policyP401k14h14 14 14 53630 51295 4 4880613431380608 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_112 : entry false policyP401k14h14 14 14 51295 47504 4 4532622503360984 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_113 : entry false policyP401k14h14 14 14 47504 41373 4 3960637327326128 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_114 : entry false policyP401k14h14 14 14 41373 31334 4 3024661567259162 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_115 : entry false policyP401k14h14 14 14 31334 13807 4 1442002884391154 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_116 : ChainAt false policyP401k14h14 14 14 13807 54687 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13807) < 54687)

private theorem chainP401k14h14_99 : ChainAt false policyP401k14h14 14 14 59243 46875 62500 :=
  ChainAt.split (mid:=54687) (ChainAt.cons partP401k14h14_100 (ChainAt.cons partP401k14h14_101 (ChainAt.cons partP401k14h14_102 (ChainAt.cons partP401k14h14_103 (ChainAt.cons partP401k14h14_104 (ChainAt.cons partP401k14h14_105 (ChainAt.cons partP401k14h14_106 (ChainAt.endAt partP401k14h14_107)))))))) (ChainAt.cons partP401k14h14_108 (ChainAt.cons partP401k14h14_109 (ChainAt.cons partP401k14h14_110 (ChainAt.cons partP401k14h14_111 (ChainAt.cons partP401k14h14_112 (ChainAt.cons partP401k14h14_113 (ChainAt.cons partP401k14h14_114 (ChainAt.cons partP401k14h14_115 (chainP401k14h14_116)))))))))

private theorem chainP401k14h14_96 : ChainAt false policyP401k14h14 14 14 65505 46875 62500 :=
  ChainAt.cons partP401k14h14_96 (ChainAt.cons partP401k14h14_97 (ChainAt.cons partP401k14h14_98 (chainP401k14h14_99)))

private theorem chainP401k14h14_74 : ChainAt false policyP401k14h14 14 14 65505 31250 62500 :=
  ChainAt.split (mid:=46875) (chainP401k14h14_75) (chainP401k14h14_96)

private theorem chainP401k14h14_34 : ChainAt false policyP401k14h14 14 14 79223 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP401k14h14_35 (ChainAt.cons partP401k14h14_36 (ChainAt.cons partP401k14h14_37 (ChainAt.cons partP401k14h14_38 (ChainAt.cons partP401k14h14_39 (chainP401k14h14_40)))))) (ChainAt.cons partP401k14h14_69 (ChainAt.cons partP401k14h14_70 (ChainAt.cons partP401k14h14_71 (ChainAt.cons partP401k14h14_72 (ChainAt.cons partP401k14h14_73 (chainP401k14h14_74))))))

private theorem chainP401k14h14_27 : ChainAt false policyP401k14h14 14 14 109306 0 62500 :=
  ChainAt.cons partP401k14h14_27 (ChainAt.cons partP401k14h14_28 (ChainAt.cons partP401k14h14_29 (ChainAt.cons partP401k14h14_30 (ChainAt.cons partP401k14h14_31 (ChainAt.cons partP401k14h14_32 (ChainAt.cons partP401k14h14_33 (chainP401k14h14_34)))))))

private theorem partP401k14h14_117 : entry false policyP401k14h14 14 14 161468 147707 3 4651583483 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_118 : entry false policyP401k14h14 14 14 147707 136756 3 4451505195 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_119 : entry false policyP401k14h14 14 14 136756 125061 4 4451439719 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_120 : entry false policyP401k14h14 14 14 125061 113725 4 4651366155 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_121 : entry false policyP401k14h14 14 14 113725 104836 4 4671290191 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_122 : entry false policyP401k14h14 14 14 104836 96730 4 4673226919 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_123 : entry false policyP401k14h14 14 14 96730 90353 4 4673165841 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_124 : entry false policyP401k14h14 14 14 90353 85564 4 4673115119 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_125 : entry false policyP401k14h14 14 14 85564 81956 4 4673075231 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_126 : entry false policyP401k14h14 14 14 81956 79557 4 4673044025 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_127 : entry false policyP401k14h14 14 14 79557 77669 4 4673022671 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_128 : entry false policyP401k14h14 14 14 77669 76261 4 4673005495 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_130 : entry false policyP401k14h14 14 14 76261 71508 4 4472992263 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_131 : entry false policyP401k14h14 14 14 71508 67951 4 4492946745 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_132 : entry false policyP401k14h14 14 14 67951 65230 4 4492910923 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_133 : entry false policyP401k14h14 14 14 65230 63467 4 4494882363 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_134 : entry false policyP401k14h14 14 14 63467 62500 4 4494863261 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_136 : entry false policyP401k14h14 14 14 62500 59472 4 4294852367 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_137 : entry false policyP401k14h14 14 14 59472 57558 4 4294817799 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_138 : entry false policyP401k14h14 14 14 57558 56295 4 4294795017 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_140 : entry false policyP401k14h14 14 14 56295 54358 4 4294779545 62500 70312 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_141 : entry false policyP401k14h14 14 14 54358 52313 4 4726580761326804 62500 70312 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_142 : entry false policyP401k14h14 14 14 52313 49021 4 4420588649308058 62500 70312 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_143 : entry false policyP401k14h14 14 14 49021 43665 4 3922601417275182 62500 70312 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_144 : entry false policyP401k14h14 14 14 43665 34780 4 3104622391212174 62500 70312 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_145 : entry false policyP401k14h14 14 14 34780 19274 4 1710657721054534 62500 70312 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_146 : ChainAt false policyP401k14h14 14 14 19274 62500 70312 :=
  ChainAt.close (by decide +kernel : min 70312 (Maple.exteriorCost 19274) < 62500)

private theorem partP401k14h14_147 : entry false policyP401k14h14 14 14 56295 54554 4 4294748251 70312 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_148 : entry false policyP401k14h14 14 14 54554 53433 4 4496550273265982 70312 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_149 : entry false policyP401k14h14 14 14 53433 51678 4 4326554565254618 70312 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_150 : entry false policyP401k14h14 14 14 51678 48854 4 4062561313235910 70312 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_151 : entry false policyP401k14h14 14 14 48854 44205 4 3630572215203028 70312 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_152 : entry false policyP401k14h14 14 14 44205 36424 4 2916590317138684 70312 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_153 : entry false policyP401k14h14 14 14 36424 21563 4 1708621044965118 70312 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_154 : ChainAt false policyP401k14h14 14 14 21563 70312 78125 :=
  ChainAt.close (by decide +kernel : min 78125 (Maple.exteriorCost 21563) < 70312)

private theorem chainP401k14h14_139 : ChainAt false policyP401k14h14 14 14 56295 62500 78125 :=
  ChainAt.split (mid:=70312) (ChainAt.cons partP401k14h14_140 (ChainAt.cons partP401k14h14_141 (ChainAt.cons partP401k14h14_142 (ChainAt.cons partP401k14h14_143 (ChainAt.cons partP401k14h14_144 (ChainAt.cons partP401k14h14_145 (chainP401k14h14_146))))))) (ChainAt.cons partP401k14h14_147 (ChainAt.cons partP401k14h14_148 (ChainAt.cons partP401k14h14_149 (ChainAt.cons partP401k14h14_150 (ChainAt.cons partP401k14h14_151 (ChainAt.cons partP401k14h14_152 (ChainAt.cons partP401k14h14_153 (chainP401k14h14_154))))))))

private theorem chainP401k14h14_138 : ChainAt false policyP401k14h14 14 14 57558 62500 78125 :=
  ChainAt.cons partP401k14h14_138 (chainP401k14h14_139)

private theorem partP401k14h14_155 : entry false policyP401k14h14 14 14 62500 59711 4 4494797739 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_156 : entry false policyP401k14h14 14 14 59711 57769 4 4294761189 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_157 : entry false policyP401k14h14 14 14 57769 55981 4 4294734509 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_158 : entry false policyP401k14h14 14 14 55981 54749 4 4294708787 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_160 : entry false policyP401k14h14 14 14 54749 53199 4 4294690329 78125 85937 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_161 : entry false policyP401k14h14 14 14 53199 51600 4 4030525807183624 78125 85937 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_162 : entry false policyP401k14h14 14 14 51600 49000 4 3786531923163744 78125 85937 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_163 : entry false policyP401k14h14 14 14 49000 44746 4 3388541911128042 78125 85937 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_164 : entry false policyP401k14h14 14 14 44746 37480 4 2730558373056526 78125 85937 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_165 : ChainAt false policyP401k14h14 14 14 37480 78125 85937 :=
  ChainAt.close (by decide +kernel : min 85937 (Maple.exteriorCost 37480) < 78125)

private theorem partP401k14h14_166 : entry false policyP401k14h14 14 14 54749 52099 4 4294648105 85937 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_167 : entry false policyP401k14h14 14 14 52099 49474 4 3602500445092798 85937 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_168 : entry false policyP401k14h14 14 14 49474 45060 4 3198510469049698 85937 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_169 : entry false policyP401k14h14 14 14 45060 37134 4 2512527446952816 85937 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_170 : ChainAt false policyP401k14h14 14 14 37134 85937 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 37134) < 85937)

private theorem chainP401k14h14_159 : ChainAt false policyP401k14h14 14 14 54749 78125 93750 :=
  ChainAt.split (mid:=85937) (ChainAt.cons partP401k14h14_160 (ChainAt.cons partP401k14h14_161 (ChainAt.cons partP401k14h14_162 (ChainAt.cons partP401k14h14_163 (ChainAt.cons partP401k14h14_164 (chainP401k14h14_165)))))) (ChainAt.cons partP401k14h14_166 (ChainAt.cons partP401k14h14_167 (ChainAt.cons partP401k14h14_168 (ChainAt.cons partP401k14h14_169 (chainP401k14h14_170)))))

private theorem chainP401k14h14_157 : ChainAt false policyP401k14h14 14 14 57769 78125 93750 :=
  ChainAt.cons partP401k14h14_157 (ChainAt.cons partP401k14h14_158 (chainP401k14h14_159))

private theorem chainP401k14h14_135 : ChainAt false policyP401k14h14 14 14 62500 62500 93750 :=
  ChainAt.split (mid:=78125) (ChainAt.cons partP401k14h14_136 (ChainAt.cons partP401k14h14_137 (chainP401k14h14_138))) (ChainAt.cons partP401k14h14_155 (ChainAt.cons partP401k14h14_156 (chainP401k14h14_157)))

private theorem partP401k14h14_171 : entry false policyP401k14h14 14 14 76261 71111 4 4674908043 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_172 : entry false policyP401k14h14 14 14 71111 67653 4 4694847529 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_173 : entry false policyP401k14h14 14 14 67653 64849 4 4694803499 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_174 : entry false policyP401k14h14 14 14 64849 62972 4 4694765299 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_175 : entry false policyP401k14h14 14 14 62972 61770 4 4694738221 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_176 : entry false policyP401k14h14 14 14 61770 60831 4 4494719945 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_178 : entry false policyP401k14h14 14 14 60831 57818 4 4494705377 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_179 : entry false policyP401k14h14 14 14 57818 55640 4 4494655519 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_180 : entry false policyP401k14h14 14 14 55640 54008 4 4494615799 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_181 : entry false policyP401k14h14 14 14 54008 52714 4 4494583369 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_182 : entry false policyP401k14h14 14 14 52714 51666 4 4294555377 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_183 : entry false policyP401k14h14 14 14 51666 50479 4 4294531179 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_184 : entry false policyP401k14h14 14 14 50479 48612 4 3044477032971154 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_185 : entry false policyP401k14h14 14 14 48612 43475 4 2794484224924826 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_186 : ChainAt false policyP401k14h14 14 14 43475 93750 109375 :=
  ChainAt.close (by decide +kernel : min 109375 (Maple.exteriorCost 43475) < 93750)

private theorem chainP401k14h14_179 : ChainAt false policyP401k14h14 14 14 57818 93750 109375 :=
  ChainAt.cons partP401k14h14_179 (ChainAt.cons partP401k14h14_180 (ChainAt.cons partP401k14h14_181 (ChainAt.cons partP401k14h14_182 (ChainAt.cons partP401k14h14_183 (ChainAt.cons partP401k14h14_184 (ChainAt.cons partP401k14h14_185 (chainP401k14h14_186)))))))

private theorem partP401k14h14_187 : entry false policyP401k14h14 14 14 60831 56830 4 4494610539 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_188 : entry false policyP401k14h14 14 14 56830 52856 4 4494514833 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_189 : entry false policyP401k14h14 14 14 52856 45659 5 4494364435 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_190 : ChainAt false policyP401k14h14 14 14 45659 109375 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 45659) < 109375)

private theorem chainP401k14h14_188 : ChainAt false policyP401k14h14 14 14 56830 109375 125000 :=
  ChainAt.cons partP401k14h14_188 (ChainAt.cons partP401k14h14_189 (chainP401k14h14_190))

private theorem chainP401k14h14_177 : ChainAt false policyP401k14h14 14 14 60831 93750 125000 :=
  ChainAt.split (mid:=109375) (ChainAt.cons partP401k14h14_178 (chainP401k14h14_179)) (ChainAt.cons partP401k14h14_187 (chainP401k14h14_188))

private theorem chainP401k14h14_129 : ChainAt false policyP401k14h14 14 14 76261 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP401k14h14_130 (ChainAt.cons partP401k14h14_131 (ChainAt.cons partP401k14h14_132 (ChainAt.cons partP401k14h14_133 (ChainAt.cons partP401k14h14_134 (chainP401k14h14_135)))))) (ChainAt.cons partP401k14h14_171 (ChainAt.cons partP401k14h14_172 (ChainAt.cons partP401k14h14_173 (ChainAt.cons partP401k14h14_174 (ChainAt.cons partP401k14h14_175 (ChainAt.cons partP401k14h14_176 (chainP401k14h14_177)))))))

private theorem chainP401k14h14_124 : ChainAt false policyP401k14h14 14 14 90353 62500 125000 :=
  ChainAt.cons partP401k14h14_124 (ChainAt.cons partP401k14h14_125 (ChainAt.cons partP401k14h14_126 (ChainAt.cons partP401k14h14_127 (ChainAt.cons partP401k14h14_128 (chainP401k14h14_129)))))

private theorem chainP401k14h14_19 : ChainAt false policyP401k14h14 14 14 161468 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP401k14h14_20 (ChainAt.cons partP401k14h14_21 (ChainAt.cons partP401k14h14_22 (ChainAt.cons partP401k14h14_23 (ChainAt.cons partP401k14h14_24 (ChainAt.cons partP401k14h14_25 (ChainAt.cons partP401k14h14_26 (chainP401k14h14_27)))))))) (ChainAt.cons partP401k14h14_117 (ChainAt.cons partP401k14h14_118 (ChainAt.cons partP401k14h14_119 (ChainAt.cons partP401k14h14_120 (ChainAt.cons partP401k14h14_121 (ChainAt.cons partP401k14h14_122 (ChainAt.cons partP401k14h14_123 (chainP401k14h14_124))))))))

private theorem chainP401k14h14_13 : ChainAt false policyP401k14h14 14 14 180255 0 125000 :=
  ChainAt.cons partP401k14h14_13 (ChainAt.cons partP401k14h14_14 (ChainAt.cons partP401k14h14_15 (ChainAt.cons partP401k14h14_16 (ChainAt.cons partP401k14h14_17 (ChainAt.cons partP401k14h14_18 (chainP401k14h14_19))))))

private theorem partP401k14h14_191 : entry false policyP401k14h14 14 14 206088 191282 3 5251796451 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_192 : entry false policyP401k14h14 14 14 191282 181406 3 5051717107 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_193 : entry false policyP401k14h14 14 14 181406 171722 3 4851661635 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_194 : entry false policyP401k14h14 14 14 171722 163660 3 4651605033 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_195 : entry false policyP401k14h14 14 14 163660 158244 3 4651556209 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_196 : entry false policyP401k14h14 14 14 158244 152773 3 4651522349 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_197 : entry false policyP401k14h14 14 14 152773 146850 3 4651487197 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_198 : entry false policyP401k14h14 14 14 146850 139030 4 4651447971 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_199 : entry false policyP401k14h14 14 14 139030 131056 4 4651394103 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_200 : entry false policyP401k14h14 14 14 131056 124274 4 4651336405 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_201 : entry false policyP401k14h14 14 14 124274 118464 4 4851284979 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_202 : entry false policyP401k14h14 14 14 118464 113725 4 4853238589 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_203 : entry false policyP401k14h14 14 14 113725 109752 4 5053199255 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_204 : entry false policyP401k14h14 14 14 109752 106349 4 5053164781 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_205 : entry false policyP401k14h14 14 14 106349 103355 4 5073134193 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_206 : entry false policyP401k14h14 14 14 103355 99637 4 5075106351 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_207 : entry false policyP401k14h14 14 14 99637 96182 4 5075070441 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_208 : entry false policyP401k14h14 14 14 96182 92406 4 5075035583 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_209 : entry false policyP401k14h14 14 14 92406 88250 4 5074995601 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_210 : entry false policyP401k14h14 14 14 88250 83675 4 4874948715 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_211 : entry false policyP401k14h14 14 14 83675 79137 4 4874893359 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_212 : entry false policyP401k14h14 14 14 79137 74477 4 4874833193 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_213 : entry false policyP401k14h14 14 14 74477 69800 4 4874763991 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_214 : entry false policyP401k14h14 14 14 69800 64588 4 4694683135 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_215 : entry false policyP401k14h14 14 14 64588 58608 4 4694569387 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_216 : entry false policyP401k14h14 14 14 58608 46312 5 4696274797 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_217 : ChainAt false policyP401k14h14 14 14 46312 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 46312) < 125000)

private theorem chainP401k14h14_208 : ChainAt false policyP401k14h14 14 14 96182 125000 250000 :=
  ChainAt.cons partP401k14h14_208 (ChainAt.cons partP401k14h14_209 (ChainAt.cons partP401k14h14_210 (ChainAt.cons partP401k14h14_211 (ChainAt.cons partP401k14h14_212 (ChainAt.cons partP401k14h14_213 (ChainAt.cons partP401k14h14_214 (ChainAt.cons partP401k14h14_215 (ChainAt.cons partP401k14h14_216 (chainP401k14h14_217)))))))))

private theorem chainP401k14h14_194 : ChainAt false policyP401k14h14 14 14 171722 125000 250000 :=
  ChainAt.cons partP401k14h14_194 (ChainAt.cons partP401k14h14_195 (ChainAt.cons partP401k14h14_196 (ChainAt.cons partP401k14h14_197 (ChainAt.cons partP401k14h14_198 (ChainAt.cons partP401k14h14_199 (ChainAt.cons partP401k14h14_200 (ChainAt.cons partP401k14h14_201 (ChainAt.cons partP401k14h14_202 (ChainAt.cons partP401k14h14_203 (ChainAt.cons partP401k14h14_204 (ChainAt.cons partP401k14h14_205 (ChainAt.cons partP401k14h14_206 (ChainAt.cons partP401k14h14_207 (chainP401k14h14_208))))))))))))))

private theorem chainP401k14h14_9 : ChainAt false policyP401k14h14 14 14 206088 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP401k14h14_10 (ChainAt.cons partP401k14h14_11 (ChainAt.cons partP401k14h14_12 (chainP401k14h14_13)))) (ChainAt.cons partP401k14h14_191 (ChainAt.cons partP401k14h14_192 (ChainAt.cons partP401k14h14_193 (chainP401k14h14_194))))

private theorem partP401k14h14_218 : entry false policyP401k14h14 14 14 250847 222273 3 1999 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_219 : entry false policyP401k14h14 14 14 222273 208243 3 5451854463 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_220 : entry false policyP401k14h14 14 14 208243 200430 3 5451768183 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_221 : entry false policyP401k14h14 14 14 200430 193021 4 5451717465 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_222 : entry false policyP401k14h14 14 14 193021 188953 4 5451667317 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_223 : entry false policyP401k14h14 14 14 188953 185932 4 5251638635 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_224 : entry false policyP401k14h14 14 14 185932 184263 4 5251617009 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_225 : entry false policyP401k14h14 14 14 184263 178223 3 5251604879 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_226 : entry false policyP401k14h14 14 14 178223 168942 3 5051559609 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_227 : entry false policyP401k14h14 14 14 168942 155621 3 4851486107 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_228 : entry false policyP401k14h14 14 14 155621 140336 4 4851370047 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_229 : entry false policyP401k14h14 14 14 140336 122900 4 5053213883 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_230 : entry false policyP401k14h14 14 14 122900 100738 4 5254975445 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_231 : ChainAt false policyP401k14h14 14 14 100738 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 100738) < 250000)

private theorem chainP401k14h14_228 : ChainAt false policyP401k14h14 14 14 155621 250000 500000 :=
  ChainAt.cons partP401k14h14_228 (ChainAt.cons partP401k14h14_229 (ChainAt.cons partP401k14h14_230 (chainP401k14h14_231)))

private theorem chainP401k14h14_2 : ChainAt false policyP401k14h14 14 14 250847 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP401k14h14_3 (ChainAt.cons partP401k14h14_4 (ChainAt.cons partP401k14h14_5 (ChainAt.cons partP401k14h14_6 (ChainAt.cons partP401k14h14_7 (ChainAt.cons partP401k14h14_8 (chainP401k14h14_9))))))) (ChainAt.cons partP401k14h14_218 (ChainAt.cons partP401k14h14_219 (ChainAt.cons partP401k14h14_220 (ChainAt.cons partP401k14h14_221 (ChainAt.cons partP401k14h14_222 (ChainAt.cons partP401k14h14_223 (ChainAt.cons partP401k14h14_224 (ChainAt.cons partP401k14h14_225 (ChainAt.cons partP401k14h14_226 (ChainAt.cons partP401k14h14_227 (chainP401k14h14_228)))))))))))

private theorem partP401k14h14_232 : entry false policyP401k14h14 14 14 254000 227099 3 1999 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_233 : entry false policyP401k14h14 14 14 227099 195484 4 1800981 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP401k14h14_234 : entry false policyP401k14h14 14 14 195484 158594 4 1362415 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP401k14h14_235 : ChainAt false policyP401k14h14 14 14 158594 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 158594) < 500000)

private theorem chainP401k14h14_0 : ChainAt false policyP401k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP401k14h14_1 (chainP401k14h14_2)) (ChainAt.cons partP401k14h14_232 (ChainAt.cons partP401k14h14_233 (ChainAt.cons partP401k14h14_234 (chainP401k14h14_235))))

private theorem coverP401k14h14 : Covers false policyP401k14h14 14 14 :=
  chainP401k14h14_0

theorem rangeP401k14h14 : Section false 401 401 14 14 :=
  section_of (N:=401) (M:=401) (k:=14) (H:=14) (p:=12551) (u:=99135) (P:=26270) coverP401k14h14 tollP401k14h14 gainP401k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordForceCheck
