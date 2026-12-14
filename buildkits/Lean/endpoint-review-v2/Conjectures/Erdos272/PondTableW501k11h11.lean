module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 501 to 501, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW501k11h11 : Mid.Policy := ⟨501, 501, 37, 11, 8535, 93957, false⟩

private theorem gainW501k11h11 : WorstPoint.Gram.checkGain false 11 21147 501 1 = true := by
  decide +kernel

private theorem tollW501k11h11 : WorstPoint.crestToll policyW501k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW501k11h11_0 : entry false policyW501k11h11 11 11 254000 237425 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_1 : entry false policyW501k11h11 11 11 237425 220875 2 1954053 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_2 : entry false policyW501k11h11 11 11 220875 206334 2 1884895 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_3 : entry false policyW501k11h11 11 11 206334 195717 2 1821963 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_4 : entry false policyW501k11h11 11 11 195717 188347 2 1774599 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_5 : entry false policyW501k11h11 11 11 188347 183469 2 1740961 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_6 : entry false policyW501k11h11 11 11 183469 176588 2 1718333 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_7 : entry false policyW501k11h11 11 11 176588 171095 2 1685897 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_8 : entry false policyW501k11h11 11 11 171095 166246 2 1659547 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_9 : entry false policyW501k11h11 11 11 166246 162943 2 1635933 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_10 : entry false policyW501k11h11 11 11 162943 160096 2 1619649 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_11 : entry false policyW501k11h11 11 11 160096 157694 2 1605481 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_12 : entry false policyW501k11h11 11 11 157694 155482 2 1593431 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_13 : entry false policyW501k11h11 11 11 155482 153344 2 1582251 0 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_15 : entry false policyW501k11h11 11 11 153344 139842 2 1571369 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_16 : entry false policyW501k11h11 11 11 139842 130263 2 1500821 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_17 : entry false policyW501k11h11 11 11 130263 124799 2 1448681 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_18 : entry false policyW501k11h11 11 11 124799 114521 2 1418079 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_19 : entry false policyW501k11h11 11 11 114521 103901 2 1358641 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_20 : entry false policyW501k11h11 11 11 103901 97085 2 1294349 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_21 : entry false policyW501k11h11 11 11 97085 92448 3 1251341 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_22 : entry false policyW501k11h11 11 11 92448 88598 3 1221213 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_23 : entry false policyW501k11h11 11 11 88598 85077 3 1195619 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_24 : entry false policyW501k11h11 11 11 85077 81974 3 1171721 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_25 : entry false policyW501k11h11 11 11 81974 78632 3 1150247 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_26 : entry false policyW501k11h11 11 11 78632 74796 3 1126657 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_27 : entry false policyW501k11h11 11 11 74796 70659 3 1098957 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_28 : entry false policyW501k11h11 11 11 70659 66347 3 1068273 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_29 : entry false policyW501k11h11 11 11 66347 62045 3 1035319 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_30 : entry false policyW501k11h11 11 11 62045 57616 3 1001355 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_31 : entry false policyW501k11h11 11 11 57616 53292 3 965135 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_32 : entry false policyW501k11h11 11 11 53292 49370 3 928405 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_33 : entry false policyW501k11h11 11 11 49370 45876 3 893777 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_34 : entry false policyW501k11h11 11 11 45876 42752 3 861749 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_35 : entry false policyW501k11h11 11 11 42752 40071 3 832065 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_36 : entry false policyW501k11h11 11 11 40071 37948 3 805711 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_37 : entry false policyW501k11h11 11 11 37948 35981 3 784211 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_38 : entry false policyW501k11h11 11 11 35981 34434 3 763749 0 189105 = true := by
  decide +kernel

private theorem partW501k11h11_40 : entry false policyW501k11h11 11 11 34434 29471 3 747259 0 35709 = true := by
  decide +kernel

private theorem partW501k11h11_41 : entry false policyW501k11h11 11 11 29471 26223 3 691687 0 35709 = true := by
  decide +kernel

private theorem partW501k11h11_42 : entry false policyW501k11h11 11 11 26223 24213 3 652743 0 35709 = true := by
  decide +kernel

private theorem partW501k11h11_44 : entry false policyW501k11h11 11 11 24213 21556 3 627423 0 17854 = true := by
  decide +kernel

private theorem partW501k11h11_45 : entry false policyW501k11h11 11 11 21556 19887 3 592281 0 17854 = true := by
  decide +kernel

private theorem partW501k11h11_47 : entry false policyW501k11h11 11 11 19887 18230 3 569087 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_48 : entry false policyW501k11h11 11 11 18230 17146 3 545077 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_49 : entry false policyW501k11h11 11 11 17146 16540 3 528773 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_50 : entry false policyW501k11h11 11 11 16540 16141 3 519433 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_51 : entry false policyW501k11h11 11 11 16141 15917 3 513191 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_52 : entry false policyW501k11h11 11 11 15917 15792 3 509653 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_53 : entry false policyW501k11h11 11 11 15792 15733 3 507667 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_54 : entry false policyW501k11h11 11 11 15733 15703 3 506727 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_55 : entry false policyW501k11h11 11 11 15703 15685 3 506249 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_56 : entry false policyW501k11h11 11 11 15685 15671 3 505961 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_57 : entry false policyW501k11h11 11 11 15671 15657 3 505737 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_58 : entry false policyW501k11h11 11 11 15657 15651 3 505513 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_59 : entry false policyW501k11h11 11 11 15651 15648 3 505417 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_60 : entry false policyW501k11h11 11 11 15648 15647 3 505369 0 8927 = true := by
  decide +kernel

private theorem partW501k11h11_62 : entry false policyW501k11h11 11 11 15647 15299 3 505353 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_63 : entry false policyW501k11h11 11 11 15299 15117 3 499759 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_64 : entry false policyW501k11h11 11 11 15117 14969 3 496807 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_65 : entry false policyW501k11h11 11 11 14969 14902 3 494393 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_66 : entry false policyW501k11h11 11 11 14902 14854 3 493297 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_67 : entry false policyW501k11h11 11 11 14854 14830 3 492509 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_68 : entry false policyW501k11h11 11 11 14830 14821 3 492115 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_69 : entry false policyW501k11h11 11 11 14821 14817 3 491969 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_70 : entry false policyW501k11h11 11 11 14817 14815 3 491903 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_71 : entry false policyW501k11h11 11 11 14815 14814 3 491869 0 4463 = true := by
  decide +kernel

private theorem partW501k11h11_73 : entry false policyW501k11h11 11 11 14814 14640 3 491853 0 2231 = true := by
  decide +kernel

private theorem partW501k11h11_74 : entry false policyW501k11h11 11 11 14640 14547 3 488985 0 2231 = true := by
  decide +kernel

private theorem partW501k11h11_75 : entry false policyW501k11h11 11 11 14547 14510 3 487445 0 2231 = true := by
  decide +kernel

private theorem partW501k11h11_76 : entry false policyW501k11h11 11 11 14510 14493 3 486831 0 2231 = true := by
  decide +kernel

private theorem partW501k11h11_77 : entry false policyW501k11h11 11 11 14493 14482 3 486549 0 2231 = true := by
  decide +kernel

private theorem partW501k11h11_78 : entry false policyW501k11h11 11 11 14482 14478 3 486367 0 2231 = true := by
  decide +kernel

private theorem partW501k11h11_79 : entry false policyW501k11h11 11 11 14478 14476 3 486301 0 2231 = true := by
  decide +kernel

private theorem partW501k11h11_80 : entry false policyW501k11h11 11 11 14476 14475 3 486267 0 2231 = true := by
  decide +kernel

private theorem partW501k11h11_82 : entry false policyW501k11h11 11 11 14475 14301 4 486251 0 1115 = true := by
  decide +kernel

private theorem partW501k11h11_83 : entry false policyW501k11h11 11 11 14301 14057 4 483349 0 1115 = true := by
  decide +kernel

private theorem partW501k11h11_84 : entry false policyW501k11h11 11 11 14057 13734 4 479251 0 1115 = true := by
  decide +kernel

private theorem partW501k11h11_85 : entry false policyW501k11h11 11 11 13734 13295 4 473771 0 1115 = true := by
  decide +kernel

private theorem partW501k11h11_86 : entry false policyW501k11h11 11 11 13295 12699 4 466217 0 1115 = true := by
  decide +kernel

private theorem partW501k11h11_87 : entry false policyW501k11h11 11 11 12699 11957 4 455761 0 1115 = true := by
  decide +kernel

private theorem partW501k11h11_88 : entry false policyW501k11h11 11 11 11957 10971 4 442395 0 1115 = true := by
  decide +kernel

private theorem partW501k11h11_89 : entry false policyW501k11h11 11 11 10971 8370 3 1129465553436 0 1115 = true := by
  decide +kernel

private theorem partW501k11h11_90 : entry false policyW501k11h11 11 11 8370 0 3 1143061514012 0 1115 = true := by
  decide +kernel

private theorem chainW501k11h11_83 : ChainAt false policyW501k11h11 11 11 14301 0 1115 :=
  ChainAt.cons partW501k11h11_83 (ChainAt.cons partW501k11h11_84 (ChainAt.cons partW501k11h11_85 (ChainAt.cons partW501k11h11_86 (ChainAt.cons partW501k11h11_87 (ChainAt.cons partW501k11h11_88 (ChainAt.cons partW501k11h11_89 (ChainAt.endAt partW501k11h11_90)))))))

private theorem partW501k11h11_91 : entry false policyW501k11h11 11 11 14475 14111 4 479127 1115 2231 = true := by
  decide +kernel

private theorem partW501k11h11_92 : entry false policyW501k11h11 11 11 14111 13610 4 472915 1115 2231 = true := by
  decide +kernel

private theorem partW501k11h11_93 : entry false policyW501k11h11 11 11 13610 12945 4 464227 1115 2231 = true := by
  decide +kernel

private theorem partW501k11h11_94 : entry false policyW501k11h11 11 11 12945 12090 4 452435 1115 2231 = true := by
  decide +kernel

private theorem partW501k11h11_95 : entry false policyW501k11h11 11 11 12090 10915 4 436795 1115 2231 = true := by
  decide +kernel

private theorem partW501k11h11_96 : entry false policyW501k11h11 11 11 10915 7317 3 1125175539498 1115 2231 = true := by
  decide +kernel

private theorem partW501k11h11_97 : entry false policyW501k11h11 11 11 7317 0 2 1189613525716 1115 2231 = true := by
  decide +kernel

private theorem chainW501k11h11_92 : ChainAt false policyW501k11h11 11 11 14111 1115 2231 :=
  ChainAt.cons partW501k11h11_92 (ChainAt.cons partW501k11h11_93 (ChainAt.cons partW501k11h11_94 (ChainAt.cons partW501k11h11_95 (ChainAt.cons partW501k11h11_96 (ChainAt.endAt partW501k11h11_97)))))

private theorem chainW501k11h11_81 : ChainAt false policyW501k11h11 11 11 14475 0 2231 :=
  ChainAt.split (mid:=1115) (ChainAt.cons partW501k11h11_82 (chainW501k11h11_83)) (ChainAt.cons partW501k11h11_91 (chainW501k11h11_92))

private theorem partW501k11h11_98 : entry false policyW501k11h11 11 11 14814 14575 4 477647 2231 4463 = true := by
  decide +kernel

private theorem partW501k11h11_99 : entry false policyW501k11h11 11 11 14575 14239 4 473545 2231 4463 = true := by
  decide +kernel

private theorem partW501k11h11_100 : entry false policyW501k11h11 11 11 14239 13806 4 467717 2231 4463 = true := by
  decide +kernel

private theorem partW501k11h11_101 : entry false policyW501k11h11 11 11 13806 13225 4 460095 2231 4463 = true := by
  decide +kernel

private theorem partW501k11h11_102 : entry false policyW501k11h11 11 11 13225 12408 4 449659 2231 4463 = true := by
  decide +kernel

private theorem partW501k11h11_103 : entry false policyW501k11h11 11 11 12408 11375 4 434553 2231 4463 = true := by
  decide +kernel

private theorem partW501k11h11_104 : entry false policyW501k11h11 11 11 11375 8523 3 1118203532846 2231 4463 = true := by
  decide +kernel

private theorem partW501k11h11_105 : entry false policyW501k11h11 11 11 8523 0 3 1133065486824 2231 4463 = true := by
  decide +kernel

private theorem chainW501k11h11_72 : ChainAt false policyW501k11h11 11 11 14814 0 4463 :=
  ChainAt.split (mid:=2231) (ChainAt.cons partW501k11h11_73 (ChainAt.cons partW501k11h11_74 (ChainAt.cons partW501k11h11_75 (ChainAt.cons partW501k11h11_76 (ChainAt.cons partW501k11h11_77 (ChainAt.cons partW501k11h11_78 (ChainAt.cons partW501k11h11_79 (ChainAt.cons partW501k11h11_80 (chainW501k11h11_81))))))))) (ChainAt.cons partW501k11h11_98 (ChainAt.cons partW501k11h11_99 (ChainAt.cons partW501k11h11_100 (ChainAt.cons partW501k11h11_101 (ChainAt.cons partW501k11h11_102 (ChainAt.cons partW501k11h11_103 (ChainAt.cons partW501k11h11_104 (ChainAt.endAt partW501k11h11_105))))))))

private theorem chainW501k11h11_69 : ChainAt false policyW501k11h11 11 11 14821 0 4463 :=
  ChainAt.cons partW501k11h11_69 (ChainAt.cons partW501k11h11_70 (ChainAt.cons partW501k11h11_71 (chainW501k11h11_72)))

private theorem partW501k11h11_106 : entry false policyW501k11h11 11 11 15647 15168 3 477315 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_107 : entry false policyW501k11h11 11 11 15168 14913 3 468971 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_108 : entry false policyW501k11h11 11 11 14913 14711 4 464465 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_109 : entry false policyW501k11h11 11 11 14711 14454 4 460863 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_110 : entry false policyW501k11h11 11 11 14454 14097 4 456239 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_111 : entry false policyW501k11h11 11 11 14097 13588 4 449735 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_112 : entry false policyW501k11h11 11 11 13588 12853 4 440289 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_113 : entry false policyW501k11h11 11 11 12853 11888 4 426267 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_114 : entry false policyW501k11h11 11 11 11888 9518 3 1106395513492 4463 8927 = true := by
  decide +kernel

private theorem partW501k11h11_115 : entry false policyW501k11h11 11 11 9518 424 3 1118689474176 4463 8927 = true := by
  decide +kernel

private theorem chainW501k11h11_116 : ChainAt false policyW501k11h11 11 11 424 4463 8927 :=
  ChainAt.close (by decide +kernel : min 8927 (Maple.exteriorCost 424) < 4463)

private theorem chainW501k11h11_113 : ChainAt false policyW501k11h11 11 11 12853 4463 8927 :=
  ChainAt.cons partW501k11h11_113 (ChainAt.cons partW501k11h11_114 (ChainAt.cons partW501k11h11_115 (chainW501k11h11_116)))

private theorem chainW501k11h11_61 : ChainAt false policyW501k11h11 11 11 15647 0 8927 :=
  ChainAt.split (mid:=4463) (ChainAt.cons partW501k11h11_62 (ChainAt.cons partW501k11h11_63 (ChainAt.cons partW501k11h11_64 (ChainAt.cons partW501k11h11_65 (ChainAt.cons partW501k11h11_66 (ChainAt.cons partW501k11h11_67 (ChainAt.cons partW501k11h11_68 (chainW501k11h11_69)))))))) (ChainAt.cons partW501k11h11_106 (ChainAt.cons partW501k11h11_107 (ChainAt.cons partW501k11h11_108 (ChainAt.cons partW501k11h11_109 (ChainAt.cons partW501k11h11_110 (ChainAt.cons partW501k11h11_111 (ChainAt.cons partW501k11h11_112 (chainW501k11h11_113))))))))

private theorem chainW501k11h11_55 : ChainAt false policyW501k11h11 11 11 15703 0 8927 :=
  ChainAt.cons partW501k11h11_55 (ChainAt.cons partW501k11h11_56 (ChainAt.cons partW501k11h11_57 (ChainAt.cons partW501k11h11_58 (ChainAt.cons partW501k11h11_59 (ChainAt.cons partW501k11h11_60 (chainW501k11h11_61))))))

private theorem partW501k11h11_117 : entry false policyW501k11h11 11 11 19887 17982 3 519943 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_118 : entry false policyW501k11h11 11 11 17982 16752 3 488275 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_119 : entry false policyW501k11h11 11 11 16752 15978 3 466629 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_120 : entry false policyW501k11h11 11 11 15978 15547 3 452449 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_121 : entry false policyW501k11h11 11 11 15547 15319 3 444347 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_122 : entry false policyW501k11h11 11 11 15319 15108 4 439997 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_123 : entry false policyW501k11h11 11 11 15108 14812 4 435931 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_124 : entry false policyW501k11h11 11 11 14812 14432 4 430157 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_125 : entry false policyW501k11h11 11 11 14432 13944 4 422625 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_126 : entry false policyW501k11h11 11 11 13944 13283 4 412737 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_127 : entry false policyW501k11h11 11 11 13283 12030 4 398929 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_128 : entry false policyW501k11h11 11 11 12030 8181 3 1087411458666 8927 17854 = true := by
  decide +kernel

private theorem partW501k11h11_129 : entry false policyW501k11h11 11 11 8181 0 2 267392 8927 17854 = true := by
  decide +kernel

private theorem chainW501k11h11_125 : ChainAt false policyW501k11h11 11 11 14432 8927 17854 :=
  ChainAt.cons partW501k11h11_125 (ChainAt.cons partW501k11h11_126 (ChainAt.cons partW501k11h11_127 (ChainAt.cons partW501k11h11_128 (ChainAt.endAt partW501k11h11_129))))

private theorem chainW501k11h11_46 : ChainAt false policyW501k11h11 11 11 19887 0 17854 :=
  ChainAt.split (mid:=8927) (ChainAt.cons partW501k11h11_47 (ChainAt.cons partW501k11h11_48 (ChainAt.cons partW501k11h11_49 (ChainAt.cons partW501k11h11_50 (ChainAt.cons partW501k11h11_51 (ChainAt.cons partW501k11h11_52 (ChainAt.cons partW501k11h11_53 (ChainAt.cons partW501k11h11_54 (chainW501k11h11_55))))))))) (ChainAt.cons partW501k11h11_117 (ChainAt.cons partW501k11h11_118 (ChainAt.cons partW501k11h11_119 (ChainAt.cons partW501k11h11_120 (ChainAt.cons partW501k11h11_121 (ChainAt.cons partW501k11h11_122 (ChainAt.cons partW501k11h11_123 (ChainAt.cons partW501k11h11_124 (chainW501k11h11_125)))))))))

private theorem partW501k11h11_130 : entry false policyW501k11h11 11 11 24213 19838 3 536543 17854 35709 = true := by
  decide +kernel

private theorem partW501k11h11_131 : entry false policyW501k11h11 11 11 19838 16994 3 460055 17854 35709 = true := by
  decide +kernel

private theorem partW501k11h11_132 : entry false policyW501k11h11 11 11 16994 14467 4 401747 17854 35709 = true := by
  decide +kernel

private theorem partW501k11h11_133 : entry false policyW501k11h11 11 11 14467 9541 4 340569 17854 35709 = true := by
  decide +kernel

private theorem partW501k11h11_134 : entry false policyW501k11h11 11 11 9541 0 2 1108365254426 17854 35709 = true := by
  decide +kernel

private theorem chainW501k11h11_43 : ChainAt false policyW501k11h11 11 11 24213 0 35709 :=
  ChainAt.split (mid:=17854) (ChainAt.cons partW501k11h11_44 (ChainAt.cons partW501k11h11_45 (chainW501k11h11_46))) (ChainAt.cons partW501k11h11_130 (ChainAt.cons partW501k11h11_131 (ChainAt.cons partW501k11h11_132 (ChainAt.cons partW501k11h11_133 (ChainAt.endAt partW501k11h11_134)))))

private theorem chainW501k11h11_41 : ChainAt false policyW501k11h11 11 11 29471 0 35709 :=
  ChainAt.cons partW501k11h11_41 (ChainAt.cons partW501k11h11_42 (chainW501k11h11_43))

private theorem partW501k11h11_135 : entry false policyW501k11h11 11 11 34434 27088 3 596393 35709 189105 = true := by
  decide +kernel

private theorem partW501k11h11_136 : entry false policyW501k11h11 11 11 27088 19966 3 467363 35709 189105 = true := by
  decide +kernel

private theorem partW501k11h11_137 : entry false policyW501k11h11 11 11 19966 9217 4 273611 35709 189105 = true := by
  decide +kernel

private theorem chainW501k11h11_138 : ChainAt false policyW501k11h11 11 11 9217 35709 189105 :=
  ChainAt.close (by decide +kernel : min 189105 (Maple.exteriorCost 9217) < 35709)

private theorem chainW501k11h11_136 : ChainAt false policyW501k11h11 11 11 27088 35709 189105 :=
  ChainAt.cons partW501k11h11_136 (ChainAt.cons partW501k11h11_137 (chainW501k11h11_138))

private theorem chainW501k11h11_39 : ChainAt false policyW501k11h11 11 11 34434 0 189105 :=
  ChainAt.split (mid:=35709) (ChainAt.cons partW501k11h11_40 (chainW501k11h11_41)) (ChainAt.cons partW501k11h11_135 (chainW501k11h11_136))

private theorem chainW501k11h11_27 : ChainAt false policyW501k11h11 11 11 74796 0 189105 :=
  ChainAt.cons partW501k11h11_27 (ChainAt.cons partW501k11h11_28 (ChainAt.cons partW501k11h11_29 (ChainAt.cons partW501k11h11_30 (ChainAt.cons partW501k11h11_31 (ChainAt.cons partW501k11h11_32 (ChainAt.cons partW501k11h11_33 (ChainAt.cons partW501k11h11_34 (ChainAt.cons partW501k11h11_35 (ChainAt.cons partW501k11h11_36 (ChainAt.cons partW501k11h11_37 (ChainAt.cons partW501k11h11_38 (chainW501k11h11_39))))))))))))

private theorem partW501k11h11_139 : entry false policyW501k11h11 11 11 153344 126689 2 1424225 189105 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_140 : entry false policyW501k11h11 11 11 126689 103790 2 1193907 189105 1000000 = true := by
  decide +kernel

private theorem partW501k11h11_141 : entry false policyW501k11h11 11 11 103790 73739 3 922511 189105 1000000 = true := by
  decide +kernel

private theorem chainW501k11h11_142 : ChainAt false policyW501k11h11 11 11 73739 189105 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 73739) < 189105)

private theorem chainW501k11h11_14 : ChainAt false policyW501k11h11 11 11 153344 0 1000000 :=
  ChainAt.split (mid:=189105) (ChainAt.cons partW501k11h11_15 (ChainAt.cons partW501k11h11_16 (ChainAt.cons partW501k11h11_17 (ChainAt.cons partW501k11h11_18 (ChainAt.cons partW501k11h11_19 (ChainAt.cons partW501k11h11_20 (ChainAt.cons partW501k11h11_21 (ChainAt.cons partW501k11h11_22 (ChainAt.cons partW501k11h11_23 (ChainAt.cons partW501k11h11_24 (ChainAt.cons partW501k11h11_25 (ChainAt.cons partW501k11h11_26 (chainW501k11h11_27))))))))))))) (ChainAt.cons partW501k11h11_139 (ChainAt.cons partW501k11h11_140 (ChainAt.cons partW501k11h11_141 (chainW501k11h11_142))))

private theorem chainW501k11h11_13 : ChainAt false policyW501k11h11 11 11 155482 0 1000000 :=
  ChainAt.cons partW501k11h11_13 (chainW501k11h11_14)

private theorem coverW501k11h11 : Covers false policyW501k11h11 11 11 :=
  ChainAt.cons partW501k11h11_0 (ChainAt.cons partW501k11h11_1 (ChainAt.cons partW501k11h11_2 (ChainAt.cons partW501k11h11_3 (ChainAt.cons partW501k11h11_4 (ChainAt.cons partW501k11h11_5 (ChainAt.cons partW501k11h11_6 (ChainAt.cons partW501k11h11_7 (ChainAt.cons partW501k11h11_8 (ChainAt.cons partW501k11h11_9 (ChainAt.cons partW501k11h11_10 (ChainAt.cons partW501k11h11_11 (ChainAt.cons partW501k11h11_12 (chainW501k11h11_13)))))))))))))

theorem rangeW501k11h11 : Section false 501 501 11 11 :=
  section_of (N:=501) (M:=501) (k:=11) (H:=11) (p:=8535) (u:=93957) (P:=21147) coverW501k11h11 tollW501k11h11 gainW501k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
