module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 454 to 456, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP454k17h17 : Mid.Policy := ⟨454, 456, 36, 17, 12702, 101689, false⟩

private theorem gainP454k17h17 : WorstPoint.Gram.checkGain false 17 33817 454 3 = true := by
  decide +kernel

private theorem tollP454k17h17 : WorstPoint.crestToll policyP454k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP454k17h17_1 : entry false policyP454k17h17 17 17 254000 240678 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partP454k17h17_2 : entry false policyP454k17h17 17 17 240678 237808 4 6255973613 0 500000 = true := by
  decide +kernel

private theorem partP454k17h17_3 : entry false policyP454k17h17 17 17 237808 235771 4 6055961679 0 500000 = true := by
  decide +kernel

private theorem partP454k17h17_5 : entry false policyP454k17h17 17 17 235771 221504 4 5855953107 0 250000 = true := by
  decide +kernel

private theorem partP454k17h17_6 : entry false policyP454k17h17 17 17 221504 210105 4 5653893223 0 250000 = true := by
  decide +kernel

private theorem partP454k17h17_7 : entry false policyP454k17h17 17 17 210105 204331 4 5453843943 0 250000 = true := by
  decide +kernel

private theorem partP454k17h17_8 : entry false policyP454k17h17 17 17 204331 201709 4 5453818573 0 250000 = true := by
  decide +kernel

private theorem partP454k17h17_10 : entry false policyP454k17h17 17 17 201709 189908 4 5253806735 0 125000 = true := by
  decide +kernel

private theorem partP454k17h17_11 : entry false policyP454k17h17 17 17 189908 180743 4 5051753189 0 125000 = true := by
  decide +kernel

private theorem partP454k17h17_12 : entry false policyP454k17h17 17 17 180743 172944 4 5051710607 0 125000 = true := by
  decide +kernel

private theorem partP454k17h17_13 : entry false policyP454k17h17 17 17 172944 167823 4 4851673313 0 125000 = true := by
  decide +kernel

private theorem partP454k17h17_14 : entry false policyP454k17h17 17 17 167823 162764 4 4851648501 0 125000 = true := by
  decide +kernel

private theorem partP454k17h17_15 : entry false policyP454k17h17 17 17 162764 159611 4 4853623615 0 125000 = true := by
  decide +kernel

private theorem partP454k17h17_16 : entry false policyP454k17h17 17 17 159611 156679 4 4851607905 0 125000 = true := by
  decide +kernel

private theorem partP454k17h17_17 : entry false policyP454k17h17 17 17 156679 155160 4 4851593159 0 125000 = true := by
  decide +kernel

private theorem partP454k17h17_19 : entry false policyP454k17h17 17 17 155160 146554 4 4651585267 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_20 : entry false policyP454k17h17 17 17 146554 139160 4 4653540949 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_21 : entry false policyP454k17h17 17 17 139160 133750 4 4653501821 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_22 : entry false policyP454k17h17 17 17 133750 129782 5 4653472527 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_23 : entry false policyP454k17h17 17 17 129782 127658 5 4673450685 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_24 : entry false policyP454k17h17 17 17 127658 125865 5 4673438845 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_25 : entry false policyP454k17h17 17 17 125865 124259 5 4673428773 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_26 : entry false policyP454k17h17 17 17 124259 121408 5 4673419689 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_27 : entry false policyP454k17h17 17 17 121408 118043 5 4673403421 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_28 : entry false policyP454k17h17 17 17 118043 114190 5 4673383969 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_29 : entry false policyP454k17h17 17 17 114190 110524 5 4673361355 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_30 : entry false policyP454k17h17 17 17 110524 107313 5 4673339481 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_31 : entry false policyP454k17h17 17 17 107313 105086 5 4673320021 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_32 : entry false policyP454k17h17 17 17 105086 103435 5 551175852854 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_33 : entry false policyP454k17h17 17 17 103435 100694 5 557427848880 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_34 : entry false policyP454k17h17 17 17 100694 97069 5 567849842142 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_35 : entry false policyP454k17h17 17 17 97069 92109 5 581713832948 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_36 : entry false policyP454k17h17 17 17 92109 85407 5 600831819810 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_37 : entry false policyP454k17h17 17 17 85407 76520 5 626951800930 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_38 : entry false policyP454k17h17 17 17 76520 65105 5 662109773598 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_39 : entry false policyP454k17h17 17 17 65105 51163 5 708195733822 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_40 : entry false policyP454k17h17 17 17 51163 32621 5 909770 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_41 : entry false policyP454k17h17 17 17 32621 5468 4 727452 0 62500 = true := by
  decide +kernel

private theorem partP454k17h17_42 : entry false policyP454k17h17 17 17 5468 0 2 300784 0 62500 = true := by
  decide +kernel

private theorem chainP454k17h17_41 : ChainAt false policyP454k17h17 17 17 32621 0 62500 :=
  ChainAt.cons partP454k17h17_41 (ChainAt.endAt partP454k17h17_42)

private theorem chainP454k17h17_27 : ChainAt false policyP454k17h17 17 17 121408 0 62500 :=
  ChainAt.cons partP454k17h17_27 (ChainAt.cons partP454k17h17_28 (ChainAt.cons partP454k17h17_29 (ChainAt.cons partP454k17h17_30 (ChainAt.cons partP454k17h17_31 (ChainAt.cons partP454k17h17_32 (ChainAt.cons partP454k17h17_33 (ChainAt.cons partP454k17h17_34 (ChainAt.cons partP454k17h17_35 (ChainAt.cons partP454k17h17_36 (ChainAt.cons partP454k17h17_37 (ChainAt.cons partP454k17h17_38 (ChainAt.cons partP454k17h17_39 (ChainAt.cons partP454k17h17_40 (chainP454k17h17_41))))))))))))))

private theorem partP454k17h17_43 : entry false policyP454k17h17 17 17 155160 142348 4 4853548425 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_44 : entry false policyP454k17h17 17 17 142348 132480 4 4853473955 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_45 : entry false policyP454k17h17 17 17 132480 123233 5 4873413665 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_46 : entry false policyP454k17h17 17 17 123233 115882 5 4873354445 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_47 : entry false policyP454k17h17 17 17 115882 110146 5 4873305231 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_48 : entry false policyP454k17h17 17 17 110146 105439 5 4875265345 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_49 : entry false policyP454k17h17 17 17 105439 101187 5 4875231529 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_50 : entry false policyP454k17h17 17 17 101187 97803 5 4875200061 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_51 : entry false policyP454k17h17 17 17 97803 95511 5 4875174335 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_52 : entry false policyP454k17h17 17 17 95511 92595 5 357293508958 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_53 : entry false policyP454k17h17 17 17 92595 89130 5 368207496778 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_54 : entry false policyP454k17h17 17 17 89130 84797 5 381251481666 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_55 : entry false policyP454k17h17 17 17 84797 79311 5 397675461686 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_56 : entry false policyP454k17h17 17 17 79311 72712 5 418655434432 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_57 : entry false policyP454k17h17 17 17 72712 64231 5 954026 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_58 : entry false policyP454k17h17 17 17 64231 52135 5 867104 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_59 : entry false policyP454k17h17 17 17 52135 33043 5 721428 62500 125000 = true := by
  decide +kernel

private theorem partP454k17h17_60 : entry false policyP454k17h17 17 17 33043 0 4 659218999726 62500 125000 = true := by
  decide +kernel

private theorem chainP454k17h17_51 : ChainAt false policyP454k17h17 17 17 97803 62500 125000 :=
  ChainAt.cons partP454k17h17_51 (ChainAt.cons partP454k17h17_52 (ChainAt.cons partP454k17h17_53 (ChainAt.cons partP454k17h17_54 (ChainAt.cons partP454k17h17_55 (ChainAt.cons partP454k17h17_56 (ChainAt.cons partP454k17h17_57 (ChainAt.cons partP454k17h17_58 (ChainAt.cons partP454k17h17_59 (ChainAt.endAt partP454k17h17_60)))))))))

private theorem chainP454k17h17_18 : ChainAt false policyP454k17h17 17 17 155160 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP454k17h17_19 (ChainAt.cons partP454k17h17_20 (ChainAt.cons partP454k17h17_21 (ChainAt.cons partP454k17h17_22 (ChainAt.cons partP454k17h17_23 (ChainAt.cons partP454k17h17_24 (ChainAt.cons partP454k17h17_25 (ChainAt.cons partP454k17h17_26 (chainP454k17h17_27))))))))) (ChainAt.cons partP454k17h17_43 (ChainAt.cons partP454k17h17_44 (ChainAt.cons partP454k17h17_45 (ChainAt.cons partP454k17h17_46 (ChainAt.cons partP454k17h17_47 (ChainAt.cons partP454k17h17_48 (ChainAt.cons partP454k17h17_49 (ChainAt.cons partP454k17h17_50 (chainP454k17h17_51)))))))))

private theorem chainP454k17h17_13 : ChainAt false policyP454k17h17 17 17 172944 0 125000 :=
  ChainAt.cons partP454k17h17_13 (ChainAt.cons partP454k17h17_14 (ChainAt.cons partP454k17h17_15 (ChainAt.cons partP454k17h17_16 (ChainAt.cons partP454k17h17_17 (chainP454k17h17_18)))))

private theorem partP454k17h17_61 : entry false policyP454k17h17 17 17 201709 184089 4 5453773677 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_62 : entry false policyP454k17h17 17 17 184089 170364 4 5253677267 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_63 : entry false policyP454k17h17 17 17 170364 159929 4 5053597337 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_64 : entry false policyP454k17h17 17 17 159929 152501 4 5053533381 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_65 : entry false policyP454k17h17 17 17 152501 144119 4 5053485825 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_66 : entry false policyP454k17h17 17 17 144119 135538 4 5053429843 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_67 : entry false policyP454k17h17 17 17 135538 128933 4 5053369607 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_68 : entry false policyP454k17h17 17 17 128933 124410 5 5055320917 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_69 : entry false policyP454k17h17 17 17 124410 120663 5 5075286263 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_70 : entry false policyP454k17h17 17 17 120663 118087 5 5075256625 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_71 : entry false policyP454k17h17 17 17 118087 115287 5 5075235725 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_72 : entry false policyP454k17h17 17 17 115287 113301 5 5075212489 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_73 : entry false policyP454k17h17 17 17 113301 111233 5 5075195659 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_74 : entry false policyP454k17h17 17 17 111233 109672 5 5075177805 125000 250000 = true := by
  decide +kernel

private theorem partP454k17h17_76 : entry false policyP454k17h17 17 17 109672 102647 5 5075164095 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_77 : entry false policyP454k17h17 17 17 102647 97294 5 5075099631 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_78 : entry false policyP454k17h17 17 17 97294 93442 5 5075046971 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_79 : entry false policyP454k17h17 17 17 93442 90281 5 5075006783 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_80 : entry false policyP454k17h17 17 17 90281 87966 5 5094972133 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_81 : entry false policyP454k17h17 17 17 87966 84993 5 940534 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_82 : entry false policyP454k17h17 17 17 84993 80893 5 904914 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_83 : entry false policyP454k17h17 17 17 80893 73903 5 852318 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_84 : entry false policyP454k17h17 17 17 73903 62077 5 749924 125000 187500 = true := by
  decide +kernel

private theorem partP454k17h17_85 : entry false policyP454k17h17 17 17 62077 38626 5 257762748840 125000 187500 = true := by
  decide +kernel

private theorem chainP454k17h17_86 : ChainAt false policyP454k17h17 17 17 38626 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 38626) < 125000)

private theorem chainP454k17h17_78 : ChainAt false policyP454k17h17 17 17 97294 125000 187500 :=
  ChainAt.cons partP454k17h17_78 (ChainAt.cons partP454k17h17_79 (ChainAt.cons partP454k17h17_80 (ChainAt.cons partP454k17h17_81 (ChainAt.cons partP454k17h17_82 (ChainAt.cons partP454k17h17_83 (ChainAt.cons partP454k17h17_84 (ChainAt.cons partP454k17h17_85 (chainP454k17h17_86))))))))

private theorem partP454k17h17_87 : entry false policyP454k17h17 17 17 109672 98783 5 5275014067 187500 250000 = true := by
  decide +kernel

private theorem partP454k17h17_88 : entry false policyP454k17h17 17 17 98783 86781 5 5274855545 187500 250000 = true := by
  decide +kernel

private theorem partP454k17h17_89 : entry false policyP454k17h17 17 17 86781 68507 5 550650 187500 250000 = true := by
  decide +kernel

private theorem chainP454k17h17_90 : ChainAt false policyP454k17h17 17 17 68507 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 68507) < 187500)

private theorem chainP454k17h17_89 : ChainAt false policyP454k17h17 17 17 86781 187500 250000 :=
  ChainAt.cons partP454k17h17_89 (chainP454k17h17_90)

private theorem chainP454k17h17_75 : ChainAt false policyP454k17h17 17 17 109672 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP454k17h17_76 (ChainAt.cons partP454k17h17_77 (chainP454k17h17_78))) (ChainAt.cons partP454k17h17_87 (ChainAt.cons partP454k17h17_88 (chainP454k17h17_89)))

private theorem chainP454k17h17_64 : ChainAt false policyP454k17h17 17 17 159929 125000 250000 :=
  ChainAt.cons partP454k17h17_64 (ChainAt.cons partP454k17h17_65 (ChainAt.cons partP454k17h17_66 (ChainAt.cons partP454k17h17_67 (ChainAt.cons partP454k17h17_68 (ChainAt.cons partP454k17h17_69 (ChainAt.cons partP454k17h17_70 (ChainAt.cons partP454k17h17_71 (ChainAt.cons partP454k17h17_72 (ChainAt.cons partP454k17h17_73 (ChainAt.cons partP454k17h17_74 (chainP454k17h17_75)))))))))))

private theorem chainP454k17h17_9 : ChainAt false policyP454k17h17 17 17 201709 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP454k17h17_10 (ChainAt.cons partP454k17h17_11 (ChainAt.cons partP454k17h17_12 (chainP454k17h17_13)))) (ChainAt.cons partP454k17h17_61 (ChainAt.cons partP454k17h17_62 (ChainAt.cons partP454k17h17_63 (chainP454k17h17_64))))

private theorem partP454k17h17_91 : entry false policyP454k17h17 17 17 235771 208995 4 1927091 250000 500000 = true := by
  decide +kernel

private theorem partP454k17h17_92 : entry false policyP454k17h17 17 17 208995 192499 4 5855773361 250000 500000 = true := by
  decide +kernel

private theorem partP454k17h17_93 : entry false policyP454k17h17 17 17 192499 183517 4 5453663703 250000 500000 = true := by
  decide +kernel

private theorem partP454k17h17_94 : entry false policyP454k17h17 17 17 183517 172915 4 5453599615 250000 500000 = true := by
  decide +kernel

private theorem partP454k17h17_95 : entry false policyP454k17h17 17 17 172915 157204 4 5253518539 250000 500000 = true := by
  decide +kernel

private theorem partP454k17h17_96 : entry false policyP454k17h17 17 17 157204 141084 4 5255385049 250000 500000 = true := by
  decide +kernel

private theorem partP454k17h17_97 : entry false policyP454k17h17 17 17 141084 124410 5 5255222537 250000 500000 = true := by
  decide +kernel

private theorem partP454k17h17_98 : entry false policyP454k17h17 17 17 124410 108971 5 995471 250000 500000 = true := by
  decide +kernel

private theorem chainP454k17h17_99 : ChainAt false policyP454k17h17 17 17 108971 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 108971) < 250000)

private theorem chainP454k17h17_4 : ChainAt false policyP454k17h17 17 17 235771 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP454k17h17_5 (ChainAt.cons partP454k17h17_6 (ChainAt.cons partP454k17h17_7 (ChainAt.cons partP454k17h17_8 (chainP454k17h17_9))))) (ChainAt.cons partP454k17h17_91 (ChainAt.cons partP454k17h17_92 (ChainAt.cons partP454k17h17_93 (ChainAt.cons partP454k17h17_94 (ChainAt.cons partP454k17h17_95 (ChainAt.cons partP454k17h17_96 (ChainAt.cons partP454k17h17_97 (ChainAt.cons partP454k17h17_98 (chainP454k17h17_99)))))))))

private theorem partP454k17h17_100 : entry false policyP454k17h17 17 17 254000 222356 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP454k17h17_101 : entry false policyP454k17h17 17 17 222356 186272 4 1751793 500000 1000000 = true := by
  decide +kernel

private theorem chainP454k17h17_102 : ChainAt false policyP454k17h17 17 17 186272 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186272) < 500000)

private theorem chainP454k17h17_0 : ChainAt false policyP454k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP454k17h17_1 (ChainAt.cons partP454k17h17_2 (ChainAt.cons partP454k17h17_3 (chainP454k17h17_4)))) (ChainAt.cons partP454k17h17_100 (ChainAt.cons partP454k17h17_101 (chainP454k17h17_102)))

private theorem coverP454k17h17 : Covers false policyP454k17h17 17 17 :=
  chainP454k17h17_0

theorem rangeP454k17h17 : Section false 454 456 17 17 :=
  section_of (N:=454) (M:=456) (k:=17) (H:=17) (p:=12702) (u:=101689) (P:=33817) coverP454k17h17 tollP454k17h17 gainP454k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
