module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordForceChain

/-! Refined column bounds for boards 400 to 400, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordForceCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyP400k16h16 : Mid.Policy := ⟨400, 400, 39, 16, 13714, 102285, false⟩

private theorem gainP400k16h16 : WorstPoint.Gram.checkGain false 16 31257 400 1 = true := by
  decide +kernel

private theorem tollP400k16h16 : WorstPoint.crestToll policyP400k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP400k16h16_2 : entry false policyP400k16h16 16 16 254000 234558 4 6054006055 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_3 : entry false policyP400k16h16 16 16 234558 229233 4 6055948303 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_4 : entry false policyP400k16h16 16 16 229233 226184 4 5853925985 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_5 : entry false policyP400k16h16 16 16 226184 220851 4 6055913409 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_6 : entry false policyP400k16h16 16 16 220851 218684 4 5851890643 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_7 : entry false policyP400k16h16 16 16 218684 216418 4 5653881201 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_9 : entry false policyP400k16h16 16 16 216418 205679 4 5453871283 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_10 : entry false policyP400k16h16 16 16 205679 199110 4 5253824327 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_11 : entry false policyP400k16h16 16 16 199110 195279 4 5253795123 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_12 : entry false policyP400k16h16 16 16 195279 193652 4 5253777869 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_14 : entry false policyP400k16h16 16 16 193652 182845 4 5053770291 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_15 : entry false policyP400k16h16 16 16 182845 173680 4 4851720267 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_16 : entry false policyP400k16h16 16 16 173680 167543 4 4853676851 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_17 : entry false policyP400k16h16 16 16 167543 163189 4 4651646933 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_18 : entry false policyP400k16h16 16 16 163189 159408 4 4651625519 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_19 : entry false policyP400k16h16 16 16 159408 156667 4 4651606689 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_20 : entry false policyP400k16h16 16 16 156667 154334 4 4651592899 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_21 : entry false policyP400k16h16 16 16 154334 152165 4 4653581069 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_23 : entry false policyP400k16h16 16 16 152165 141439 4 4451569785 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_24 : entry false policyP400k16h16 16 16 141439 133263 4 4473513809 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_25 : entry false policyP400k16h16 16 16 133263 127302 5 4473469683 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_26 : entry false policyP400k16h16 16 16 127302 122332 5 4473436651 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_27 : entry false policyP400k16h16 16 16 122332 118430 5 4473408513 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_28 : entry false policyP400k16h16 16 16 118430 113282 4 13036559585928096 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_29 : entry false policyP400k16h16 16 16 113282 105725 4 12430577767916632 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_30 : entry false policyP400k16h16 16 16 105725 95368 4 11538604781898858 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_31 : entry false policyP400k16h16 16 16 95368 81623 4 10316642463872416 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_32 : entry false policyP400k16h16 16 16 81623 63489 4 8696693723832816 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_33 : entry false policyP400k16h16 16 16 63489 40694 4 6550763705770036 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_34 : entry false policyP400k16h16 16 16 40694 12538 4 3814855897663994 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_35 : entry false policyP400k16h16 16 16 12538 0 2 452894 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_27 : ChainAt false policyP400k16h16 16 16 122332 0 31250 :=
  ChainAt.cons partP400k16h16_27 (ChainAt.cons partP400k16h16_28 (ChainAt.cons partP400k16h16_29 (ChainAt.cons partP400k16h16_30 (ChainAt.cons partP400k16h16_31 (ChainAt.cons partP400k16h16_32 (ChainAt.cons partP400k16h16_33 (ChainAt.cons partP400k16h16_34 (ChainAt.endAt partP400k16h16_35))))))))

private theorem partP400k16h16_36 : entry false policyP400k16h16 16 16 152165 144003 4 4653551527 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_37 : entry false policyP400k16h16 16 16 144003 138478 4 4653506711 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_38 : entry false policyP400k16h16 16 16 138478 134249 4 4673475583 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_39 : entry false policyP400k16h16 16 16 134249 131659 4 4673451265 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_40 : entry false policyP400k16h16 16 16 131659 128821 4 4673436157 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_41 : entry false policyP400k16h16 16 16 128821 126681 4 4675419411 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_42 : entry false policyP400k16h16 16 16 126681 125446 5 4675406643 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_43 : entry false policyP400k16h16 16 16 125446 122853 5 4673399217 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_44 : entry false policyP400k16h16 16 16 122853 121138 5 4673383491 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_45 : entry false policyP400k16h16 16 16 121138 119875 5 4675372989 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_47 : entry false policyP400k16h16 16 16 119875 114752 4 12622438283786184 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_48 : entry false policyP400k16h16 16 16 114752 107504 4 12010456025772442 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_49 : entry false policyP400k16h16 16 16 107504 97800 4 11146481421751846 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_50 : entry false policyP400k16h16 16 16 97800 84448 4 9990515975721834 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_51 : entry false policyP400k16h16 16 16 84448 66902 4 8392564597674930 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_52 : entry false policyP400k16h16 16 16 66902 44979 4 6264630509599676 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_53 : entry false policyP400k16h16 16 16 44979 17076 4 3532716407468540 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_54 : entry false policyP400k16h16 16 16 17076 0 2 232190 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_55 : entry false policyP400k16h16 16 16 119875 115856 5 4675349135 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_56 : entry false policyP400k16h16 16 16 115856 110917 4 11722394257700910 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_57 : entry false policyP400k16h16 16 16 110917 104404 4 11130411351685758 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_58 : entry false policyP400k16h16 16 16 104404 95485 4 10348434129664570 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_59 : entry false policyP400k16h16 16 16 95485 83380 4 9276465781633006 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_60 : entry false policyP400k16h16 16 16 83380 67572 4 7812509611584352 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_61 : entry false policyP400k16h16 16 16 67572 47727 4 5878568463506876 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_62 : entry false policyP400k16h16 16 16 47727 22600 4 3390645149370922 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_63 : ChainAt false policyP400k16h16 16 16 22600 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 22600) < 46875)

private theorem chainP400k16h16_62 : ChainAt false policyP400k16h16 16 16 47727 46875 62500 :=
  ChainAt.cons partP400k16h16_62 (chainP400k16h16_63)

private theorem chainP400k16h16_46 : ChainAt false policyP400k16h16 16 16 119875 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP400k16h16_47 (ChainAt.cons partP400k16h16_48 (ChainAt.cons partP400k16h16_49 (ChainAt.cons partP400k16h16_50 (ChainAt.cons partP400k16h16_51 (ChainAt.cons partP400k16h16_52 (ChainAt.cons partP400k16h16_53 (ChainAt.endAt partP400k16h16_54)))))))) (ChainAt.cons partP400k16h16_55 (ChainAt.cons partP400k16h16_56 (ChainAt.cons partP400k16h16_57 (ChainAt.cons partP400k16h16_58 (ChainAt.cons partP400k16h16_59 (ChainAt.cons partP400k16h16_60 (ChainAt.cons partP400k16h16_61 (chainP400k16h16_62))))))))

private theorem chainP400k16h16_40 : ChainAt false policyP400k16h16 16 16 131659 31250 62500 :=
  ChainAt.cons partP400k16h16_40 (ChainAt.cons partP400k16h16_41 (ChainAt.cons partP400k16h16_42 (ChainAt.cons partP400k16h16_43 (ChainAt.cons partP400k16h16_44 (ChainAt.cons partP400k16h16_45 (chainP400k16h16_46))))))

private theorem chainP400k16h16_22 : ChainAt false policyP400k16h16 16 16 152165 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP400k16h16_23 (ChainAt.cons partP400k16h16_24 (ChainAt.cons partP400k16h16_25 (ChainAt.cons partP400k16h16_26 (chainP400k16h16_27))))) (ChainAt.cons partP400k16h16_36 (ChainAt.cons partP400k16h16_37 (ChainAt.cons partP400k16h16_38 (ChainAt.cons partP400k16h16_39 (chainP400k16h16_40)))))

private theorem partP400k16h16_64 : entry false policyP400k16h16 16 16 193652 181280 4 5253752059 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_65 : entry false policyP400k16h16 16 16 181280 172111 4 5053689437 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_66 : entry false policyP400k16h16 16 16 172111 164147 4 5053641507 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_67 : entry false policyP400k16h16 16 16 164147 157920 4 4851598401 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_68 : entry false policyP400k16h16 16 16 157920 153077 4 4853563961 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_69 : entry false policyP400k16h16 16 16 153077 149949 4 4853536587 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_70 : entry false policyP400k16h16 16 16 149949 146897 4 4853518621 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_71 : entry false policyP400k16h16 16 16 146897 145312 4 4853500861 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_72 : entry false policyP400k16h16 16 16 145312 144228 4 4853491547 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_74 : entry false policyP400k16h16 16 16 144228 138077 4 4853485141 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_75 : entry false policyP400k16h16 16 16 138077 132581 4 4873448213 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_76 : entry false policyP400k16h16 16 16 132581 127592 4 4673414097 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_77 : entry false policyP400k16h16 16 16 127592 123144 5 4673382511 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_78 : entry false policyP400k16h16 16 16 123144 119540 5 4873353861 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_79 : entry false policyP400k16h16 16 16 119540 117126 5 4673329775 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_80 : entry false policyP400k16h16 16 16 117126 115147 5 4673313505 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_81 : entry false policyP400k16h16 16 16 115147 113206 5 4875300199 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_82 : entry false policyP400k16h16 16 16 113206 111884 4 10682345163616402 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_83 : entry false policyP400k16h16 16 16 111884 109708 4 10524349713611892 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_84 : entry false policyP400k16h16 16 16 109708 106992 4 10264357225604326 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_85 : entry false policyP400k16h16 16 16 106992 103100 4 9940366643594628 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_86 : entry false policyP400k16h16 16 16 103100 98227 4 9476380225580204 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_87 : entry false policyP400k16h16 16 16 98227 91989 4 8892397363561188 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_88 : entry false policyP400k16h16 16 16 91989 83975 4 8144419533535094 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_89 : entry false policyP400k16h16 16 16 83975 73868 4 7180448409498172 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_90 : entry false policyP400k16h16 16 16 73868 61516 4 5958485479444694 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_91 : entry false policyP400k16h16 16 16 61516 46209 4 4456531841364408 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_92 : entry false policyP400k16h16 16 16 46209 25963 4 2246004492637192 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_93 : ChainAt false policyP400k16h16 16 16 25963 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 25963) < 62500)

private theorem chainP400k16h16_91 : ChainAt false policyP400k16h16 16 16 61516 62500 93750 :=
  ChainAt.cons partP400k16h16_91 (ChainAt.cons partP400k16h16_92 (chainP400k16h16_93))

private theorem chainP400k16h16_77 : ChainAt false policyP400k16h16 16 16 127592 62500 93750 :=
  ChainAt.cons partP400k16h16_77 (ChainAt.cons partP400k16h16_78 (ChainAt.cons partP400k16h16_79 (ChainAt.cons partP400k16h16_80 (ChainAt.cons partP400k16h16_81 (ChainAt.cons partP400k16h16_82 (ChainAt.cons partP400k16h16_83 (ChainAt.cons partP400k16h16_84 (ChainAt.cons partP400k16h16_85 (ChainAt.cons partP400k16h16_86 (ChainAt.cons partP400k16h16_87 (ChainAt.cons partP400k16h16_88 (ChainAt.cons partP400k16h16_89 (ChainAt.cons partP400k16h16_90 (chainP400k16h16_91))))))))))))))

private theorem partP400k16h16_94 : entry false policyP400k16h16 16 16 144228 135385 4 4873459437 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_95 : entry false policyP400k16h16 16 16 135385 127865 5 4873402079 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_96 : entry false policyP400k16h16 16 16 127865 122203 5 4873351063 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_97 : entry false policyP400k16h16 16 16 122203 118216 5 4875311111 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_98 : entry false policyP400k16h16 16 16 118216 114583 5 4875282093 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_99 : entry false policyP400k16h16 16 16 114583 112333 5 4875254961 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_100 : entry false policyP400k16h16 16 16 112333 109738 5 4875237801 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_101 : entry false policyP400k16h16 16 16 109738 107938 5 4875217653 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_102 : entry false policyP400k16h16 16 16 107938 105677 5 4875203439 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_103 : entry false policyP400k16h16 16 16 105677 104306 4 8964256653428110 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_104 : entry false policyP400k16h16 16 16 104306 102582 4 8798261363421820 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_105 : entry false policyP400k16h16 16 16 102582 100164 4 8590267303413746 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_106 : entry false policyP400k16h16 16 16 100164 97212 4 8298275667402090 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_107 : entry false policyP400k16h16 16 16 97212 93341 4 7940285925387300 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_108 : entry false policyP400k16h16 16 16 93341 88243 5 6978247625315538 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_109 : entry false policyP400k16h16 16 16 88243 81940 4 6854317441337978 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_110 : entry false policyP400k16h16 16 16 81940 74356 4 6088339911298460 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_111 : entry false policyP400k16h16 16 16 74356 64878 5 4864314117190848 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_112 : entry false policyP400k16h16 16 16 64878 52831 5 3800348197105408 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_113 : entry false policyP400k16h16 16 16 52831 33012 5 2528005056556210 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_114 : ChainAt false policyP400k16h16 16 16 33012 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 33012) < 93750)

private theorem chainP400k16h16_111 : ChainAt false policyP400k16h16 16 16 74356 93750 125000 :=
  ChainAt.cons partP400k16h16_111 (ChainAt.cons partP400k16h16_112 (ChainAt.cons partP400k16h16_113 (chainP400k16h16_114)))

private theorem chainP400k16h16_97 : ChainAt false policyP400k16h16 16 16 122203 93750 125000 :=
  ChainAt.cons partP400k16h16_97 (ChainAt.cons partP400k16h16_98 (ChainAt.cons partP400k16h16_99 (ChainAt.cons partP400k16h16_100 (ChainAt.cons partP400k16h16_101 (ChainAt.cons partP400k16h16_102 (ChainAt.cons partP400k16h16_103 (ChainAt.cons partP400k16h16_104 (ChainAt.cons partP400k16h16_105 (ChainAt.cons partP400k16h16_106 (ChainAt.cons partP400k16h16_107 (ChainAt.cons partP400k16h16_108 (ChainAt.cons partP400k16h16_109 (ChainAt.cons partP400k16h16_110 (chainP400k16h16_111))))))))))))))

private theorem chainP400k16h16_73 : ChainAt false policyP400k16h16 16 16 144228 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP400k16h16_74 (ChainAt.cons partP400k16h16_75 (ChainAt.cons partP400k16h16_76 (chainP400k16h16_77)))) (ChainAt.cons partP400k16h16_94 (ChainAt.cons partP400k16h16_95 (ChainAt.cons partP400k16h16_96 (chainP400k16h16_97))))

private theorem chainP400k16h16_13 : ChainAt false policyP400k16h16 16 16 193652 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP400k16h16_14 (ChainAt.cons partP400k16h16_15 (ChainAt.cons partP400k16h16_16 (ChainAt.cons partP400k16h16_17 (ChainAt.cons partP400k16h16_18 (ChainAt.cons partP400k16h16_19 (ChainAt.cons partP400k16h16_20 (ChainAt.cons partP400k16h16_21 (chainP400k16h16_22))))))))) (ChainAt.cons partP400k16h16_64 (ChainAt.cons partP400k16h16_65 (ChainAt.cons partP400k16h16_66 (ChainAt.cons partP400k16h16_67 (ChainAt.cons partP400k16h16_68 (ChainAt.cons partP400k16h16_69 (ChainAt.cons partP400k16h16_70 (ChainAt.cons partP400k16h16_71 (ChainAt.cons partP400k16h16_72 (chainP400k16h16_73))))))))))

private theorem partP400k16h16_115 : entry false policyP400k16h16 16 16 216418 202141 4 5655849741 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_116 : entry false policyP400k16h16 16 16 202141 194399 4 5453775959 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_117 : entry false policyP400k16h16 16 16 194399 188289 4 5453734525 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_118 : entry false policyP400k16h16 16 16 188289 183661 4 5253700783 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_119 : entry false policyP400k16h16 16 16 183661 178700 4 5253674847 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_120 : entry false policyP400k16h16 16 16 178700 176240 4 5253646507 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_121 : entry false policyP400k16h16 16 16 176240 173915 4 5253632237 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_122 : entry false policyP400k16h16 16 16 173915 172189 4 5053618413 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_123 : entry false policyP400k16h16 16 16 172189 171185 4 5053608209 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_124 : entry false policyP400k16h16 16 16 171185 169145 4 5053602239 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_126 : entry false policyP400k16h16 16 16 169145 160780 4 5053590023 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_127 : entry false policyP400k16h16 16 16 160780 154299 4 5053538717 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_128 : entry false policyP400k16h16 16 16 154299 149571 4 5053497505 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_129 : entry false policyP400k16h16 16 16 149571 143256 4 5053466551 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_130 : entry false policyP400k16h16 16 16 143256 137665 4 5053423925 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_131 : entry false policyP400k16h16 16 16 137665 133812 4 5073384859 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_132 : entry false policyP400k16h16 16 16 133812 130949 4 5075357113 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_133 : entry false policyP400k16h16 16 16 130949 128726 4 4873335831 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_134 : entry false policyP400k16h16 16 16 128726 127410 4 4873319173 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_135 : entry false policyP400k16h16 16 16 127410 126261 4 4873309189 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_136 : entry false policyP400k16h16 16 16 126261 124745 5 4875300393 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_138 : entry false policyP400k16h16 16 16 124745 119735 5 4875288671 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_139 : entry false policyP400k16h16 16 16 119735 115517 5 4875248947 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_140 : entry false policyP400k16h16 16 16 115517 112390 5 4875214219 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_141 : entry false policyP400k16h16 16 16 112390 109305 5 4875187637 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_142 : entry false policyP400k16h16 16 16 109305 106890 5 4875160643 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_143 : entry false policyP400k16h16 16 16 106890 105063 5 4875138933 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_144 : entry false policyP400k16h16 16 16 105063 103809 5 4875122145 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_146 : entry false policyP400k16h16 16 16 103809 100426 5 7614099859197800 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_147 : entry false policyP400k16h16 16 16 100426 95833 5 7232111163177048 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_148 : entry false policyP400k16h16 16 16 95833 89891 5 6712126611146798 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_149 : entry false policyP400k16h16 16 16 89891 82266 5 6038146779103382 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_150 : entry false policyP400k16h16 16 16 82266 72570 5 5170172965038226 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_151 : entry false policyP400k16h16 16 16 72570 60054 5 4058206774930602 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_152 : entry false policyP400k16h16 16 16 60054 37327 5 2714251518656658 125000 140625 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_153 : ChainAt false policyP400k16h16 16 16 37327 125000 140625 :=
  ChainAt.close (by decide +kernel : min 140625 (Maple.exteriorCost 37327) < 125000)

private theorem chainP400k16h16_147 : ChainAt false policyP400k16h16 16 16 100426 125000 140625 :=
  ChainAt.cons partP400k16h16_147 (ChainAt.cons partP400k16h16_148 (ChainAt.cons partP400k16h16_149 (ChainAt.cons partP400k16h16_150 (ChainAt.cons partP400k16h16_151 (ChainAt.cons partP400k16h16_152 (chainP400k16h16_153))))))

private theorem partP400k16h16_154 : entry false policyP400k16h16 16 16 103809 99957 5 4875075375 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_155 : entry false policyP400k16h16 16 16 99957 96362 5 6786056849080230 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_156 : entry false policyP400k16h16 16 16 96362 91647 5 6380068865052932 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_157 : entry false policyP400k16h16 16 16 91647 85513 5 5844084731013560 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_158 : entry false policyP400k16h16 16 16 85513 77583 5 5144105560954390 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_159 : entry false policyP400k16h16 16 16 77583 66983 5 4236132820856910 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_160 : entry false policyP400k16h16 16 16 66983 47248 5 3124170082613924 140625 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_161 : ChainAt false policyP400k16h16 16 16 47248 140625 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 47248) < 140625)

private theorem chainP400k16h16_155 : ChainAt false policyP400k16h16 16 16 99957 140625 156250 :=
  ChainAt.cons partP400k16h16_155 (ChainAt.cons partP400k16h16_156 (ChainAt.cons partP400k16h16_157 (ChainAt.cons partP400k16h16_158 (ChainAt.cons partP400k16h16_159 (ChainAt.cons partP400k16h16_160 (chainP400k16h16_161))))))

private theorem chainP400k16h16_145 : ChainAt false policyP400k16h16 16 16 103809 125000 156250 :=
  ChainAt.split (mid:=140625) (ChainAt.cons partP400k16h16_146 (chainP400k16h16_147)) (ChainAt.cons partP400k16h16_154 (chainP400k16h16_155))

private theorem partP400k16h16_162 : entry false policyP400k16h16 16 16 124745 118990 5 4875240841 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_163 : entry false policyP400k16h16 16 16 118990 114360 5 4875189265 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_164 : entry false policyP400k16h16 16 16 114360 110416 5 4875145429 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_165 : entry false policyP400k16h16 16 16 110416 107462 5 4875106157 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_166 : entry false policyP400k16h16 16 16 107462 104933 5 5075075603 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_167 : entry false policyP400k16h16 16 16 104933 102420 5 5075048237 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_168 : entry false policyP400k16h16 16 16 102420 100600 5 5075019983 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_169 : entry false policyP400k16h16 16 16 100600 98924 5 5074998783 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_170 : entry false policyP400k16h16 16 16 98924 97775 5 5094978675 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_172 : entry false policyP400k16h16 16 16 97775 94156 5 6146012292965564 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_173 : entry false policyP400k16h16 16 16 94156 89327 5 5734020582927456 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_174 : entry false policyP400k16h16 16 16 89327 82648 5 5184036788875306 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_175 : entry false policyP400k16h16 16 16 82648 73655 5 4420059420784840 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_176 : entry false policyP400k16h16 16 16 73655 56239 5 3500090538566206 156250 171875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_177 : ChainAt false policyP400k16h16 16 16 56239 156250 171875 :=
  ChainAt.close (by decide +kernel : min 171875 (Maple.exteriorCost 56239) < 156250)

private theorem partP400k16h16_178 : entry false policyP400k16h16 16 16 97775 93593 5 5094908431 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_179 : entry false policyP400k16h16 16 16 93593 88368 5 5274010548844588 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_180 : entry false policyP400k16h16 16 16 88368 81012 5 4678009356749726 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_181 : entry false policyP400k16h16 16 16 81012 66610 5 3934009546552746 171875 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_182 : ChainAt false policyP400k16h16 16 16 66610 171875 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 66610) < 171875)

private theorem chainP400k16h16_171 : ChainAt false policyP400k16h16 16 16 97775 156250 187500 :=
  ChainAt.split (mid:=171875) (ChainAt.cons partP400k16h16_172 (ChainAt.cons partP400k16h16_173 (ChainAt.cons partP400k16h16_174 (ChainAt.cons partP400k16h16_175 (ChainAt.cons partP400k16h16_176 (chainP400k16h16_177)))))) (ChainAt.cons partP400k16h16_178 (ChainAt.cons partP400k16h16_179 (ChainAt.cons partP400k16h16_180 (ChainAt.cons partP400k16h16_181 (chainP400k16h16_182)))))

private theorem chainP400k16h16_137 : ChainAt false policyP400k16h16 16 16 124745 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP400k16h16_138 (ChainAt.cons partP400k16h16_139 (ChainAt.cons partP400k16h16_140 (ChainAt.cons partP400k16h16_141 (ChainAt.cons partP400k16h16_142 (ChainAt.cons partP400k16h16_143 (ChainAt.cons partP400k16h16_144 (chainP400k16h16_145)))))))) (ChainAt.cons partP400k16h16_162 (ChainAt.cons partP400k16h16_163 (ChainAt.cons partP400k16h16_164 (ChainAt.cons partP400k16h16_165 (ChainAt.cons partP400k16h16_166 (ChainAt.cons partP400k16h16_167 (ChainAt.cons partP400k16h16_168 (ChainAt.cons partP400k16h16_169 (ChainAt.cons partP400k16h16_170 (chainP400k16h16_171))))))))))

private theorem chainP400k16h16_133 : ChainAt false policyP400k16h16 16 16 130949 125000 187500 :=
  ChainAt.cons partP400k16h16_133 (ChainAt.cons partP400k16h16_134 (ChainAt.cons partP400k16h16_135 (ChainAt.cons partP400k16h16_136 (chainP400k16h16_137))))

private theorem partP400k16h16_183 : entry false policyP400k16h16 16 16 169145 158791 4 5053545633 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_184 : entry false policyP400k16h16 16 16 158791 147764 4 5053471921 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_185 : entry false policyP400k16h16 16 16 147764 139429 4 5053387475 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_186 : entry false policyP400k16h16 16 16 139429 133242 4 5073318609 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_187 : entry false policyP400k16h16 16 16 133242 128617 4 5075263995 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_188 : entry false policyP400k16h16 16 16 128617 125233 5 5075220837 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_189 : entry false policyP400k16h16 16 16 125233 121919 5 5075187793 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_190 : entry false policyP400k16h16 16 16 121919 118795 5 5075154055 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_191 : entry false policyP400k16h16 16 16 118795 116362 5 5075120837 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_192 : entry false policyP400k16h16 16 16 116362 113461 5 5075093889 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_193 : entry false policyP400k16h16 16 16 113461 111163 5 5075060355 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_194 : entry false policyP400k16h16 16 16 111163 109388 5 5275032759 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_195 : entry false policyP400k16h16 16 16 109388 108086 5 5075010243 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_196 : entry false policyP400k16h16 16 16 108086 106113 5 5274993553 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_197 : entry false policyP400k16h16 16 16 106113 104281 5 5274967025 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_198 : entry false policyP400k16h16 16 16 104281 101240 5 5274941263 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_199 : entry false policyP400k16h16 16 16 101240 97952 5 5274895633 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_200 : entry false policyP400k16h16 16 16 97952 93900 5 5294841209 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_201 : entry false policyP400k16h16 16 16 93900 88420 5 5296763485 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_202 : entry false policyP400k16h16 16 16 88420 77473 5 4360008720619616 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_203 : ChainAt false policyP400k16h16 16 16 77473 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 77473) < 187500)

private theorem chainP400k16h16_190 : ChainAt false policyP400k16h16 16 16 121919 187500 250000 :=
  ChainAt.cons partP400k16h16_190 (ChainAt.cons partP400k16h16_191 (ChainAt.cons partP400k16h16_192 (ChainAt.cons partP400k16h16_193 (ChainAt.cons partP400k16h16_194 (ChainAt.cons partP400k16h16_195 (ChainAt.cons partP400k16h16_196 (ChainAt.cons partP400k16h16_197 (ChainAt.cons partP400k16h16_198 (ChainAt.cons partP400k16h16_199 (ChainAt.cons partP400k16h16_200 (ChainAt.cons partP400k16h16_201 (ChainAt.cons partP400k16h16_202 (chainP400k16h16_203)))))))))))))

private theorem chainP400k16h16_125 : ChainAt false policyP400k16h16 16 16 169145 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP400k16h16_126 (ChainAt.cons partP400k16h16_127 (ChainAt.cons partP400k16h16_128 (ChainAt.cons partP400k16h16_129 (ChainAt.cons partP400k16h16_130 (ChainAt.cons partP400k16h16_131 (ChainAt.cons partP400k16h16_132 (chainP400k16h16_133)))))))) (ChainAt.cons partP400k16h16_183 (ChainAt.cons partP400k16h16_184 (ChainAt.cons partP400k16h16_185 (ChainAt.cons partP400k16h16_186 (ChainAt.cons partP400k16h16_187 (ChainAt.cons partP400k16h16_188 (ChainAt.cons partP400k16h16_189 (chainP400k16h16_190))))))))

private theorem chainP400k16h16_119 : ChainAt false policyP400k16h16 16 16 183661 125000 250000 :=
  ChainAt.cons partP400k16h16_119 (ChainAt.cons partP400k16h16_120 (ChainAt.cons partP400k16h16_121 (ChainAt.cons partP400k16h16_122 (ChainAt.cons partP400k16h16_123 (ChainAt.cons partP400k16h16_124 (chainP400k16h16_125))))))

private theorem chainP400k16h16_8 : ChainAt false policyP400k16h16 16 16 216418 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP400k16h16_9 (ChainAt.cons partP400k16h16_10 (ChainAt.cons partP400k16h16_11 (ChainAt.cons partP400k16h16_12 (chainP400k16h16_13))))) (ChainAt.cons partP400k16h16_115 (ChainAt.cons partP400k16h16_116 (ChainAt.cons partP400k16h16_117 (ChainAt.cons partP400k16h16_118 (chainP400k16h16_119)))))

private theorem partP400k16h16_204 : entry false policyP400k16h16 16 16 254000 227435 4 1999 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_205 : entry false policyP400k16h16 16 16 227435 209343 4 6053885449 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_206 : entry false policyP400k16h16 16 16 209343 203469 4 5855775565 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_207 : entry false policyP400k16h16 16 16 203469 198353 4 5855737845 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_208 : entry false policyP400k16h16 16 16 198353 195560 4 5853704021 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_209 : entry false policyP400k16h16 16 16 195560 194539 4 5853685145 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_211 : entry false policyP400k16h16 16 16 194539 184039 5 5451677767 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_212 : entry false policyP400k16h16 16 16 184039 174454 4 5253603243 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_213 : entry false policyP400k16h16 16 16 174454 163912 4 5255530679 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_214 : entry false policyP400k16h16 16 16 163912 153821 4 5255444383 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_215 : entry false policyP400k16h16 16 16 153821 146457 4 5255353545 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_216 : entry false policyP400k16h16 16 16 146457 139522 4 5255280523 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_217 : entry false policyP400k16h16 16 16 139522 132132 5 5275204791 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_218 : entry false policyP400k16h16 16 16 132132 123689 5 5275113693 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_219 : entry false policyP400k16h16 16 16 123689 112962 5 5274988841 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_220 : entry false policyP400k16h16 16 16 112962 96681 5 5476750045 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_221 : ChainAt false policyP400k16h16 16 16 96681 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 96681) < 250000)

private theorem chainP400k16h16_215 : ChainAt false policyP400k16h16 16 16 153821 250000 375000 :=
  ChainAt.cons partP400k16h16_215 (ChainAt.cons partP400k16h16_216 (ChainAt.cons partP400k16h16_217 (ChainAt.cons partP400k16h16_218 (ChainAt.cons partP400k16h16_219 (ChainAt.cons partP400k16h16_220 (chainP400k16h16_221))))))

private theorem partP400k16h16_222 : entry false policyP400k16h16 16 16 194539 179603 5 1576661 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_223 : entry false policyP400k16h16 16 16 179603 158739 4 5255420671 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_224 : entry false policyP400k16h16 16 16 158739 139319 5 1074883 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_225 : ChainAt false policyP400k16h16 16 16 139319 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 139319) < 375000)

private theorem chainP400k16h16_210 : ChainAt false policyP400k16h16 16 16 194539 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP400k16h16_211 (ChainAt.cons partP400k16h16_212 (ChainAt.cons partP400k16h16_213 (ChainAt.cons partP400k16h16_214 (chainP400k16h16_215))))) (ChainAt.cons partP400k16h16_222 (ChainAt.cons partP400k16h16_223 (ChainAt.cons partP400k16h16_224 (chainP400k16h16_225))))

private theorem chainP400k16h16_1 : ChainAt false policyP400k16h16 16 16 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP400k16h16_2 (ChainAt.cons partP400k16h16_3 (ChainAt.cons partP400k16h16_4 (ChainAt.cons partP400k16h16_5 (ChainAt.cons partP400k16h16_6 (ChainAt.cons partP400k16h16_7 (chainP400k16h16_8))))))) (ChainAt.cons partP400k16h16_204 (ChainAt.cons partP400k16h16_205 (ChainAt.cons partP400k16h16_206 (ChainAt.cons partP400k16h16_207 (ChainAt.cons partP400k16h16_208 (ChainAt.cons partP400k16h16_209 (chainP400k16h16_210)))))))

private theorem partP400k16h16_226 : entry false policyP400k16h16 16 16 254000 231705 4 1999 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_227 : entry false policyP400k16h16 16 16 231705 203529 5 1846001 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k16h16_228 : entry false policyP400k16h16 16 16 203529 173578 5 1511425 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k16h16_229 : ChainAt false policyP400k16h16 16 16 173578 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 173578) < 500000)

private theorem chainP400k16h16_0 : ChainAt false policyP400k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainP400k16h16_1) (ChainAt.cons partP400k16h16_226 (ChainAt.cons partP400k16h16_227 (ChainAt.cons partP400k16h16_228 (chainP400k16h16_229))))

private theorem coverP400k16h16 : Covers false policyP400k16h16 16 16 :=
  chainP400k16h16_0

theorem rangeP400k16h16 : Section false 400 400 16 16 :=
  section_of (N:=400) (M:=400) (k:=16) (H:=16) (p:=13714) (u:=102285) (P:=31257) coverP400k16h16 tollP400k16h16 gainP400k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordForceCheck
