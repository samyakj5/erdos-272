module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 413 to 424, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL413k12h12 : Mid.Policy := ⟨413, 424, 39, 12, 11084, 99076, false⟩

private theorem gainL413k12h12 : WorstPoint.Gram.checkGain true 11 23627 413 12 = true := by
  decide +kernel

private theorem tollL413k12h12 : WorstPoint.crestToll policyL413k12h12 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL413k12h12_1 : entry false policyL413k12h12 12 12 254000 247054 2 1999 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_3 : entry false policyL413k12h12 12 12 247054 233570 2 1993183 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_4 : entry false policyL413k12h12 12 12 233570 228026 2 1938165 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_5 : entry false policyL413k12h12 12 12 228026 225935 2 1915085 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_7 : entry false policyL413k12h12 12 12 225935 212361 2 4849911155 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_8 : entry false policyL413k12h12 12 12 212361 200305 2 4849853155 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_9 : entry false policyL413k12h12 12 12 200305 187742 2 4849800067 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_10 : entry false policyL413k12h12 12 12 187742 179493 2 4649742819 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_11 : entry false policyL413k12h12 12 12 179493 172095 2 4649704315 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_12 : entry false policyL413k12h12 12 12 172095 165934 2 4449668823 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_13 : entry false policyL413k12h12 12 12 165934 162175 2 4449638849 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_14 : entry false policyL413k12h12 12 12 162175 159578 2 4449620289 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_15 : entry false policyL413k12h12 12 12 159578 156226 2 4249607139 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_16 : entry false policyL413k12h12 12 12 156226 153695 2 4249590267 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_17 : entry false policyL413k12h12 12 12 153695 151113 2 4249577409 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_19 : entry false policyL413k12h12 12 12 151113 139367 3 4049563981 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_20 : entry false policyL413k12h12 12 12 139367 129223 3 4049502325 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_21 : entry false policyL413k12h12 12 12 129223 119550 3 3849446755 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_22 : entry false policyL413k12h12 12 12 119550 107303 3 4051392093 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_23 : entry false policyL413k12h12 12 12 107303 95138 3 4051319337 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_24 : entry false policyL413k12h12 12 12 95138 84775 3 4051242829 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_25 : entry false policyL413k12h12 12 12 84775 76580 3 4071173717 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_26 : entry false policyL413k12h12 12 12 76580 70419 3 3871115795 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_27 : entry false policyL413k12h12 12 12 70419 66381 3 3871070335 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_28 : entry false policyL413k12h12 12 12 66381 63430 4 3871039453 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_29 : entry false policyL413k12h12 12 12 63430 60900 4 3871016285 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_30 : entry false policyL413k12h12 12 12 60900 58285 4 3870995989 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_31 : entry false policyL413k12h12 12 12 58285 56267 4 3870974563 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_32 : entry false policyL413k12h12 12 12 56267 54417 4 3870957699 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_33 : entry false policyL413k12h12 12 12 54417 52752 4 3870941971 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_34 : entry false policyL413k12h12 12 12 52752 51333 4 3870927585 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_35 : entry false policyL413k12h12 12 12 51333 50080 4 3870915143 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_37 : entry false policyL413k12h12 12 12 50080 43536 4 3872904017 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_38 : entry false policyL413k12h12 12 12 43536 37951 4 3872843485 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_39 : entry false policyL413k12h12 12 12 37951 33035 4 3892788135 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_40 : entry false policyL413k12h12 12 12 33035 28981 4 3892735915 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_41 : entry false policyL413k12h12 12 12 28981 25415 4 3692689647 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_42 : entry false policyL413k12h12 12 12 25415 22089 4 3692646377 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_43 : entry false policyL413k12h12 12 12 22089 19686 4 3692603189 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_44 : entry false policyL413k12h12 12 12 19686 17925 4 3692569921 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_45 : entry false policyL413k12h12 12 12 17925 16684 4 3692544231 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_46 : entry false policyL413k12h12 12 12 16684 13398 3 1354002708523022 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_47 : entry false policyL413k12h12 12 12 13398 2753 3 680001360468680 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_48 : entry false policyL413k12h12 12 12 2753 0 2 214878 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k12h12_41 : ChainAt false policyL413k12h12 12 12 28981 0 31250 :=
  ChainAt.cons partL413k12h12_41 (ChainAt.cons partL413k12h12_42 (ChainAt.cons partL413k12h12_43 (ChainAt.cons partL413k12h12_44 (ChainAt.cons partL413k12h12_45 (ChainAt.cons partL413k12h12_46 (ChainAt.cons partL413k12h12_47 (ChainAt.endAt partL413k12h12_48)))))))

private theorem partL413k12h12_49 : entry false policyL413k12h12 12 12 50080 43740 4 4072816683 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_50 : entry false policyL413k12h12 12 12 43740 38053 4 4072745181 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_51 : entry false policyL413k12h12 12 12 38053 33147 4 4092673885 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_52 : entry false policyL413k12h12 12 12 33147 28751 4 4094604755 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_53 : entry false policyL413k12h12 12 12 28751 24882 4 4094534113 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_54 : entry false policyL413k12h12 12 12 24882 19708 4 4094461491 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_55 : entry false policyL413k12h12 12 12 19708 7653 3 704001408331330 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k12h12_56 : ChainAt false policyL413k12h12 12 12 7653 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 7653) < 31250)

private theorem chainL413k12h12_53 : ChainAt false policyL413k12h12 12 12 28751 31250 62500 :=
  ChainAt.cons partL413k12h12_53 (ChainAt.cons partL413k12h12_54 (ChainAt.cons partL413k12h12_55 (chainL413k12h12_56)))

private theorem chainL413k12h12_36 : ChainAt false policyL413k12h12 12 12 50080 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL413k12h12_37 (ChainAt.cons partL413k12h12_38 (ChainAt.cons partL413k12h12_39 (ChainAt.cons partL413k12h12_40 (chainL413k12h12_41))))) (ChainAt.cons partL413k12h12_49 (ChainAt.cons partL413k12h12_50 (ChainAt.cons partL413k12h12_51 (ChainAt.cons partL413k12h12_52 (chainL413k12h12_53)))))

private theorem chainL413k12h12_27 : ChainAt false policyL413k12h12 12 12 70419 0 62500 :=
  ChainAt.cons partL413k12h12_27 (ChainAt.cons partL413k12h12_28 (ChainAt.cons partL413k12h12_29 (ChainAt.cons partL413k12h12_30 (ChainAt.cons partL413k12h12_31 (ChainAt.cons partL413k12h12_32 (ChainAt.cons partL413k12h12_33 (ChainAt.cons partL413k12h12_34 (ChainAt.cons partL413k12h12_35 (chainL413k12h12_36)))))))))

private theorem partL413k12h12_57 : entry false policyL413k12h12 12 12 151113 137699 3 4249524729 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_58 : entry false policyL413k12h12 12 12 137699 122029 3 4249445283 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_59 : entry false policyL413k12h12 12 12 122029 106479 3 4251345899 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_60 : entry false policyL413k12h12 12 12 106479 92853 3 4251238467 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_61 : entry false policyL413k12h12 12 12 92853 82184 3 4251134889 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_62 : entry false policyL413k12h12 12 12 82184 74430 3 4271045627 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_63 : entry false policyL413k12h12 12 12 74430 68928 3 4270974811 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_64 : entry false policyL413k12h12 12 12 68928 64392 4 4272920705 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_65 : entry false policyL413k12h12 12 12 64392 60083 4 4472873323 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_66 : entry false policyL413k12h12 12 12 60083 55604 4 4472825091 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_67 : entry false policyL413k12h12 12 12 55604 50423 4 4472771097 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_68 : entry false policyL413k12h12 12 12 50423 44017 4 4472702271 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_69 : entry false policyL413k12h12 12 12 44017 35394 4 4474603407 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_70 : entry false policyL413k12h12 12 12 35394 23074 4 4294420529 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k12h12_71 : ChainAt false policyL413k12h12 12 12 23074 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 23074) < 62500)

private theorem chainL413k12h12_65 : ChainAt false policyL413k12h12 12 12 64392 62500 125000 :=
  ChainAt.cons partL413k12h12_65 (ChainAt.cons partL413k12h12_66 (ChainAt.cons partL413k12h12_67 (ChainAt.cons partL413k12h12_68 (ChainAt.cons partL413k12h12_69 (ChainAt.cons partL413k12h12_70 (chainL413k12h12_71))))))

private theorem chainL413k12h12_18 : ChainAt false policyL413k12h12 12 12 151113 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL413k12h12_19 (ChainAt.cons partL413k12h12_20 (ChainAt.cons partL413k12h12_21 (ChainAt.cons partL413k12h12_22 (ChainAt.cons partL413k12h12_23 (ChainAt.cons partL413k12h12_24 (ChainAt.cons partL413k12h12_25 (ChainAt.cons partL413k12h12_26 (chainL413k12h12_27))))))))) (ChainAt.cons partL413k12h12_57 (ChainAt.cons partL413k12h12_58 (ChainAt.cons partL413k12h12_59 (ChainAt.cons partL413k12h12_60 (ChainAt.cons partL413k12h12_61 (ChainAt.cons partL413k12h12_62 (ChainAt.cons partL413k12h12_63 (ChainAt.cons partL413k12h12_64 (chainL413k12h12_65)))))))))

private theorem chainL413k12h12_13 : ChainAt false policyL413k12h12 12 12 165934 0 125000 :=
  ChainAt.cons partL413k12h12_13 (ChainAt.cons partL413k12h12_14 (ChainAt.cons partL413k12h12_15 (ChainAt.cons partL413k12h12_16 (ChainAt.cons partL413k12h12_17 (chainL413k12h12_18)))))

private theorem partL413k12h12_72 : entry false policyL413k12h12 12 12 225935 212783 2 4849896145 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_73 : entry false policyL413k12h12 12 12 212783 201559 2 4849830527 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_74 : entry false policyL413k12h12 12 12 201559 188462 2 4849772279 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_75 : entry false policyL413k12h12 12 12 188462 180094 2 4849701339 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_76 : entry false policyL413k12h12 12 12 180094 171152 2 4649653925 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_77 : entry false policyL413k12h12 12 12 171152 164985 2 4449601439 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_78 : entry false policyL413k12h12 12 12 164985 158752 3 4449564157 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_79 : entry false policyL413k12h12 12 12 158752 153312 3 4449525361 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_80 : entry false policyL413k12h12 12 12 153312 146214 3 4449490503 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_81 : entry false policyL413k12h12 12 12 146214 135107 3 4451443481 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_82 : entry false policyL413k12h12 12 12 135107 124105 3 4451365893 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_83 : entry false policyL413k12h12 12 12 124105 113039 3 4451283259 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_84 : entry false policyL413k12h12 12 12 113039 104122 3 4651192993 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_85 : entry false policyL413k12h12 12 12 104122 95443 3 4651113145 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_86 : entry false policyL413k12h12 12 12 95443 86780 3 4653027501 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_87 : entry false policyL413k12h12 12 12 86780 77964 3 4652931205 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_88 : entry false policyL413k12h12 12 12 77964 67424 4 4672816383 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_89 : entry false policyL413k12h12 12 12 67424 51332 4 4874635753 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k12h12_90 : ChainAt false policyL413k12h12 12 12 51332 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 51332) < 125000)

private theorem chainL413k12h12_78 : ChainAt false policyL413k12h12 12 12 164985 125000 250000 :=
  ChainAt.cons partL413k12h12_78 (ChainAt.cons partL413k12h12_79 (ChainAt.cons partL413k12h12_80 (ChainAt.cons partL413k12h12_81 (ChainAt.cons partL413k12h12_82 (ChainAt.cons partL413k12h12_83 (ChainAt.cons partL413k12h12_84 (ChainAt.cons partL413k12h12_85 (ChainAt.cons partL413k12h12_86 (ChainAt.cons partL413k12h12_87 (ChainAt.cons partL413k12h12_88 (ChainAt.cons partL413k12h12_89 (chainL413k12h12_90))))))))))))

private theorem chainL413k12h12_6 : ChainAt false policyL413k12h12 12 12 225935 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL413k12h12_7 (ChainAt.cons partL413k12h12_8 (ChainAt.cons partL413k12h12_9 (ChainAt.cons partL413k12h12_10 (ChainAt.cons partL413k12h12_11 (ChainAt.cons partL413k12h12_12 (chainL413k12h12_13))))))) (ChainAt.cons partL413k12h12_72 (ChainAt.cons partL413k12h12_73 (ChainAt.cons partL413k12h12_74 (ChainAt.cons partL413k12h12_75 (ChainAt.cons partL413k12h12_76 (ChainAt.cons partL413k12h12_77 (chainL413k12h12_78)))))))

private theorem partL413k12h12_91 : entry false policyL413k12h12 12 12 247054 221847 2 1989207 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_92 : entry false policyL413k12h12 12 12 221847 215856 3 1846475 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_93 : entry false policyL413k12h12 12 12 215856 212835 3 1810259 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_95 : entry false policyL413k12h12 12 12 212835 200542 3 4849796457 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_96 : entry false policyL413k12h12 12 12 200542 188183 3 4849717605 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_97 : entry false policyL413k12h12 12 12 188183 177387 3 4849632761 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_98 : entry false policyL413k12h12 12 12 177387 161440 3 4649552815 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_99 : entry false policyL413k12h12 12 12 161440 142913 3 4651422363 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_100 : entry false policyL413k12h12 12 12 142913 122150 3 4651242187 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_101 : entry false policyL413k12h12 12 12 122150 96488 3 4850961959 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k12h12_102 : ChainAt false policyL413k12h12 12 12 96488 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 96488) < 250000)

private theorem chainL413k12h12_101 : ChainAt false policyL413k12h12 12 12 122150 250000 375000 :=
  ChainAt.cons partL413k12h12_101 (chainL413k12h12_102)

private theorem partL413k12h12_103 : entry false policyL413k12h12 12 12 212835 194685 3 1738801 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_104 : entry false policyL413k12h12 12 12 194685 171950 3 4851582931 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_105 : entry false policyL413k12h12 12 12 171950 152673 3 1315091 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_106 : entry false policyL413k12h12 12 12 152673 117985 3 827583 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k12h12_107 : ChainAt false policyL413k12h12 12 12 117985 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 117985) < 375000)

private theorem chainL413k12h12_94 : ChainAt false policyL413k12h12 12 12 212835 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL413k12h12_95 (ChainAt.cons partL413k12h12_96 (ChainAt.cons partL413k12h12_97 (ChainAt.cons partL413k12h12_98 (ChainAt.cons partL413k12h12_99 (ChainAt.cons partL413k12h12_100 (chainL413k12h12_101))))))) (ChainAt.cons partL413k12h12_103 (ChainAt.cons partL413k12h12_104 (ChainAt.cons partL413k12h12_105 (ChainAt.cons partL413k12h12_106 (chainL413k12h12_107)))))

private theorem chainL413k12h12_2 : ChainAt false policyL413k12h12 12 12 247054 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL413k12h12_3 (ChainAt.cons partL413k12h12_4 (ChainAt.cons partL413k12h12_5 (chainL413k12h12_6)))) (ChainAt.cons partL413k12h12_91 (ChainAt.cons partL413k12h12_92 (ChainAt.cons partL413k12h12_93 (chainL413k12h12_94))))

private theorem partL413k12h12_108 : entry false policyL413k12h12 12 12 254000 226793 2 1999 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_109 : entry false policyL413k12h12 12 12 226793 198015 3 1797901 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k12h12_110 : entry false policyL413k12h12 12 12 198015 166279 3 1415173 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k12h12_111 : ChainAt false policyL413k12h12 12 12 166279 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166279) < 500000)

private theorem chainL413k12h12_0 : ChainAt false policyL413k12h12 12 12 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL413k12h12_1 (chainL413k12h12_2)) (ChainAt.cons partL413k12h12_108 (ChainAt.cons partL413k12h12_109 (ChainAt.cons partL413k12h12_110 (chainL413k12h12_111))))

private theorem coverL413k12h12 : Covers false policyL413k12h12 12 12 :=
  chainL413k12h12_0

theorem rangeL413k12h12 : Section 413 424 12 12 :=
  section_of (N:=413) (M:=424) (k:=12) (H:=12) (p:=11084) (u:=99076) (P:=23627) coverL413k12h12 tollL413k12h12 gainL413k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
