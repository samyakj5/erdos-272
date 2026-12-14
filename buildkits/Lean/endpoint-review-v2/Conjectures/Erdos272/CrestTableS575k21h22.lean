module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 21 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k21h22 : Mid.Policy := ⟨575, 631, 8, 5, 13019, 104923, false⟩

private theorem gainS575k21h22 : WorstPoint.Gram.checkGain true 21 52962 575 57 = true := by
  decide +kernel

private theorem tollS575k21h22 : WorstPoint.crestToll policyS575k21h22 23 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k21h22_0 : entry true policyS575k21h22 21 22 254000 197050 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_1 : entry true policyS575k21h22 21 22 197050 192187 5 222882002004 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_2 : entry true policyS575k21h22 21 22 192187 188707 5 238853995928 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_3 : entry true policyS575k21h22 21 22 188707 186149 5 250347991474 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_4 : entry true policyS575k21h22 21 22 186149 184241 5 258831988140 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_5 : entry true policyS575k21h22 21 22 184241 180480 5 265179985622 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_6 : entry true policyS575k21h22 21 22 180480 177295 5 277741980568 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_7 : entry true policyS575k21h22 21 22 177295 174691 5 288431976198 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_8 : entry true policyS575k21h22 21 22 174691 172282 5 297205972558 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_9 : entry true policyS575k21h22 21 22 172282 170288 5 305353969138 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_10 : entry true policyS575k21h22 21 22 170288 168630 5 312119966268 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_11 : entry true policyS575k21h22 21 22 168630 167109 5 317759963852 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_12 : entry true policyS575k21h22 21 22 167109 165761 5 322945961614 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_13 : entry true policyS575k21h22 21 22 165761 164469 5 327551959612 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_14 : entry true policyS575k21h22 21 22 164469 163266 5 331973957674 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_15 : entry true policyS575k21h22 21 22 163266 162104 5 336099955856 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_16 : entry true policyS575k21h22 21 22 162104 161102 5 340091954086 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_17 : entry true policyS575k21h22 21 22 161102 160172 5 343539952550 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_18 : entry true policyS575k21h22 21 22 160172 159285 5 346745951114 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_19 : entry true policyS575k21h22 21 22 159285 158512 5 349805949736 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_20 : entry true policyS575k21h22 21 22 158512 157819 5 352475948528 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_21 : entry true policyS575k21h22 21 22 157819 157192 5 354873947440 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_22 : entry true policyS575k21h22 21 22 157192 156528 5 357043946450 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_23 : entry true policyS575k21h22 21 22 156528 155942 5 359345945400 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_24 : entry true policyS575k21h22 21 22 155942 155421 5 361377944466 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_25 : entry true policyS575k21h22 21 22 155421 154897 5 363185943634 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_26 : entry true policyS575k21h22 21 22 154897 154382 5 365007942796 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_27 : entry true policyS575k21h22 21 22 154382 153925 5 366797941966 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_28 : entry true policyS575k21h22 21 22 153925 153376 5 368387941228 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_29 : entry true policyS575k21h22 21 22 153376 152882 5 370299940338 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_30 : entry true policyS575k21h22 21 22 152882 152336 5 372021939536 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_31 : entry true policyS575k21h22 21 22 152336 151800 5 373925938644 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_32 : entry true policyS575k21h22 21 22 151800 151319 5 375795937766 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_33 : entry true policyS575k21h22 21 22 151319 150889 5 377477936976 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_34 : entry true policyS575k21h22 21 22 150889 150479 5 378979936266 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_35 : entry true policyS575k21h22 21 22 150479 150105 5 380413935588 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_36 : entry true policyS575k21h22 21 22 150105 149752 5 381723934968 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_37 : entry true policyS575k21h22 21 22 149752 149326 5 382959934382 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_38 : entry true policyS575k21h22 21 22 149326 148903 5 384451933670 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_39 : entry true policyS575k21h22 21 22 148903 148518 5 385935932964 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_40 : entry true policyS575k21h22 21 22 148518 148171 5 387285932316 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_41 : entry true policyS575k21h22 21 22 148171 147855 5 388505931734 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_42 : entry true policyS575k21h22 21 22 147855 147375 5 389615931202 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_43 : entry true policyS575k21h22 21 22 147375 146940 5 391301930390 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_44 : entry true policyS575k21h22 21 22 146940 146543 5 392831929652 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_45 : entry true policyS575k21h22 21 22 146543 146177 5 394229928976 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_46 : entry true policyS575k21h22 21 22 146177 145818 5 395517928352 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_47 : entry true policyS575k21h22 21 22 145818 145489 5 396781927736 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_48 : entry true policyS575k21h22 21 22 145489 145181 5 397941927172 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_49 : entry true policyS575k21h22 21 22 145181 144898 5 399029926644 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_50 : entry true policyS575k21h22 21 22 144898 144611 5 400027926156 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_51 : entry true policyS575k21h22 21 22 144611 144344 5 401039925660 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_52 : entry true policyS575k21h22 21 22 144344 144056 5 401983925198 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_53 : entry true policyS575k21h22 21 22 144056 143789 5 403001924700 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_54 : entry true policyS575k21h22 21 22 143789 143520 5 403945924236 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_55 : entry true policyS575k21h22 21 22 143520 143266 5 404895923766 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_56 : entry true policyS575k21h22 21 22 143266 143021 5 405795923324 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_57 : entry true policyS575k21h22 21 22 143021 142791 5 406661922896 0 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_59 : entry true policyS575k21h22 21 22 142791 125376 5 407475922492 0 172572 = true := by
  decide +kernel

private theorem partS575k21h22_60 : entry true policyS575k21h22 21 22 125376 110220 5 470009889858 0 172572 = true := by
  decide +kernel

private theorem partS575k21h22_61 : entry true policyS575k21h22 21 22 110220 88849 5 1331486 0 172572 = true := by
  decide +kernel

private theorem partS575k21h22_62 : entry true policyS575k21h22 21 22 88849 64516 5 1195812 0 172572 = true := by
  decide +kernel

private theorem partS575k21h22_63 : entry true policyS575k21h22 21 22 64516 34418 5 1019512 0 172572 = true := by
  decide +kernel

private theorem partS575k21h22_64 : entry true policyS575k21h22 21 22 34418 0 3 745594 0 172572 = true := by
  decide +kernel

private theorem partS575k21h22_65 : entry true policyS575k21h22 21 22 142791 130120 5 1360190 172572 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_66 : entry true policyS575k21h22 21 22 130120 114225 5 1254452 172572 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_67 : entry true policyS575k21h22 21 22 114225 92851 5 1101084 172572 1000000 = true := by
  decide +kernel

private theorem partS575k21h22_68 : entry true policyS575k21h22 21 22 92851 60811 5 822116 172572 1000000 = true := by
  decide +kernel

private theorem chainS575k21h22_69 : ChainAt true policyS575k21h22 21 22 60811 172572 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 60811) < 172572)

private theorem chainS575k21h22_58 : ChainAt true policyS575k21h22 21 22 142791 0 1000000 :=
  ChainAt.split (mid:=172572) (ChainAt.cons partS575k21h22_59 (ChainAt.cons partS575k21h22_60 (ChainAt.cons partS575k21h22_61 (ChainAt.cons partS575k21h22_62 (ChainAt.cons partS575k21h22_63 (ChainAt.endAt partS575k21h22_64)))))) (ChainAt.cons partS575k21h22_65 (ChainAt.cons partS575k21h22_66 (ChainAt.cons partS575k21h22_67 (ChainAt.cons partS575k21h22_68 (chainS575k21h22_69)))))

private theorem chainS575k21h22_55 : ChainAt true policyS575k21h22 21 22 143520 0 1000000 :=
  ChainAt.cons partS575k21h22_55 (ChainAt.cons partS575k21h22_56 (ChainAt.cons partS575k21h22_57 (chainS575k21h22_58)))

private theorem chainS575k21h22_41 : ChainAt true policyS575k21h22 21 22 148171 0 1000000 :=
  ChainAt.cons partS575k21h22_41 (ChainAt.cons partS575k21h22_42 (ChainAt.cons partS575k21h22_43 (ChainAt.cons partS575k21h22_44 (ChainAt.cons partS575k21h22_45 (ChainAt.cons partS575k21h22_46 (ChainAt.cons partS575k21h22_47 (ChainAt.cons partS575k21h22_48 (ChainAt.cons partS575k21h22_49 (ChainAt.cons partS575k21h22_50 (ChainAt.cons partS575k21h22_51 (ChainAt.cons partS575k21h22_52 (ChainAt.cons partS575k21h22_53 (ChainAt.cons partS575k21h22_54 (chainS575k21h22_55))))))))))))))

private theorem chainS575k21h22_27 : ChainAt true policyS575k21h22 21 22 154382 0 1000000 :=
  ChainAt.cons partS575k21h22_27 (ChainAt.cons partS575k21h22_28 (ChainAt.cons partS575k21h22_29 (ChainAt.cons partS575k21h22_30 (ChainAt.cons partS575k21h22_31 (ChainAt.cons partS575k21h22_32 (ChainAt.cons partS575k21h22_33 (ChainAt.cons partS575k21h22_34 (ChainAt.cons partS575k21h22_35 (ChainAt.cons partS575k21h22_36 (ChainAt.cons partS575k21h22_37 (ChainAt.cons partS575k21h22_38 (ChainAt.cons partS575k21h22_39 (ChainAt.cons partS575k21h22_40 (chainS575k21h22_41))))))))))))))

private theorem chainS575k21h22_13 : ChainAt true policyS575k21h22 21 22 165761 0 1000000 :=
  ChainAt.cons partS575k21h22_13 (ChainAt.cons partS575k21h22_14 (ChainAt.cons partS575k21h22_15 (ChainAt.cons partS575k21h22_16 (ChainAt.cons partS575k21h22_17 (ChainAt.cons partS575k21h22_18 (ChainAt.cons partS575k21h22_19 (ChainAt.cons partS575k21h22_20 (ChainAt.cons partS575k21h22_21 (ChainAt.cons partS575k21h22_22 (ChainAt.cons partS575k21h22_23 (ChainAt.cons partS575k21h22_24 (ChainAt.cons partS575k21h22_25 (ChainAt.cons partS575k21h22_26 (chainS575k21h22_27))))))))))))))

private theorem coverS575k21h22 : Covers true policyS575k21h22 21 22 :=
  ChainAt.cons partS575k21h22_0 (ChainAt.cons partS575k21h22_1 (ChainAt.cons partS575k21h22_2 (ChainAt.cons partS575k21h22_3 (ChainAt.cons partS575k21h22_4 (ChainAt.cons partS575k21h22_5 (ChainAt.cons partS575k21h22_6 (ChainAt.cons partS575k21h22_7 (ChainAt.cons partS575k21h22_8 (ChainAt.cons partS575k21h22_9 (ChainAt.cons partS575k21h22_10 (ChainAt.cons partS575k21h22_11 (ChainAt.cons partS575k21h22_12 (chainS575k21h22_13)))))))))))))

theorem rangeS575k21h22 : Section true 575 631 21 22 :=
  section_of (p:=13019) (u:=104923) (P:=52962) coverS575k21h22 tollS575k21h22 gainS575k21h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
