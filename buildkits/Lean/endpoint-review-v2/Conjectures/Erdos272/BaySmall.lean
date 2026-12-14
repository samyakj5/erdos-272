module

public import Conjectures.Erdos272.BayTableMini7
public import Conjectures.Erdos272.BayTableMini6
public import Conjectures.Erdos272.BayTableMini8
public import Conjectures.Erdos272.BayTableMini9
public import Conjectures.Erdos272.WeldTableS450k9h10
public import Conjectures.Erdos272.WeldTableS450k6h8
public import Conjectures.Erdos272.WeldTableW450k9h9
public import Conjectures.Erdos272.WeldTableW450k6h7
public import Conjectures.Erdos272.WeldTableW450k8h8

/-! The short second witnesses at boards 450 to 499. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


open WorstPoint
open ShortBound.WeldCheck
open ShortBound.Bay

theorem WorstPoint.Second.bay_small {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 450 ≤ n) (hM : n ≤ 499) (hk : Y.card ≤ B.card)
    (hl : B.card ≤ 2*Y.card ∨ 10 ≤ Y.card ∨ (6 ≤ Y.card ∧ 23 ≤ B.card) ∨ (9 ≤ Y.card ∧ 21 ≤ B.card))
    (hs : B.card ≤ 36) (hY : 2 ≤ Y.card) (he : Y.card ≤ 9) : F.card ≤ szabo n := by
  by_cases hh : B.card ≤ 2*Y.card
  · have hs' : 10000*B.card ≤ 640*n := by omega
    by_cases he' : Y.card ≤ 5
    · exact r.weld_small h hn hM hk hh hs' hY he'
    rcases Gram.split h r (by omega) (by omega) with ha|ha
    · by_cases hl' : Y.card ≤ 7
      · exact rangeW450k6h7 h r ha hk hh hs' hn hM (by omega) hl'
      by_cases hl'' : Y.card ≤ 8
      · exact rangeW450k8h8 h r ha hk hh hs' hn hM (by omega) hl''
      exact rangeW450k9h9 h r ha hk hh hs' hn hM (by omega) he
    by_cases hl' : Y.card ≤ 8
    · exact rangeS450k6h8 h r ha hk hh hs' hn hM (by omega) hl'
    exact rangeS450k9h10 h r ha hk hh hs' hn hM (by omega) (by omega)
  by_cases h₆ : Y.card = 6
  · exact ShortBound.Bay.finish h r hn hM hk hs (by omega) (by omega) (by omega) (by omega) coverMini6
  by_cases h₇ : Y.card = 7
  · exact ShortBound.Bay.finish h r hn hM hk hs (by omega) (by omega) (by omega) (by omega) coverMini7
  by_cases h₈ : Y.card = 8
  · exact ShortBound.Bay.finish h r hn hM hk hs (by omega) (by omega) (by omega) (by omega) coverMini8
  exact ShortBound.Bay.finish h r hn hM hk hs (by omega) (by omega) (by omega) (by omega) coverMini9

end
end Conjectures.Erdos272
