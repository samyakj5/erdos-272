module

public import Conjectures.Erdos272.RidgeSmall
public import Conjectures.Erdos272.RidgeTableS500k9h10
public import Conjectures.Erdos272.RidgeTableW500k9h9
public import Conjectures.Erdos272.RidgeTableW500k7h8
public import Conjectures.Erdos272.RidgeTableS500k7h8

/-! The smallest second witnesses at ratio up to two. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


open WorstPoint
open ShortBound.RidgeCheck

theorem WorstPoint.Second.pond_small {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 500 ≤ n) (hM : n ≤ 574) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card)
    (hY : 2 ≤ Y.card) (he : Y.card ≤ 9) : F.card ≤ szabo n := by
  have hs : 10000*B.card ≤ 640*n := by omega
  by_cases he' : Y.card ≤ 6
  · exact r.ridge_small h hn hM hk hl hs hY he'
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · by_cases hl' : Y.card ≤ 8
    · exact rangeW500k7h8 h r ha hk hl hs hn hM (by omega) hl'
    exact rangeW500k9h9 h r ha hk hl hs hn hM (by omega) he
  by_cases hl' : Y.card ≤ 8
  · exact rangeS500k7h8 h r ha hk hl hs hn hM (by omega) hl'
  exact rangeS500k9h10 h r ha hk hl hs hn hM (by omega) (by omega)

end
end Conjectures.Erdos272
