module

public import Conjectures.Erdos272.BreakwaterFinish
public import Conjectures.Erdos272.Shore
public import Conjectures.Erdos272.UpperLightL10
public import Conjectures.Erdos272.UpperLightL11
public import Conjectures.Erdos272.LowerLightL11
public import Conjectures.Erdos272.BaseLightL11
public import Conjectures.Erdos272.UpperLightL12
public import Conjectures.Erdos272.LowerLightL12
public import Conjectures.Erdos272.UpperLightL13
public import Conjectures.Erdos272.LowerLightL13
public import Conjectures.Erdos272.UpperLightL14
public import Conjectures.Erdos272.LowerLightL14
public import Conjectures.Erdos272.UpperLightL15

/-! Complete the medium witness range on 300 through 368 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint

theorem Second.breakwater
    {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hM : n ≤ 368) (hk : Y.card ≤ B.card)
    (hy : 10 ≤ Y.card) (hu : Y.card ≤ 15)
    (hh : B.card ≤ 45) (h₁₄ : 14 ≤ Y.card → B.card ≤ 43) : F.card ≤ szabo n :=
  Second.breakwater_of
    ShortBound.BayLightRange.upperL10
    ShortBound.BayLightRange.upperL11
    ShortBound.GulfLightRange.lowerL11
    ShortBound.SealLightRange.baseL11
    ShortBound.BayLightRange.upperL12
    ShortBound.GulfLightRange.lowerL12
    ShortBound.BayLightRange.upperL13
    ShortBound.GulfLightRange.lowerL13
    ShortBound.BayLightRange.upperL14
    ShortBound.GulfLightRange.lowerL14
    ShortBound.BayLightRange.upperL15
    ShortBound.ShoalCheck.shoreS10
    ShortBound.ShoalCheck.shoreS11
    ShortBound.ShoalCheck.shoreS12
    ShortBound.ShoalCheck.shoreS13
    ShortBound.ShoalCheck.shoreS14
    ShortBound.ShoalCheck.shoreS15
    h r hn hM hk hy hu hh h₁₄ (r.shore h hn hM hk hy hu hh h₁₄)

end WorstPoint

end
end Conjectures.Erdos272
