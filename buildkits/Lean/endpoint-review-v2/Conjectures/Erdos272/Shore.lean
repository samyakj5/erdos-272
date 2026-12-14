module

public import Conjectures.Erdos272.ShoreFinish
public import Conjectures.Erdos272.ShoreR10
public import Conjectures.Erdos272.ShoreR11
public import Conjectures.Erdos272.ShoreR12
public import Conjectures.Erdos272.ShoreR13
public import Conjectures.Erdos272.ShoreR14
public import Conjectures.Erdos272.ShoreR15
public import Conjectures.Erdos272.ShoreD10
public import Conjectures.Erdos272.ShoreD11
public import Conjectures.Erdos272.ShoreD12
public import Conjectures.Erdos272.ShoreD13
public import Conjectures.Erdos272.ShoreD14
public import Conjectures.Erdos272.ShoreD15
public import Conjectures.Erdos272.ShoreS10
public import Conjectures.Erdos272.ShoreS11
public import Conjectures.Erdos272.ShoreS12
public import Conjectures.Erdos272.ShoreS13
public import Conjectures.Erdos272.ShoreS14
public import Conjectures.Erdos272.ShoreS15

/-! Small-witness reduction for boards of size 300 to 368. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint

theorem Second.shore
    {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hM : n ≤ 368) (hk : Y.card ≤ B.card)
    (hy : 10 ≤ Y.card) (hu : Y.card ≤ 15)
    (hh : B.card ≤ 45) (h₁₄ : 14 ≤ Y.card → B.card ≤ 43) :
    F.card ≤ szabo n ∨ (Gram.Case false F n Y.card ∧ Y.card ≤ 15 ∧
      (Dawn.lower F Y.card).card ≤ Y.card ∧ ¬Dawn.FarPair F Y.card) :=
  Second.shore_of
    ShortBound.CanalCheck.shoreR10
    ShortBound.CanalCheck.shoreR11
    ShortBound.CanalCheck.shoreR12
    ShortBound.CanalCheck.shoreR13
    ShortBound.CanalCheck.shoreR14
    ShortBound.CanalCheck.shoreR15
    ShortBound.CanalCheck.shoreD10
    ShortBound.CanalCheck.shoreD11
    ShortBound.CanalCheck.shoreD12
    ShortBound.CanalCheck.shoreD13
    ShortBound.CanalCheck.shoreD14
    ShortBound.CanalCheck.shoreD15
    ShortBound.ShoalCheck.shoreS10
    ShortBound.ShoalCheck.shoreS11
    ShortBound.ShoalCheck.shoreS12
    ShortBound.ShoalCheck.shoreS13
    ShortBound.ShoalCheck.shoreS14
    ShortBound.ShoalCheck.shoreS15
    h r hn hM hk hy hu hh h₁₄

end WorstPoint

end
end Conjectures.Erdos272
