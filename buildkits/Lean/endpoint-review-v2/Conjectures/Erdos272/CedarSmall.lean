module

public import Conjectures.Erdos272.HitApply

/-! The smallest witness sizes use a single pair bound. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace WorstPoint
open ShortBound
def cedarSmallPolicy : Mid.Policy := ⟨900,999,8,5,20000,82200,false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cedarSmallCover : HitCheck.Covers cedarSmallPolicy 2 8 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cedarSmallToll : hitToll cedarSmallPolicy 8 := by
  unfold hitToll
  decide +kernel

theorem Second.cedar_small {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 900 ≤ n) (hM : n ≤ 999) (hk : Y.card ≤ B.card) (hl : B.card*5 ≤ Y.card*8)
    (hs : 50*B.card ≤ 3*n) (hY : 2 ≤ Y.card) (hY' : Y.card ≤ 8) : F.card ≤ szabo n :=
  r.hit_tight (b₀:=cedarSmallPolicy) h (by omega) (by omega) hk hl ⟨2,8,hY,hY',cedarSmallCover⟩
    rfl (by decide) hn hM cedarSmallToll hY' hs (by decide) (.inl (by decide))
end WorstPoint
end
end Conjectures.Erdos272
