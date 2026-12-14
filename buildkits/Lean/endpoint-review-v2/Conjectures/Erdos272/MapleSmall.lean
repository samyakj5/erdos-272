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
def mapleSmallPolicy : Mid.Policy := ⟨740,899,8,5,20000,82200,false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem mapleSmallCover : HitCheck.Covers mapleSmallPolicy 2 7 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem mapleSmallToll : hitToll mapleSmallPolicy 7 := by
  unfold hitToll
  decide +kernel

theorem Second.maple_small {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 740 ≤ n) (hM : n ≤ 899) (hk : Y.card ≤ B.card) (hl : B.card*5 ≤ Y.card*8)
    (hs : 50*B.card ≤ 3*n) (hY : 2 ≤ Y.card) (hY' : Y.card ≤ 7) : F.card ≤ szabo n :=
  r.hit_tight (b₀:=mapleSmallPolicy) h (by omega) (by omega) hk hl ⟨2,7,hY,hY',mapleSmallCover⟩
    rfl (by decide) hn hM mapleSmallToll hY' hs (by decide) (.inl (by decide))
end WorstPoint
end
end Conjectures.Erdos272
