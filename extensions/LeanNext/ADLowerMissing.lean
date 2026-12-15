module

public import LeanNext.ADLongGap

/-! The nine longest ordinary lengths account for 45 endpoint cells. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerMissing
open Finset WorstPoint
open scoped Classical
noncomputable section

variable {F : Family} {W : Block} {n k : ℕ} {c : ℤ}

theorem long (w : Witness F n c W) (hn : 80 ≤ n) (_hu : n ≤ 93)
    (hk : 4 ≤ k) (top : k ≤ 20) (miss : ∀ S ∈ ordinary F, S.card + 8 < n) :
    (regular F).card + 45 ≤ (smallProgressions F k).card + ADNine.longCost n k := by
  have absent (S : Block) (hs : S ∈ longProgressions F k 1) : S.card ≤ n-9 := by
    have := miss S (mem_filter.mp hs).1
    omega
  have h := ADLongGap.tri w (by omega : 2 ≤ k) (by omega) 9 (by omega) absent
  rwa [show (9+1:ℕ).choose 2 = 45 by decide] at h

end
end Conjectures.Erdos272.Middle.ADLowerMissing
