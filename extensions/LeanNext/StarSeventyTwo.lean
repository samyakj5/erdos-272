module

public import LeanNext.StarRangeLowTrees
public import LeanNext.StarRangeLowTrees72
public import LeanNext.FixedBlockedLow

/-!
The two coarse interval subdivisions use the same charge for blocked
steps. The second sheet additionally splits small rectangles at width 40.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarSeventyTwo
noncomputable section

theorem pairs {n : ℕ} (hl : 72 ≤ n) (hu : n ≤ 99) : MiddleBridge.PairCase n := by
  have debt : StarRangeLow.NoDebt n 105 :=
    fun _ _ _ _ dom => FixedBlockedLow.bound hl hu dom le_rfl
  intro G x v D Z w r hv hz cap
  by_cases h : 84 ≤ n
  · exact StarRangeLow.pairCase (StarLowSheet.certified (u := 105) (by decide))
      debt h hu (by omega) hu StarRangeLowTrees.checked w r hv hz cap
  · exact StarRangeLow.pairCase (StarLowSheet40.certified (u := 105) (by decide))
      debt hl (show n ≤ 83 by omega) (by omega) hu StarRangeLowTrees72.checked w r hv hz cap

end
end Conjectures.Erdos272.Middle.StarSeventyTwo
