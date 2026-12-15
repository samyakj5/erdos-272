module

public import LeanNext.StarRangeLowTrees40
public import LeanNext.StarRangeLowTrees53
public import LeanNext.FixedWeightedLow
public import LeanNext.StarSeventyTwo
public import LeanNext.StarHundred
public import LeanNext.StarUniform

/-!
Coverage of the second minimum two. The boards from 40 to 52 use
weight 112, then weight 105 suffices through 99. In the range through
71 we must include an allowance for the blocked divisors.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarForty
noncomputable section

variable {n : ℕ}

theorem first (hl : 40 ≤ n) (hu : n ≤ 52) : MiddleBridge.PairCase n :=
  StarWeightedRange.pairCase StarRangeLowTrees40.certified StarRangeLowTrees40.bare_mono
    (StarWeightedRange.funded (S := StarRangeLowTrees40.sheet)
      (fun _ _ _ _ dom => FixedWeightedLow.bound hl hu dom (by decide) (by decide)))
    hl hu (by omega) (by omega) StarRangeLowTrees40.checked

theorem second (hl : 53 ≤ n) (hu : n ≤ 71) : MiddleBridge.PairCase n :=
  StarResidual.pairCase StarRangeLowTrees53.certified
    (StarResidualFees.funded (S := StarRangeLowTrees53.sheet)
      (fun _ _ _ _ dom => FixedResidualLow.bound (by omega) hu dom (by decide)))
    hl hu (by omega) (by omega) StarRangeLowTrees53.checked

theorem pairs (hl : 40 ≤ n) (hu : n ≤ 299) : MiddleBridge.PairCase n := by
  intro G x v D Z w r hv hz cap
  by_cases h : n ≤ 52
  · exact first hl h w r hv hz cap
  by_cases h' : n ≤ 71
  · exact second (by omega) h' w r hv hz cap
  by_cases h'' : n ≤ 99
  · exact StarSeventyTwo.pairs (by omega) h'' w r hv hz cap
  by_cases h''' : n ≤ 175
  · exact StarHundred.bound (by omega) h''' w r hv hz cap
  exact StarUniform.pairCase (by omega) hu w r hv hz cap

end
end Conjectures.Erdos272.Middle.StarForty
