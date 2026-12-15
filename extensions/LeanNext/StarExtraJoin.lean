module

public import LeanNext.StarForty
public import LeanNext.FixedWeightedExtra
public import LeanNext.StarExtraTrees22
public import LeanNext.StarExtraTrees24
public import LeanNext.StarExtraTrees34

/-!
paper/tex/pairs.tex, Proposition pairs-pre, second minimum two.
Below forty, every deferred leaf is checked on all blocker lists at
the actual common span. The first two ranges may also use the exact
through reach and the three left-arm exceptions. Larger boards use
the results assembled in StarForty.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExtraJoin
noncomputable section

variable {n : ℕ}

private theorem fees (hl : 22 ≤ n) (hu : n ≤ 39) :
    StarWeightedRange.Funded StarRangeLowTrees40.sheet (StarWeightedRange.allowance 112) n :=
  StarWeightedRange.funded (S := StarRangeLowTrees40.sheet)
    (fun _ _ _ _ dom => FixedWeightedExtra.bound hl hu dom)

private theorem width (hu : n ≤ 39) : n-1 ≤ StarGapData38.W := by
  change n-1 ≤ 38
  omega

theorem first (hl : 22 ≤ n) (hu : n ≤ 23) : MiddleBridge.PairCase n :=
  StarExtraTree.pairCase StarRangeLowTrees40.certified StarRangeLowTrees40.bare_mono
    (fees hl (by omega)) (StarExtraDeep.covers StarGapData38.ready (by omega) (width (by omega)))
    hl hu hl (by omega) StarExtraTrees22.checked

theorem second (hl : 24 ≤ n) (hu : n ≤ 33) : MiddleBridge.PairCase n :=
  StarExtraTree.pairCase StarRangeLowTrees40.certified StarRangeLowTrees40.bare_mono
    (fees (by omega) (by omega))
    (StarExtraDeep.covers StarGapData38.ready (by omega) (width (by omega)))
    hl hu (by omega) (by omega) StarExtraTrees24.checked

theorem third (hl : 34 ≤ n) (hu : n ≤ 39) : MiddleBridge.PairCase n :=
  StarExtraTree.pairCase StarRangeLowTrees40.certified StarRangeLowTrees40.bare_mono
    (fees (by omega) hu) (StarExtraFallback.covers StarGapData38.ready hu (width hu))
    hl hu (by omega) (by omega) StarExtraTrees34.checked

theorem pairs (hl : 22 ≤ n) (hu : n ≤ 299) : MiddleBridge.PairCase n := by
  intro G x v D Z w r hv hz cap
  by_cases h : n ≤ 23
  · exact first hl h w r hv hz cap
  by_cases h' : n ≤ 33
  · exact second (by omega) h' w r hv hz cap
  by_cases h'' : n ≤ 39
  · exact third (by omega) h'' w r hv hz cap
  exact StarForty.pairs (by omega) hu w r hv hz cap

end
end Conjectures.Erdos272.Middle.StarExtraJoin
