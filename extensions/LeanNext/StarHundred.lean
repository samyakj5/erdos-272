module

public import LeanNext.StarCertified
public import LeanNext.StarTrees

/-! The size-two estimate on boards of sizes 100 through 175. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Conjectures.Erdos272.Middle.StarHundred

theorem bound {n : ℕ} (lo : 100 ≤ n) (hi : n ≤ 175) : MiddleBridge.PairCase n :=
  StarSheet.pairCase (lo := 100) (hi := 175) StarEntries.certified lo
    (Nat.le_trans hi (by decide)) lo hi StarTrees.verified

end Conjectures.Erdos272.Middle.StarHundred
