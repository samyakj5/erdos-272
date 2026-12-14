module

public import Conjectures.Erdos272.CragTableK8H41B44N300M303
public import Conjectures.Erdos272.CragTableK8H45B46N300M303

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 64000
set_option maxHeartbeats 150000000

theorem batch12 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 41 ≤ B.card) (hu : B.card ≤ 46) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 41 ≤ B.card ∧ B.card ≤ 44) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H41B44N300M303 hp w r u j hk hy z y)
  have hs1 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 45 ≤ B.card ∧ B.card ≤ 46) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H45B46N300M303 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
