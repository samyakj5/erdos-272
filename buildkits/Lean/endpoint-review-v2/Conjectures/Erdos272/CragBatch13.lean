module

public import Conjectures.Erdos272.CragTableK8H41B43N304M309
public import Conjectures.Erdos272.CragTableK8H44B47N304M309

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

theorem batch13 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 41 ≤ B.card) (hu : B.card ≤ 47) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (304 ≤ n ∧ n ≤ 309 ∧ 41 ≤ B.card ∧ B.card ≤ 43) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H41B43N304M309 hp w r u j hk hy z y)
  have hs1 : ¬ (304 ≤ n ∧ n ≤ 309 ∧ 44 ≤ B.card ∧ B.card ≤ 47) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H44B47N304M309 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
