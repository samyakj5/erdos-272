module

public import Conjectures.Erdos272.CragTableK8H41B43N310M319
public import Conjectures.Erdos272.CragTableK8H44B47N310M319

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

theorem batch14 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 41 ≤ B.card) (hu : B.card ≤ 47) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 41 ≤ B.card ∧ B.card ≤ 43) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H41B43N310M319 hp w r u j hk hy z y)
  have hs1 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 44 ≤ B.card ∧ B.card ≤ 47) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H44B47N310M319 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
