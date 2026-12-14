module

public import Conjectures.Erdos272.CragTableK8H36B40N340M368
public import Conjectures.Erdos272.CragTableK8H41B43N340M368
public import Conjectures.Erdos272.CragTableK8H44B46N340M368
public import Conjectures.Erdos272.CragTableK8H47B48N340M368
public import Conjectures.Erdos272.CragTableK8H49B50N340M368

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

theorem batch18 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 36 ≤ B.card) (hu : B.card ≤ 50) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 36 ≤ B.card ∧ B.card ≤ 40) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H36B40N340M368 hp w r u j hk hy z y)
  have hs1 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 41 ≤ B.card ∧ B.card ≤ 43) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H41B43N340M368 hp w r u j hk hy z y)
  have hs2 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 44 ≤ B.card ∧ B.card ≤ 46) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H44B46N340M368 hp w r u j hk hy z y)
  have hs3 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 47 ≤ B.card ∧ B.card ≤ 48) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H47B48N340M368 hp w r u j hk hy z y)
  have hs4 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 49 ≤ B.card ∧ B.card ≤ 50) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H49B50N340M368 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
