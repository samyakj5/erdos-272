module

public import Conjectures.Erdos272.CragTableK8H36B39N320M339
public import Conjectures.Erdos272.CragTableK8H40B43N320M339
public import Conjectures.Erdos272.CragTableK8H44B46N320M339
public import Conjectures.Erdos272.CragTableK8H47B48N320M339
public import Conjectures.Erdos272.CragTableK8H49B50N320M339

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

theorem batch16 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 36 ≤ B.card) (hu : B.card ≤ 50) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 36 ≤ B.card ∧ B.card ≤ 39) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H36B39N320M339 hp w r u j hk hy z y)
  have hs1 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 40 ≤ B.card ∧ B.card ≤ 43) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H40B43N320M339 hp w r u j hk hy z y)
  have hs2 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 44 ≤ B.card ∧ B.card ≤ 46) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H44B46N320M339 hp w r u j hk hy z y)
  have hs3 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 47 ≤ B.card ∧ B.card ≤ 48) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H47B48N320M339 hp w r u j hk hy z y)
  have hs4 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 49 ≤ B.card ∧ B.card ≤ 50) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H49B50N320M339 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
