module

public import Conjectures.Erdos272.CragTableK7H15B19N320M339
public import Conjectures.Erdos272.CragTableK7H20B22N320M339
public import Conjectures.Erdos272.CragTableK7H23B26N320M339
public import Conjectures.Erdos272.CragTableK7H27B32N320M339
public import Conjectures.Erdos272.CragTableK7H33B35N320M339
public import Conjectures.Erdos272.CragTableK7H36B39N320M339
public import Conjectures.Erdos272.CragTableK7H40B42N320M339
public import Conjectures.Erdos272.CragTableK7H43B45N320M339
public import Conjectures.Erdos272.CragTableK7H46B50N320M339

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

theorem batch8 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339)
    (hk : 7 ≤ Y.card) (hy : Y.card ≤ 7) (hb : 15 ≤ B.card) (hu : B.card ≤ 50) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 15 ≤ B.card ∧ B.card ≤ 19) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H15B19N320M339 hp w r u j hk hy z y)
  have hs1 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 20 ≤ B.card ∧ B.card ≤ 22) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H20B22N320M339 hp w r u j hk hy z y)
  have hs2 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 23 ≤ B.card ∧ B.card ≤ 26) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H23B26N320M339 hp w r u j hk hy z y)
  have hs3 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 27 ≤ B.card ∧ B.card ≤ 32) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H27B32N320M339 hp w r u j hk hy z y)
  have hs4 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 33 ≤ B.card ∧ B.card ≤ 35) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H33B35N320M339 hp w r u j hk hy z y)
  have hs5 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 36 ≤ B.card ∧ B.card ≤ 39) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H36B39N320M339 hp w r u j hk hy z y)
  have hs6 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 40 ≤ B.card ∧ B.card ≤ 42) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H40B42N320M339 hp w r u j hk hy z y)
  have hs7 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 43 ≤ B.card ∧ B.card ≤ 45) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H43B45N320M339 hp w r u j hk hy z y)
  have hs8 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 46 ≤ B.card ∧ B.card ≤ 50) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H46B50N320M339 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
