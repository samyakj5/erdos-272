module

public import Conjectures.Erdos272.CragTableK7H36B37N304M309
public import Conjectures.Erdos272.CragTableK7H38B39N304M309
public import Conjectures.Erdos272.CragTableK7H40B41N304M309
public import Conjectures.Erdos272.CragTableK7H42B43N304M309
public import Conjectures.Erdos272.CragTableK7H44B45N304M309
public import Conjectures.Erdos272.CragTableK7H46B47N304M309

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

theorem batch6 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309)
    (hk : 7 ≤ Y.card) (hy : Y.card ≤ 7) (hb : 36 ≤ B.card) (hu : B.card ≤ 47) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (304 ≤ n ∧ n ≤ 309 ∧ 36 ≤ B.card ∧ B.card ≤ 37) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H36B37N304M309 hp w r u j hk hy z y)
  have hs1 : ¬ (304 ≤ n ∧ n ≤ 309 ∧ 38 ≤ B.card ∧ B.card ≤ 39) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H38B39N304M309 hp w r u j hk hy z y)
  have hs2 : ¬ (304 ≤ n ∧ n ≤ 309 ∧ 40 ≤ B.card ∧ B.card ≤ 41) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H40B41N304M309 hp w r u j hk hy z y)
  have hs3 : ¬ (304 ≤ n ∧ n ≤ 309 ∧ 42 ≤ B.card ∧ B.card ≤ 43) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H42B43N304M309 hp w r u j hk hy z y)
  have hs4 : ¬ (304 ≤ n ∧ n ≤ 309 ∧ 44 ≤ B.card ∧ B.card ≤ 45) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H44B45N304M309 hp w r u j hk hy z y)
  have hs5 : ¬ (304 ≤ n ∧ n ≤ 309 ∧ 46 ≤ B.card ∧ B.card ≤ 47) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H46B47N304M309 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
