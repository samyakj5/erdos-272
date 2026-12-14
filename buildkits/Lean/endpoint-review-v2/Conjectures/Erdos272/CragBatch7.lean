module

public import Conjectures.Erdos272.CragTableK7H36B37N310M319
public import Conjectures.Erdos272.CragTableK7H38B39N310M319
public import Conjectures.Erdos272.CragTableK7H40B41N310M319
public import Conjectures.Erdos272.CragTableK7H42B43N310M319
public import Conjectures.Erdos272.CragTableK7H44B45N310M319
public import Conjectures.Erdos272.CragTableK7H46B47N310M319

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

theorem batch7 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319)
    (hk : 7 ≤ Y.card) (hy : Y.card ≤ 7) (hb : 36 ≤ B.card) (hu : B.card ≤ 47) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 36 ≤ B.card ∧ B.card ≤ 37) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H36B37N310M319 hp w r u j hk hy z y)
  have hs1 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 38 ≤ B.card ∧ B.card ≤ 39) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H38B39N310M319 hp w r u j hk hy z y)
  have hs2 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 40 ≤ B.card ∧ B.card ≤ 41) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H40B41N310M319 hp w r u j hk hy z y)
  have hs3 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 42 ≤ B.card ∧ B.card ≤ 43) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H42B43N310M319 hp w r u j hk hy z y)
  have hs4 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 44 ≤ B.card ∧ B.card ≤ 45) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H44B45N310M319 hp w r u j hk hy z y)
  have hs5 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 46 ≤ B.card ∧ B.card ≤ 47) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H46B47N310M319 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
