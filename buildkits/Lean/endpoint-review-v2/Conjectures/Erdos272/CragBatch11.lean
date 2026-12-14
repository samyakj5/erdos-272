module

public import Conjectures.Erdos272.CragTableK8H30B31N300M319
public import Conjectures.Erdos272.CragTableK8H32B33N300M319
public import Conjectures.Erdos272.CragTableK8H34B35N300M319
public import Conjectures.Erdos272.CragTableK8H36B36N300M319
public import Conjectures.Erdos272.CragTableK8H37B38N300M319
public import Conjectures.Erdos272.CragTableK8H39B39N300M319
public import Conjectures.Erdos272.CragTableK8H40B40N300M309
public import Conjectures.Erdos272.CragTableK8H40B40N310M319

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

theorem batch11 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 30 ≤ B.card) (hu : B.card ≤ 40) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 30 ≤ B.card ∧ B.card ≤ 31) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H30B31N300M319 hp w r u j hk hy z y)
  have hs1 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 32 ≤ B.card ∧ B.card ≤ 33) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H32B33N300M319 hp w r u j hk hy z y)
  have hs2 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 34 ≤ B.card ∧ B.card ≤ 35) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H34B35N300M319 hp w r u j hk hy z y)
  have hs3 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 36 ≤ B.card ∧ B.card ≤ 36) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H36B36N300M319 hp w r u j hk hy z y)
  have hs4 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 37 ≤ B.card ∧ B.card ≤ 38) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H37B38N300M319 hp w r u j hk hy z y)
  have hs5 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 39 ≤ B.card ∧ B.card ≤ 39) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H39B39N300M319 hp w r u j hk hy z y)
  have hs6 : ¬ (300 ≤ n ∧ n ≤ 309 ∧ 40 ≤ B.card ∧ B.card ≤ 40) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H40B40N300M309 hp w r u j hk hy z y)
  have hs7 : ¬ (310 ≤ n ∧ n ≤ 319 ∧ 40 ≤ B.card ∧ B.card ≤ 40) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H40B40N310M319 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
