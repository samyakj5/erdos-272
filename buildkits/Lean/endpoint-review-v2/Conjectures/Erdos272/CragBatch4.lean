module

public import Conjectures.Erdos272.CragTableK7H15B16N300M319
public import Conjectures.Erdos272.CragTableK7H17B19N300M319
public import Conjectures.Erdos272.CragTableK7H20B22N300M319
public import Conjectures.Erdos272.CragTableK7H23B24N300M319
public import Conjectures.Erdos272.CragTableK7H25B26N300M319
public import Conjectures.Erdos272.CragTableK7H27B27N300M319
public import Conjectures.Erdos272.CragTableK7H28B30N300M319
public import Conjectures.Erdos272.CragTableK7H31B31N300M319
public import Conjectures.Erdos272.CragTableK7H32B33N300M319
public import Conjectures.Erdos272.CragTableK7H34B34N300M319
public import Conjectures.Erdos272.CragTableK7H35B35N300M319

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

theorem batch4 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319)
    (hk : 7 ≤ Y.card) (hy : Y.card ≤ 7) (hb : 15 ≤ B.card) (hu : B.card ≤ 35) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 15 ≤ B.card ∧ B.card ≤ 16) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H15B16N300M319 hp w r u j hk hy z y)
  have hs1 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 17 ≤ B.card ∧ B.card ≤ 19) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H17B19N300M319 hp w r u j hk hy z y)
  have hs2 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 20 ≤ B.card ∧ B.card ≤ 22) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H20B22N300M319 hp w r u j hk hy z y)
  have hs3 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 23 ≤ B.card ∧ B.card ≤ 24) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H23B24N300M319 hp w r u j hk hy z y)
  have hs4 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 25 ≤ B.card ∧ B.card ≤ 26) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H25B26N300M319 hp w r u j hk hy z y)
  have hs5 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 27 ≤ B.card ∧ B.card ≤ 27) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H27B27N300M319 hp w r u j hk hy z y)
  have hs6 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 28 ≤ B.card ∧ B.card ≤ 30) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H28B30N300M319 hp w r u j hk hy z y)
  have hs7 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 31 ≤ B.card ∧ B.card ≤ 31) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H31B31N300M319 hp w r u j hk hy z y)
  have hs8 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 32 ≤ B.card ∧ B.card ≤ 33) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H32B33N300M319 hp w r u j hk hy z y)
  have hs9 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 34 ≤ B.card ∧ B.card ≤ 34) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H34B34N300M319 hp w r u j hk hy z y)
  have hs10 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 35 ≤ B.card ∧ B.card ≤ 35) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H35B35N300M319 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
