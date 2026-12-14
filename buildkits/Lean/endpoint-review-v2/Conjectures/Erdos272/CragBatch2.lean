module

public import Conjectures.Erdos272.CragTableK6H13B17N300M319
public import Conjectures.Erdos272.CragTableK6H18B20N300M319
public import Conjectures.Erdos272.CragTableK6H21B26N300M319
public import Conjectures.Erdos272.CragTableK6H27B32N300M319
public import Conjectures.Erdos272.CragTableK6H33B38N300M319
public import Conjectures.Erdos272.CragTableK6H39B42N300M319
public import Conjectures.Erdos272.CragTableK6H43B46N300M319
public import Conjectures.Erdos272.CragTableK6H47B52N300M319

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

theorem batch2 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319)
    (hk : 6 ≤ Y.card) (hy : Y.card ≤ 6) (hb : 13 ≤ B.card) (hu : B.card ≤ 52) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 13 ≤ B.card ∧ B.card ≤ 17) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H13B17N300M319 hp w r u j hk hy z y)
  have hs1 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 18 ≤ B.card ∧ B.card ≤ 20) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H18B20N300M319 hp w r u j hk hy z y)
  have hs2 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 21 ≤ B.card ∧ B.card ≤ 26) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H21B26N300M319 hp w r u j hk hy z y)
  have hs3 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 27 ≤ B.card ∧ B.card ≤ 32) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H27B32N300M319 hp w r u j hk hy z y)
  have hs4 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 33 ≤ B.card ∧ B.card ≤ 38) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H33B38N300M319 hp w r u j hk hy z y)
  have hs5 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 39 ≤ B.card ∧ B.card ≤ 42) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H39B42N300M319 hp w r u j hk hy z y)
  have hs6 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 43 ≤ B.card ∧ B.card ≤ 46) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H43B46N300M319 hp w r u j hk hy z y)
  have hs7 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 47 ≤ B.card ∧ B.card ≤ 52) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H47B52N300M319 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
