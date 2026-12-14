module

public import Conjectures.Erdos272.CragTableK7H36B36N300M303
public import Conjectures.Erdos272.CragTableK7H37B37N300M303
public import Conjectures.Erdos272.CragTableK7H38B38N300M303
public import Conjectures.Erdos272.CragTableK7H39B39N300M303
public import Conjectures.Erdos272.CragTableK7H40B41N300M303
public import Conjectures.Erdos272.CragTableK7H42B43N300M303
public import Conjectures.Erdos272.CragTableK7H44B44N300M303
public import Conjectures.Erdos272.CragTableK7H45B45N300M300
public import Conjectures.Erdos272.CragTableK7H45B45N301M301
public import Conjectures.Erdos272.CragTableK7H45B45N302M303
public import Conjectures.Erdos272.CragTableK7H46B46N300M300
public import Conjectures.Erdos272.CragTableK7H46B46N301M301
public import Conjectures.Erdos272.CragTableK7H46B46N302M303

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

theorem batch5 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303)
    (hk : 7 ≤ Y.card) (hy : Y.card ≤ 7) (hb : 36 ≤ B.card) (hu : B.card ≤ 46) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 36 ≤ B.card ∧ B.card ≤ 36) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H36B36N300M303 hp w r u j hk hy z y)
  have hs1 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 37 ≤ B.card ∧ B.card ≤ 37) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H37B37N300M303 hp w r u j hk hy z y)
  have hs2 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 38 ≤ B.card ∧ B.card ≤ 38) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H38B38N300M303 hp w r u j hk hy z y)
  have hs3 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 39 ≤ B.card ∧ B.card ≤ 39) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H39B39N300M303 hp w r u j hk hy z y)
  have hs4 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 40 ≤ B.card ∧ B.card ≤ 41) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H40B41N300M303 hp w r u j hk hy z y)
  have hs5 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 42 ≤ B.card ∧ B.card ≤ 43) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H42B43N300M303 hp w r u j hk hy z y)
  have hs6 : ¬ (300 ≤ n ∧ n ≤ 303 ∧ 44 ≤ B.card ∧ B.card ≤ 44) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H44B44N300M303 hp w r u j hk hy z y)
  have hs7 : ¬ (300 ≤ n ∧ n ≤ 300 ∧ 45 ≤ B.card ∧ B.card ≤ 45) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H45B45N300M300 hp w r u j hk hy z y)
  have hs8 : ¬ (301 ≤ n ∧ n ≤ 301 ∧ 45 ≤ B.card ∧ B.card ≤ 45) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H45B45N301M301 hp w r u j hk hy z y)
  have hs9 : ¬ (302 ≤ n ∧ n ≤ 303 ∧ 45 ≤ B.card ∧ B.card ≤ 45) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H45B45N302M303 hp w r u j hk hy z y)
  have hs10 : ¬ (300 ≤ n ∧ n ≤ 300 ∧ 46 ≤ B.card ∧ B.card ≤ 46) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H46B46N300M300 hp w r u j hk hy z y)
  have hs11 : ¬ (301 ≤ n ∧ n ≤ 301 ∧ 46 ≤ B.card ∧ B.card ≤ 46) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H46B46N301M301 hp w r u j hk hy z y)
  have hs12 : ¬ (302 ≤ n ∧ n ≤ 303 ∧ 46 ≤ B.card ∧ B.card ≤ 46) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H46B46N302M303 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
