module

public import Conjectures.Erdos272.CragTableK7H15B19N340M368
public import Conjectures.Erdos272.CragTableK7H20B26N340M368
public import Conjectures.Erdos272.CragTableK7H27B32N340M368
public import Conjectures.Erdos272.CragTableK7H33B37N340M368
public import Conjectures.Erdos272.CragTableK7H38B44N340M368
public import Conjectures.Erdos272.CragTableK7H45B50N340M368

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

theorem batch9 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368)
    (hk : 7 ≤ Y.card) (hy : Y.card ≤ 7) (hb : 15 ≤ B.card) (hu : B.card ≤ 50) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 15 ≤ B.card ∧ B.card ≤ 19) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H15B19N340M368 hp w r u j hk hy z y)
  have hs1 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 20 ≤ B.card ∧ B.card ≤ 26) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H20B26N340M368 hp w r u j hk hy z y)
  have hs2 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 27 ≤ B.card ∧ B.card ≤ 32) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H27B32N340M368 hp w r u j hk hy z y)
  have hs3 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 33 ≤ B.card ∧ B.card ≤ 37) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H33B37N340M368 hp w r u j hk hy z y)
  have hs4 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 38 ≤ B.card ∧ B.card ≤ 44) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H38B44N340M368 hp w r u j hk hy z y)
  have hs5 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 45 ≤ B.card ∧ B.card ≤ 50) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK7H45B50N340M368 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
