module

public import Conjectures.Erdos272.CragTableK2H9B10N300M368
public import Conjectures.Erdos272.CragTableK2H11B13N300M368
public import Conjectures.Erdos272.CragTableK2H14B20N300M368
public import Conjectures.Erdos272.CragTableK2H21B27N300M368
public import Conjectures.Erdos272.CragTableK2H28B45N300M368
public import Conjectures.Erdos272.CragTableK2H46B58N300M368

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

theorem batch0 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368)
    (hk : 2 ≤ Y.card) (hy : Y.card ≤ 4) (hb : 9 ≤ B.card) (hu : B.card ≤ 58) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 9 ≤ B.card ∧ B.card ≤ 10) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK2H9B10N300M368 hp w r u j hk hy z y)
  have hs1 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 11 ≤ B.card ∧ B.card ≤ 13) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK2H11B13N300M368 hp w r u j hk hy z y)
  have hs2 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 14 ≤ B.card ∧ B.card ≤ 20) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK2H14B20N300M368 hp w r u j hk hy z y)
  have hs3 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 21 ≤ B.card ∧ B.card ≤ 27) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK2H21B27N300M368 hp w r u j hk hy z y)
  have hs4 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 28 ≤ B.card ∧ B.card ≤ 45) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK2H28B45N300M368 hp w r u j hk hy z y)
  have hs5 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 46 ≤ B.card ∧ B.card ≤ 58) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK2H46B58N300M368 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
