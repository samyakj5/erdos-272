module

public import Conjectures.Erdos272.CragTableK5H11B16N300M368
public import Conjectures.Erdos272.CragTableK5H17B25N300M368
public import Conjectures.Erdos272.CragTableK5H26B34N300M368
public import Conjectures.Erdos272.CragTableK5H35B40N300M368
public import Conjectures.Erdos272.CragTableK5H41B49N300M368
public import Conjectures.Erdos272.CragTableK5H50B58N300M368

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

theorem batch1 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368)
    (hk : 5 ≤ Y.card) (hy : Y.card ≤ 5) (hb : 11 ≤ B.card) (hu : B.card ≤ 58) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 11 ≤ B.card ∧ B.card ≤ 16) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK5H11B16N300M368 hp w r u j hk hy z y)
  have hs1 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 17 ≤ B.card ∧ B.card ≤ 25) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK5H17B25N300M368 hp w r u j hk hy z y)
  have hs2 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 26 ≤ B.card ∧ B.card ≤ 34) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK5H26B34N300M368 hp w r u j hk hy z y)
  have hs3 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 35 ≤ B.card ∧ B.card ≤ 40) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK5H35B40N300M368 hp w r u j hk hy z y)
  have hs4 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 41 ≤ B.card ∧ B.card ≤ 49) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK5H41B49N300M368 hp w r u j hk hy z y)
  have hs5 : ¬ (300 ≤ n ∧ n ≤ 368 ∧ 50 ≤ B.card ∧ B.card ≤ 58) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK5H50B58N300M368 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
