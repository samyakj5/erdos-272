module

public import Conjectures.Erdos272.CragTableK8H9B10N340M368
public import Conjectures.Erdos272.CragTableK8H11B12N340M368
public import Conjectures.Erdos272.CragTableK8H13B14N340M368
public import Conjectures.Erdos272.CragTableK8H15B18N340M368
public import Conjectures.Erdos272.CragTableK8H19B21N340M368
public import Conjectures.Erdos272.CragTableK8H22B25N340M368
public import Conjectures.Erdos272.CragTableK8H26B28N340M368
public import Conjectures.Erdos272.CragTableK8H29B31N340M368
public import Conjectures.Erdos272.CragTableK8H32B35N340M368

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

theorem batch17 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 35) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 9 ≤ B.card ∧ B.card ≤ 10) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H9B10N340M368 hp w r u j hk hy z y)
  have hs1 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 11 ≤ B.card ∧ B.card ≤ 12) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H11B12N340M368 hp w r u j hk hy z y)
  have hs2 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 13 ≤ B.card ∧ B.card ≤ 14) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H13B14N340M368 hp w r u j hk hy z y)
  have hs3 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 15 ≤ B.card ∧ B.card ≤ 18) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H15B18N340M368 hp w r u j hk hy z y)
  have hs4 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 19 ≤ B.card ∧ B.card ≤ 21) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H19B21N340M368 hp w r u j hk hy z y)
  have hs5 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 22 ≤ B.card ∧ B.card ≤ 25) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H22B25N340M368 hp w r u j hk hy z y)
  have hs6 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 26 ≤ B.card ∧ B.card ≤ 28) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H26B28N340M368 hp w r u j hk hy z y)
  have hs7 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 29 ≤ B.card ∧ B.card ≤ 31) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H29B31N340M368 hp w r u j hk hy z y)
  have hs8 : ¬ (340 ≤ n ∧ n ≤ 368 ∧ 32 ≤ B.card ∧ B.card ≤ 35) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H32B35N340M368 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
