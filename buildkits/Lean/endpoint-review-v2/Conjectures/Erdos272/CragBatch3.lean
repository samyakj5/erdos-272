module

public import Conjectures.Erdos272.CragTableK6H13B19N320M368
public import Conjectures.Erdos272.CragTableK6H20B26N320M368
public import Conjectures.Erdos272.CragTableK6H27B33N320M368
public import Conjectures.Erdos272.CragTableK6H34B40N320M368
public import Conjectures.Erdos272.CragTableK6H41B50N320M368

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

theorem batch3 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 368)
    (hk : 6 ≤ Y.card) (hy : Y.card ≤ 6) (hb : 13 ≤ B.card) (hu : B.card ≤ 50) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (320 ≤ n ∧ n ≤ 368 ∧ 13 ≤ B.card ∧ B.card ≤ 19) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H13B19N320M368 hp w r u j hk hy z y)
  have hs1 : ¬ (320 ≤ n ∧ n ≤ 368 ∧ 20 ≤ B.card ∧ B.card ≤ 26) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H20B26N320M368 hp w r u j hk hy z y)
  have hs2 : ¬ (320 ≤ n ∧ n ≤ 368 ∧ 27 ≤ B.card ∧ B.card ≤ 33) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H27B33N320M368 hp w r u j hk hy z y)
  have hs3 : ¬ (320 ≤ n ∧ n ≤ 368 ∧ 34 ≤ B.card ∧ B.card ≤ 40) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H34B40N320M368 hp w r u j hk hy z y)
  have hs4 : ¬ (320 ≤ n ∧ n ≤ 368 ∧ 41 ≤ B.card ∧ B.card ≤ 50) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK6H41B50N320M368 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
