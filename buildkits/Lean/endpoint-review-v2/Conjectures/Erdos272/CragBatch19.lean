module

public import Conjectures.Erdos272.CragTableK8H9B9N300M300
public import Conjectures.Erdos272.CragTableK8H9B9N301M301
public import Conjectures.Erdos272.CragTableK8H9B9N302M303
public import Conjectures.Erdos272.CragTableK8H9B9N304M307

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

theorem batch19 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 307)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 9) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 300 ∧ 9 ≤ B.card ∧ B.card ≤ 9) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H9B9N300M300 hp w r u j hk hy z y)
  have hs1 : ¬ (301 ≤ n ∧ n ≤ 301 ∧ 9 ≤ B.card ∧ B.card ≤ 9) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H9B9N301M301 hp w r u j hk hy z y)
  have hs2 : ¬ (302 ≤ n ∧ n ≤ 303 ∧ 9 ≤ B.card ∧ B.card ≤ 9) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H9B9N302M303 hp w r u j hk hy z y)
  have hs3 : ¬ (304 ≤ n ∧ n ≤ 307 ∧ 9 ≤ B.card ∧ B.card ≤ 9) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H9B9N304M307 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
