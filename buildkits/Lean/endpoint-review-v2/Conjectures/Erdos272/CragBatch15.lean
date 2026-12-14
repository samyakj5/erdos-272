module

public import Conjectures.Erdos272.CragTableK8H9B9N320M339
public import Conjectures.Erdos272.CragTableK8H10B11N320M339
public import Conjectures.Erdos272.CragTableK8H12B13N320M339
public import Conjectures.Erdos272.CragTableK8H14B15N320M339
public import Conjectures.Erdos272.CragTableK8H16B18N320M339
public import Conjectures.Erdos272.CragTableK8H19B22N320M339
public import Conjectures.Erdos272.CragTableK8H23B26N320M339
public import Conjectures.Erdos272.CragTableK8H27B29N320M339
public import Conjectures.Erdos272.CragTableK8H30B35N320M339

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

theorem batch15 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 35) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 9 ≤ B.card ∧ B.card ≤ 9) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H9B9N320M339 hp w r u j hk hy z y)
  have hs1 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 10 ≤ B.card ∧ B.card ≤ 11) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H10B11N320M339 hp w r u j hk hy z y)
  have hs2 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 12 ≤ B.card ∧ B.card ≤ 13) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H12B13N320M339 hp w r u j hk hy z y)
  have hs3 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 14 ≤ B.card ∧ B.card ≤ 15) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H14B15N320M339 hp w r u j hk hy z y)
  have hs4 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 16 ≤ B.card ∧ B.card ≤ 18) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H16B18N320M339 hp w r u j hk hy z y)
  have hs5 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 19 ≤ B.card ∧ B.card ≤ 22) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H19B22N320M339 hp w r u j hk hy z y)
  have hs6 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 23 ≤ B.card ∧ B.card ≤ 26) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H23B26N320M339 hp w r u j hk hy z y)
  have hs7 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 27 ≤ B.card ∧ B.card ≤ 29) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H27B29N320M339 hp w r u j hk hy z y)
  have hs8 : ¬ (320 ≤ n ∧ n ≤ 339 ∧ 30 ≤ B.card ∧ B.card ≤ 35) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H30B35N320M339 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
