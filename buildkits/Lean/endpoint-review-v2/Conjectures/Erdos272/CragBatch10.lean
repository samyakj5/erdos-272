module

public import Conjectures.Erdos272.CragTableK8H10B10N300M319
public import Conjectures.Erdos272.CragTableK8H11B11N300M319
public import Conjectures.Erdos272.CragTableK8H12B12N300M319
public import Conjectures.Erdos272.CragTableK8H13B14N300M319
public import Conjectures.Erdos272.CragTableK8H15B16N300M319
public import Conjectures.Erdos272.CragTableK8H17B19N300M319
public import Conjectures.Erdos272.CragTableK8H20B21N300M319
public import Conjectures.Erdos272.CragTableK8H22B24N300M319
public import Conjectures.Erdos272.CragTableK8H25B26N300M319
public import Conjectures.Erdos272.CragTableK8H27B29N300M319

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

theorem batch10 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319)
    (hk : 8 ≤ Y.card) (hy : Y.card ≤ 8) (hb : 10 ≤ B.card) (hu : B.card ≤ 29) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have hs0 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 10 ≤ B.card ∧ B.card ≤ 10) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H10B10N300M319 hp w r u j hk hy z y)
  have hs1 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 11 ≤ B.card ∧ B.card ≤ 11) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H11B11N300M319 hp w r u j hk hy z y)
  have hs2 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 12 ≤ B.card ∧ B.card ≤ 12) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H12B12N300M319 hp w r u j hk hy z y)
  have hs3 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 13 ≤ B.card ∧ B.card ≤ 14) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H13B14N300M319 hp w r u j hk hy z y)
  have hs4 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 15 ≤ B.card ∧ B.card ≤ 16) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H15B16N300M319 hp w r u j hk hy z y)
  have hs5 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 17 ≤ B.card ∧ B.card ≤ 19) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H17B19N300M319 hp w r u j hk hy z y)
  have hs6 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 20 ≤ B.card ∧ B.card ≤ 21) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H20B21N300M319 hp w r u j hk hy z y)
  have hs7 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 22 ≤ B.card ∧ B.card ≤ 24) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H22B24N300M319 hp w r u j hk hy z y)
  have hs8 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 25 ≤ B.card ∧ B.card ≤ 26) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H25B26N300M319 hp w r u j hk hy z y)
  have hs9 : ¬ (300 ≤ n ∧ n ≤ 319 ∧ 27 ≤ B.card ∧ B.card ≤ 29) :=
    fun ⟨u,j,z,y⟩ => hbad.not_ge (closeK8H27B29N300M319 hp w r u j hk hy z y)
  omega

end Crag
end
end Conjectures.Erdos272
