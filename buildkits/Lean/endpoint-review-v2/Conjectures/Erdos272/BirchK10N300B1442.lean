module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1442, 2100] in ten-thousandths of board size. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical

namespace Birch
open WorstPoint Dominant ReserveGrid
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 100000
set_option maxHeartbeats 140000000

private def slabs : List Slab :=
  [⟨1458,7,42,2698,3358,2259,151,8492⟩,
   ⟨1468,7,42,2710,3413,2267,145,8482⟩,
   ⟨1510,6,43,2698,3614,2259,151,8440⟩,
   ⟨1562,6,44,2670,3974,2241,165,8388⟩,
   ⟨1621,6,45,2648,4381,2227,176,8329⟩,
   ⟨1707,6,47,2648,4970,2227,176,8243⟩,
   ⟨1855,5,50,2584,5951,2188,208,8095⟩,
   ⟨2050,5,54,2536,7481,2160,232,7900⟩,
   ⟨2100,4,60,3000,9300,2479,0,7850⟩]

private theorem cap : acornReg 10 300 (2*803) 20 = true := by decide +kernel
private theorem fee : PairRay.RankPrime.toll 300 319 66 319 ≤ 34833*300 := by decide +kernel
private theorem rows : heavySlabs 803 2100 plus 1 300 34833 1442 slabs = true := by decide +kernel

theorem winBirchK10N300B1442 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 10 ≤ Y.card)
    (hn : 300 ≤ n) (hm : n ≤ 319) (hl : 44 ≤ B.card)
    (ha : 1442*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=10) (v:=803) (K:=66) (s:=34833) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inr ⟨by omega,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
