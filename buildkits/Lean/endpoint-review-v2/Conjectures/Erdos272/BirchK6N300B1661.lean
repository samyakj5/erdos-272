module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1661, 2100] in ten-thousandths of board size. -/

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
  [⟨1674,6,48,2626,5346,2258,187,8276⟩,
   ⟨1707,6,49,2594,5608,2238,203,8243⟩,
   ⟨1772,5,50,2594,5941,2238,203,8178⟩,
   ⟨1865,5,52,2556,6658,2215,222,8085⟩,
   ⟨1976,5,54,2534,7537,2202,233,7974⟩,
   ⟨2100,5,58,2792,8668,2370,104,7850⟩]

private theorem cap : acornReg 6 300 (2*820) 20 = true := by decide +kernel
private theorem fee : PairRay.RankPrime.toll 300 319 66 319 ≤ 34833*300 := by decide +kernel
private theorem rows : heavySlabs 820 2100 plus 1 300 34833 1661 slabs = true := by decide +kernel

theorem winBirchK6N300B1661 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 6 ≤ Y.card)
    (hn : 300 ≤ n) (hm : n ≤ 319) (hl : 44 ≤ B.card)
    (ha : 1661*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=6) (v:=820) (K:=66) (s:=34833) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inr ⟨by omega,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
