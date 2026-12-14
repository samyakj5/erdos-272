module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1249, 2100] in ten-thousandths of board size. -/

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
  [⟨1298,8,41,2748,2372,2303,126,8657⟩,
   ⟨1385,7,43,2712,2869,2279,144,8570⟩,
   ⟨1517,7,46,2680,3691,2258,160,8438⟩,
   ⟨1719,6,50,2610,4975,2214,195,8236⟩,
   ⟨2049,5,57,2520,7278,2161,240,7906⟩,
   ⟨2100,4,68,0,13933,1073,0,7855⟩]

private theorem cap : acornReg 10 340 (2*806) 29 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 368 368 ≤ 36110*340 := by decide +kernel
private theorem rows : heavySlabs 806 2100 plus 1 340 36110 1249 slabs = true := by decide +kernel

theorem winBirchK10N340B1249 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 10 ≤ Y.card)
    (hn : 340 ≤ n) (hm : n ≤ 368) (hl : 44 ≤ B.card)
    (ha : 1249*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=10) (v:=806) (K:=0) (s:=36110) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
