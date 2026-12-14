module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1385, 2100] in ten-thousandths of board size. -/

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
  [⟨1436,7,46,2668,3703,2293,166,8519⟩,
   ⟨1497,7,47,2662,4087,2289,169,8458⟩,
   ⟨1602,6,49,2588,4747,2242,206,8353⟩,
   ⟨1774,6,53,2578,5912,2236,211,8181⟩,
   ⟨2060,5,59,2502,7964,2191,249,7895⟩,
   ⟨2100,4,69,0,14214,1073,0,7855⟩]

private theorem cap : acornReg 6 340 (2*822) 29 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 368 368 ≤ 36110*340 := by decide +kernel
private theorem rows : heavySlabs 822 2100 plus 1 340 36110 1385 slabs = true := by decide +kernel

theorem winBirchK6N340B1385 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 6 ≤ Y.card)
    (hn : 340 ≤ n) (hm : n ≤ 368) (hl : 44 ≤ B.card)
    (ha : 1385*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=6) (v:=822) (K:=0) (s:=36110) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
