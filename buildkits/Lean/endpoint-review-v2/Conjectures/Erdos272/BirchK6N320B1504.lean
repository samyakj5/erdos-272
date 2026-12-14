module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1504, 2100] in ten-thousandths of board size. -/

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
  [⟨1546,6,47,2628,4440,2267,186,8407⟩,
   ⟨1600,6,48,2596,4824,2247,202,8353⟩,
   ⟨1686,6,50,2596,5404,2247,202,8267⟩,
   ⟨1795,6,52,2560,6207,2225,220,8158⟩,
   ⟨1986,5,56,2528,7524,2206,236,7967⟩,
   ⟨2100,5,62,3000,9313,2538,0,7853⟩]

private theorem cap : acornReg 6 320 (2*821) 20 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 339 339 ≤ 37376*320 := by decide +kernel
private theorem rows : heavySlabs 821 2100 plus 1 320 37376 1504 slabs = true := by decide +kernel

theorem winBirchK6N320B1504 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 6 ≤ Y.card)
    (hn : 320 ≤ n) (hm : n ≤ 339) (hl : 44 ≤ B.card)
    (ha : 1504*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=6) (v:=821) (K:=0) (s:=37376) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
