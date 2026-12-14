module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1297, 2100] in ten-thousandths of board size. -/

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
  [⟨1376,7,40,2746,2442,2266,127,8577⟩,
   ⟨1498,7,43,2702,3214,2237,149,8455⟩,
   ⟨1664,6,46,2630,4260,2192,185,8289⟩,
   ⟨1920,6,52,2564,6088,2153,218,8033⟩,
   ⟨2100,5,60,3000,8520,2451,0,7853⟩]

private theorem cap : acornReg 14 320 (2*792) 20 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 339 339 ≤ 37376*320 := by decide +kernel
private theorem rows : heavySlabs 792 2100 plus 1 320 37376 1297 slabs = true := by decide +kernel

theorem winBirchK14N320B1297 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 14 ≤ Y.card)
    (hn : 320 ≤ n) (hm : n ≤ 339) (hl : 44 ≤ B.card)
    (ha : 1297*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=14) (v:=792) (K:=0) (s:=37376) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
