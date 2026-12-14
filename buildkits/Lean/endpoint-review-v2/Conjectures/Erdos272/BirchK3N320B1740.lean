module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1740, 2100] in ten-thousandths of board size. -/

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
  [⟨1819,5,54,2538,6858,2255,231,8134⟩,
   ⟨1948,5,57,2484,7884,2223,258,8005⟩,
   ⟨2100,5,61,2710,9172,2367,145,7853⟩]

private theorem cap : acornReg 3 320 (2*838) 20 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 339 339 ≤ 37376*320 := by decide +kernel
private theorem rows : heavySlabs 838 2100 plus 1 320 37376 1740 slabs = true := by decide +kernel

theorem winBirchK3N320B1740 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card)
    (hn : 320 ≤ n) (hm : n ≤ 339) (hl : 44 ≤ B.card)
    (ha : 1740*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=3) (v:=838) (K:=0) (s:=37376) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inl rfl) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
