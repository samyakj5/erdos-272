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
  [⟨1513,6,45,2672,4096,2283,164,8438⟩,
   ⟨1519,6,45,2672,4136,2283,164,8432⟩,
   ⟨1547,6,46,2658,4329,2274,171,8404⟩,
   ⟨1567,6,46,2644,4472,2265,178,8384⟩,
   ⟨1604,6,47,2644,4720,2265,178,8347⟩,
   ⟨1654,6,48,2620,5079,2250,190,8297⟩,
   ⟨1736,6,50,2604,5666,2240,198,8215⟩,
   ⟨1860,5,52,2558,6469,2212,221,8091⟩,
   ⟨2041,5,56,2524,7892,2192,238,7910⟩,
   ⟨2100,4,62,3000,9654,2524,0,7851⟩]

private theorem cap : acornReg 7 310 (2*816) 10 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 319 319 ≤ 37870*310 := by decide +kernel
private theorem rows : heavySlabs 816 2100 plus 1 310 37870 1504 slabs = true := by decide +kernel

theorem winBirchK7N310B1504 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 7 ≤ Y.card)
    (hn : 310 ≤ n) (hm : n ≤ 319) (hl : 44 ≤ B.card)
    (ha : 1504*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=7) (v:=816) (K:=0) (s:=37870) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
