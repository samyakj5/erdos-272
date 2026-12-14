module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1849, 2100] in ten-thousandths of board size. -/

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
  [⟨1862,5,54,2528,7456,2255,236,8088⟩,
   ⟨1871,5,54,2528,7526,2255,236,8079⟩,
   ⟨1901,5,55,2528,7762,2255,236,8049⟩,
   ⟨1946,5,56,2484,8161,2229,258,8004⟩,
   ⟨2000,5,57,2484,8608,2229,258,7950⟩,
   ⟨2083,5,59,2458,9342,2214,271,7867⟩,
   ⟨2100,4,61,2964,9742,2566,18,7850⟩]

private theorem cap : acornReg 3 300 (2*839) 20 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 319 319 ≤ 39132*300 := by decide +kernel
private theorem rows : heavySlabs 839 2100 plus 1 300 39132 1849 slabs = true := by decide +kernel

theorem winBirchK3N300B1849 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card)
    (hn : 300 ≤ n) (hm : n ≤ 319) (hl : 44 ≤ B.card)
    (ha : 1849*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=3) (v:=839) (K:=0) (s:=39132) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inl rfl) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
