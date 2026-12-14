module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1900, 2100] in ten-thousandths of board size. -/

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
  [⟨2058,5,56,2516,8124,2186,242,7892⟩,
   ⟨2100,4,60,3000,9348,2522,0,7850⟩]

private theorem cap : acornReg 7 300 (2*815) 4 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 303 303 ≤ 38444*300 := by decide +kernel
private theorem rows : heavySlabs 815 2100 plus 1 300 38444 1900 slabs = true := by decide +kernel

theorem winBirchK7N300B1900 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 7 ≤ Y.card)
    (hn : 300 ≤ n) (hm : n ≤ 303) (hl : 44 ≤ B.card)
    (ha : 1900*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=7) (v:=815) (K:=0) (s:=38444) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
