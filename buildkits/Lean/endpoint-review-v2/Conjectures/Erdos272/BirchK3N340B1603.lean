module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1603, 2100] in ten-thousandths of board size. -/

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
  [⟨1698,6,53,2568,5927,2271,216,8257⟩,
   ⟨1858,5,56,2524,6984,2244,238,8097⟩,
   ⟨2100,5,62,2632,8887,2312,184,7855⟩]

private theorem cap : acornReg 3 340 (2*838) 29 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 368 368 ≤ 36110*340 := by decide +kernel
private theorem rows : heavySlabs 838 2100 plus 1 340 36110 1603 slabs = true := by decide +kernel

theorem winBirchK3N340B1603 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card)
    (hn : 340 ≤ n) (hm : n ≤ 368) (hl : 44 ≤ B.card)
    (ha : 1603*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=3) (v:=838) (K:=0) (s:=36110) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inl rfl) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
