module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1195, 2100] in ten-thousandths of board size. -/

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
  [⟨1279,8,39,2792,1868,2300,104,8676⟩,
   ⟨1404,8,42,2722,2649,2253,139,8551⟩,
   ⟨1592,7,46,2674,3784,2222,163,8363⟩,
   ⟨1903,6,53,2592,5845,2172,204,8052⟩,
   ⟨2100,5,63,3000,8988,2455,0,7855⟩]

private theorem cap : acornReg 14 340 (2*794) 29 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 368 368 ≤ 36110*340 := by decide +kernel
private theorem rows : heavySlabs 794 2100 plus 1 340 36110 1195 slabs = true := by decide +kernel

theorem winBirchK14N340B1195 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 14 ≤ Y.card)
    (hn : 340 ≤ n) (hm : n ≤ 368) (hl : 44 ≤ B.card)
    (ha : 1195*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=14) (v:=794) (K:=0) (s:=36110) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
