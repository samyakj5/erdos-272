module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1356, 2100] in ten-thousandths of board size. -/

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
  [⟨1400,7,42,2686,3009,2259,157,8553⟩,
   ⟨1453,7,43,2706,3314,2272,147,8500⟩,
   ⟨1536,7,45,2650,3888,2236,175,8417⟩,
   ⟨1677,6,48,2616,4756,2215,192,8276⟩,
   ⟨1870,6,52,2598,6122,2204,201,8083⟩,
   ⟨2100,5,58,2888,7958,2400,56,7853⟩]

private theorem cap : acornReg 10 320 (2*804) 20 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 339 339 ≤ 37376*320 := by decide +kernel
private theorem rows : heavySlabs 804 2100 plus 1 320 37376 1356 slabs = true := by decide +kernel

theorem winBirchK10N320B1356 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 10 ≤ Y.card)
    (hn : 320 ≤ n) (hm : n ≤ 339) (hl : 44 ≤ B.card)
    (ha : 1356*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=10) (v:=804) (K:=0) (s:=37376) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
