module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1553, 2100] in ten-thousandths of board size. -/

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
  [⟨1569,6,46,2658,4485,2272,171,8381⟩,
   ⟨1580,6,46,2658,4559,2272,171,8370⟩,
   ⟨1612,6,47,2596,4830,2233,202,8338⟩,
   ⟨1657,6,48,2628,5109,2253,186,8293⟩,
   ⟨1712,6,49,2596,5523,2233,202,8238⟩,
   ⟨1816,5,51,2576,6155,2221,212,8134⟩,
   ⟨1960,5,54,2522,7284,2189,239,7990⟩,
   ⟨2100,5,58,2824,8544,2386,88,7850⟩]

private theorem cap : acornReg 7 304 (2*815) 6 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 309 309 ≤ 38216*304 := by decide +kernel
private theorem rows : heavySlabs 815 2100 plus 1 304 38216 1553 slabs = true := by decide +kernel

theorem winBirchK7N304B1553 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 7 ≤ Y.card)
    (hn : 304 ≤ n) (hm : n ≤ 309) (hl : 44 ≤ B.card)
    (ha : 1553*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=7) (v:=815) (K:=0) (s:=38216) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
