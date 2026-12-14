module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1379, 2100] in ten-thousandths of board size. -/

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
  [⟨1428,7,40,2752,2764,2265,124,8522⟩,
   ⟨1482,7,41,2732,3122,2252,134,8468⟩,
   ⟨1576,6,43,2692,3680,2226,154,8374⟩,
   ⟨1709,6,46,2634,4615,2190,183,8241⟩,
   ⟨1910,5,50,2602,5943,2171,199,8040⟩,
   ⟨2100,5,56,2974,7722,2425,13,7850⟩]

private theorem cap : acornReg 14 300 (2*789) 20 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 319 319 ≤ 39132*300 := by decide +kernel
private theorem rows : heavySlabs 789 2100 plus 1 300 39132 1379 slabs = true := by decide +kernel

theorem winBirchK14N300B1379 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 14 ≤ Y.card)
    (hn : 300 ≤ n) (hm : n ≤ 319) (hl : 44 ≤ B.card)
    (ha : 1379*n < 10000*B.card) (hz : 10000*B.card ≤ 2100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=14) (v:=789) (K:=0) (s:=39132) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inl ⟨rfl,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
