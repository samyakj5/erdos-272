module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (1551, 1900] in ten-thousandths of board size. -/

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
  [⟨1559,6,45,2644,4335,2253,178,8391⟩,
   ⟨1564,6,45,2658,4357,2262,171,8386⟩,
   ⟨1568,6,45,2644,4394,2253,178,8382⟩,
   ⟨1594,6,46,2644,4568,2253,178,8356⟩,
   ⟨1612,6,46,2620,4712,2238,190,8338⟩,
   ⟨1648,6,47,2604,4972,2228,198,8302⟩,
   ⟨1696,6,48,2596,5314,2223,202,8254⟩,
   ⟨1752,6,49,2578,5732,2212,211,8198⟩,
   ⟨1857,5,51,2578,6357,2212,211,8093⟩,
   ⟨1900,5,54,3000,7027,2512,0,8050⟩]

private theorem cap : acornReg 7 300 (2*815) 4 = true := by decide +kernel
private theorem fee : PairRay.RankPrime.toll 300 303 57 303 ≤ 33178*300 := by decide +kernel
private theorem rows : heavySlabs 815 1900 plus 1 300 33178 1551 slabs = true := by decide +kernel

theorem winBirchK7N300B1551 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hk : 7 ≤ Y.card)
    (hn : 300 ≤ n) (hm : n ≤ 303) (hl : 44 ≤ B.card)
    (ha : 1551*n < 10000*B.card) (hz : 10000*B.card ≤ 1900*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=7) (v:=815) (K:=57) (s:=33178) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inr ⟨by decide,hk⟩) (by decide) cap (.inr ⟨by omega,fee⟩) (.inl ⟨by decide,rows⟩)

end Birch
end
end Conjectures.Erdos272
